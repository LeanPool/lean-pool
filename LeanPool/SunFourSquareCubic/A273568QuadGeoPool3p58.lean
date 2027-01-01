/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p58 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool58` for the quad geo pool3p58 case. -/
noncomputable abbrev gPool3p58_pool58_part_0000 : BasePool := (.leaf ⟨((2815, -6530, -2030), (3670,
    3295, -5510), (5770, 1090, 4495)), 1, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0001 : BasePool := (.leaf ⟨((-4495, 5710, 1370), (5510,
    3505,
    3470), (2030, 3130, -6385)), 3, 0, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0002 : BasePool := (.node gPool3p58_pool58_part_0000
    gPool3p58_pool58_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0003 : BasePool := (.leaf ⟨((1855, -3730, 6110), (-5930,
    2735,
    3470), (-4010, -5770, -2305)), 4, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0004 : BasePool := (.leaf ⟨((5835, 2520, 3780), (-1512,
    -4725,
    5484), (4284, -5100, -3213)), 0, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0005 : BasePool := (.node gPool3p58_pool58_part_0003
    gPool3p58_pool58_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0006 : BasePool := (.node gPool3p58_pool58_part_0002
    gPool3p58_pool58_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0007 : BasePool := (.leaf ⟨((651, 4500, -5832),
    (7020, 1395, 1860), (2232, -5700, -4149)), 0, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0008 : BasePool := (.leaf ⟨((-5643, 3960, 2676), (1224,
    -2805, 6732), (4620, 5580, 1485)), 0, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0009 : BasePool := (.node gPool3p58_pool58_part_0007
    gPool3p58_pool58_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0010 : BasePool := (.leaf ⟨((-6579, -1428, 3060),
    (-3372, 2421, -6120), (180, -6840, -2805)), 0, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0011 : BasePool := (.leaf ⟨((-981, 1008, -7260), (4608,
    5781, 180), (5700, -4500, -1395)), 0, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0012 : BasePool := (.node gPool3p58_pool58_part_0010
    gPool3p58_pool58_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0013 : BasePool := (.node gPool3p58_pool58_part_0009
    gPool3p58_pool58_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0014 : BasePool := (.node gPool3p58_pool58_part_0006
    gPool3p58_pool58_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0015 : BasePool := (.leaf ⟨((-4131,
    -5592, -2520), (-408, -2781, 6840), (-6120, 3960, 1245)), 0, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0016 : BasePool := (.leaf ⟨((-4779,
    1860, 5328), (1380, 7155, -1260), (-5472, 180, -4971)), 0, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0017 : BasePool := (.node gPool3p58_pool58_part_0015
    gPool3p58_pool58_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0018 : BasePool := (.leaf ⟨((-6219,
    2520, 3108), (2520, -1995, 6660), (3108, 6660, 819)), 0, 2, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0019 : BasePool := (.leaf ⟨((-3123, 5964,
    3060), (4020, -1035, 6120), (5364, 4248, -2805)), 0, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0020 : BasePool := (.node gPool3p58_pool58_part_0018
    gPool3p58_pool58_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0021 : BasePool := (.node gPool3p58_pool58_part_0017
    gPool3p58_pool58_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0022 : BasePool := (.leaf ⟨((6453,
    3096, 1860), (-3240, 6645, 180), (-1596, -972, 7155)), 0, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0023 : BasePool := (.leaf ⟨((4275, 5700,
    1980), (5916, -4437, 0), (1188, 1584, -7125)), 0, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0024 : BasePool := (.node gPool3p58_pool58_part_0022
    gPool3p58_pool58_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0025 : BasePool := (.leaf ⟨((-1077, 1080,
    -7236), (-6264, -3915, 348), (-3780, 6180, 1485)), 0, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0026 : BasePool := (.leaf ⟨((-4131, -3240,
    -5208), (6120, -2595, -3240), (-408, -6120, 4131)), 0, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0027 : BasePool := (.node gPool3p58_pool58_part_0025
    gPool3p58_pool58_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0028 : BasePool := (.node gPool3p58_pool58_part_0024
    gPool3p58_pool58_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0029 : BasePool := (.node gPool3p58_pool58_part_0021
    gPool3p58_pool58_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0030 : BasePool := (.node gPool3p58_pool58_part_0014
    gPool3p58_pool58_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0031 : BasePool := (.leaf ⟨((-2689, 6698, 1610), (6650,
    2975, -1270), (-1798, 986, -7105)), 1, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0032 : BasePool := (.leaf ⟨((4561, -4802, -3290), (-4130,
    -5615, 2470), (-4102, 314, -6145)), 1, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0033 : BasePool := (.node gPool3p58_pool58_part_0031
    gPool3p58_pool58_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0034 : BasePool := (.leaf ⟨((4207, -5774, -1910), (-5474,
    -4607, 1870), (-2650, 350, -6895)), 1, 1, 7,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0035 : BasePool := (.leaf ⟨((4369, 442, 5950), (-5930,
    1135,
    4270), (-658, -7294, 1025)), 1, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0036 : BasePool := (.node gPool3p58_pool58_part_0034
    gPool3p58_pool58_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0037 : BasePool := (.node gPool3p58_pool58_part_0033
    gPool3p58_pool58_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0038 : BasePool := (.leaf ⟨((2129, -5878, 3950), (-5990,
    -3695, -2270), (3778, -2546, -5825)), 1,
    1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0039 : BasePool := (.leaf ⟨((-5375, -1850, -4730), (-362,
    7009, -2330), (5066, -1462, -5185)), 1, 1,
    14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0040 : BasePool := (.node gPool3p58_pool58_part_0038
    gPool3p58_pool58_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0041 : BasePool := (.leaf ⟨((6271, 478, -3890), (3470,
    2735,
    5930), (1822, -6854, 2095)), 1, 1,
    14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0042 : BasePool := (.leaf ⟨((5249, -4930, 1682), (-782,
    1615, 7174), (-5150, -5270, 625)), 1, 2, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0043 : BasePool := (.node gPool3p58_pool58_part_0041
    gPool3p58_pool58_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0044 : BasePool := (.node gPool3p58_pool58_part_0040
    gPool3p58_pool58_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0045 : BasePool := (.node gPool3p58_pool58_part_0037
    gPool3p58_pool58_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0046 : BasePool := (.leaf ⟨((4847, -5110, -2254), (3850,
    895, 6250), (-4046, -5270,
    3247)), 1, 2, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0047 : BasePool := (.leaf ⟨((7009, -2270, -638), (-562,
    335,
    -7366), (2290, 7030, 145)), 1,
    2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0048 : BasePool := (.node gPool3p58_pool58_part_0046
    gPool3p58_pool58_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0049 : BasePool := (.leaf ⟨((-3089, -2330, -6302), (6698,
    -1615, -2686), (-530, -6830, 2785)),
    1, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0050 : BasePool := (.leaf ⟨((6673, 2470, 2014), (-2470,
    1055, 6890), (2014, -6890, 1777)), 1, 2,
    10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0051 : BasePool := (.node gPool3p58_pool58_part_0049
    gPool3p58_pool58_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0052 : BasePool := (.node gPool3p58_pool58_part_0048
    gPool3p58_pool58_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0053 : BasePool := (.leaf ⟨((5633, 1910, 4394), (4790,
    -2095, -5230), (-106, 6830,
    -2833)), 1, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0054 : BasePool := (.leaf ⟨((3745, 3970, 4990), (-6034,
    335,
    4262), (2062, -6230, 3409)),
    1, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0055 : BasePool := (.node gPool3p58_pool58_part_0053
    gPool3p58_pool58_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0056 : BasePool := (.leaf ⟨((1825, -6770, 2350), (-7166,
    -1745, 538), (62, -2410, -6991)),
    1, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0057 : BasePool := (.leaf ⟨((-4607, 1870, -5474), (350,
    -6895, -2650), (-5774, -1910, 4207)), 1, 3,
    14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0058 : BasePool := (.node gPool3p58_pool58_part_0056
    gPool3p58_pool58_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0059 : BasePool := (.node gPool3p58_pool58_part_0055
    gPool3p58_pool58_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0060 : BasePool := (.node gPool3p58_pool58_part_0052
    gPool3p58_pool58_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0061 : BasePool := (.node gPool3p58_pool58_part_0045
    gPool3p58_pool58_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0062 : BasePool := (.node gPool3p58_pool58_part_0030
    gPool3p58_pool58_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0063 : BasePool := (.leaf ⟨((-4465, 5570, -1930), (446,
    -2095,
    -7078), (-5878, -4390, 929)), 1, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0064 : BasePool := (.leaf ⟨((-4465, 3170, 4970), (-5614,
    -385,
    -4798), (-1798, -6670, 2639)), 1, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0065 : BasePool := (.node gPool3p58_pool58_part_0063
    gPool3p58_pool58_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0066 : BasePool := (.leaf ⟨((-3953, 6154, 1090), (5846,
    4097, -1930), (-2210, -170, -7055)), 1, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0067 : BasePool := (.leaf ⟨((3281, -6358, -1870), (4730,
    785,
    5630), (-4642, -3694, 4415)), 1, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0068 : BasePool := (.node gPool3p58_pool58_part_0066
    gPool3p58_pool58_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0069 : BasePool := (.node gPool3p58_pool58_part_0065
    gPool3p58_pool58_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0070 : BasePool := (.leaf ⟨((4625, -3502, 4586),
    (2350, 6511, 2602), (-5270, -170, 5185)), 1, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0071 : BasePool := (.leaf ⟨((-1025, 154, -7322), (-6230,
    -3905, 790), (-3850, 6278, 671)), 1, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0072 : BasePool := (.node gPool3p58_pool58_part_0070
    gPool3p58_pool58_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0073 : BasePool := (.leaf ⟨((-3745, -2062, -6034),
    (-4990, -3409, 4262), (-3970, 6230, 335)), 1, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0074 : BasePool := (.leaf ⟨((-4927, 4250, 3514), (3590,
    -1105, 6370), (4186, 5950, -1327)), 2, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0075 : BasePool := (.node gPool3p58_pool58_part_0073
    gPool3p58_pool58_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0076 : BasePool := (.node gPool3p58_pool58_part_0072
    gPool3p58_pool58_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0077 : BasePool := (.node gPool3p58_pool58_part_0069
    gPool3p58_pool58_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0078 : BasePool := (.leaf ⟨((-5249,
    -530, -5182), (-1682, 7135, 974), (4930, 1870, -5185)), 2, 2, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0079 : BasePool := (.leaf ⟨((-1711, 3290,
    -6398), (6902, -1105, -2414), (-2030, -6530, -2815)), 2, 2, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0080 : BasePool := (.node gPool3p58_pool58_part_0078
    gPool3p58_pool58_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0081 : BasePool := (.leaf ⟨((3313,
    -6530, 1034), (6610, 3295, -370), (-134, 1090, 7313)), 2, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0082 : BasePool := (.leaf ⟨((5839, 3850,
    2402), (2198, 1025, -6986), (-3970, 6230, -335)), 2, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0083 : BasePool := (.node gPool3p58_pool58_part_0081
    gPool3p58_pool58_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0084 : BasePool := (.node gPool3p58_pool58_part_0080
    gPool3p58_pool58_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0085 : BasePool := (.leaf ⟨((3505, -5930, 2690), (-4874,
    -4415, -3382), (4318, -170, -6001)), 2, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0086 : BasePool := (.leaf ⟨((-7247, 1450, 254), (230,
    -145,
    7390), (1454, 7250, 97)), 2, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0087 : BasePool := (.node gPool3p58_pool58_part_0085
    gPool3p58_pool58_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0088 : BasePool := (.leaf ⟨((-3247, 1610, -6446), (-5270,
    3745, 3590), (4046, 6170, -497)), 2, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0089 : BasePool := (.leaf ⟨((4561, -3290, 4802), (4102,
    6145, 314), (-4130, 2470, 5615)), 2, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0090 : BasePool := (.node gPool3p58_pool58_part_0088
    gPool3p58_pool58_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0091 : BasePool := (.node gPool3p58_pool58_part_0087
    gPool3p58_pool58_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0092 : BasePool := (.node gPool3p58_pool58_part_0084
    gPool3p58_pool58_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0093 : BasePool := (.node gPool3p58_pool58_part_0077
    gPool3p58_pool58_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0094 : BasePool := (.leaf ⟨((6481, 370, 3542), (958,
    -7265,
    -994), (3430, 1330, -6415)), 2,
    3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0095 : BasePool := (.leaf ⟨((545, 4130, -6110), (-3934,
    5345, 3262), (6238, 3010, 2591)), 2, 3, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0096 : BasePool := (.node gPool3p58_pool58_part_0094
    gPool3p58_pool58_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0097 : BasePool := (.leaf ⟨((-833, 7150, 1694), (1870,
    1855,
    -6910), (-7106, -350, -2017)), 2, 3,
    17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0098 : BasePool := (.leaf ⟨((-4495, -2590, -5270),
    (-5858,
    1519, 4250), (-406, 6758, -2975)), 2, 4, 1,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0099 : BasePool := (.node gPool3p58_pool58_part_0097
    gPool3p58_pool58_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0100 : BasePool := (.node gPool3p58_pool58_part_0096
    gPool3p58_pool58_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0101 : BasePool := (.leaf ⟨((-7295, -1190, 230), (1078,
    -5729, 4550), (-554, 4522, 5825)),
    2, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0102 : BasePool := (.leaf ⟨((3281, -6358, 1870), (4730,
    785,
    -5630), (4642, 3694, 4415)), 2, 4, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0103 : BasePool := (.node gPool3p58_pool58_part_0101
    gPool3p58_pool58_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0104 : BasePool := (.leaf ⟨((-5105, 4990, -1930), (-5122,
    -5329, -230), (-1546, 1178, 7135)), 2, 4,
    7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0105 : BasePool := (.leaf ⟨((-4495, 5510, -2030), (4522,
    4879, 3230), (3746, 722, -6335)), 2, 4, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0106 : BasePool := (.node gPool3p58_pool58_part_0104
    gPool3p58_pool58_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0107 : BasePool := (.node gPool3p58_pool58_part_0103
    gPool3p58_pool58_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0108 : BasePool := (.node gPool3p58_pool58_part_0100
    gPool3p58_pool58_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0109 : BasePool := (.leaf ⟨((1343, -7174, -1190), (5174,
    1793, -4970), (5110, 70,
    5345)), 2, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0110 : BasePool := (.leaf ⟨((-145, 2042, -7106), (5510,
    4769, 1258), (4930, -5270,
    -1615)), 2, 6, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0111 : BasePool := (.node gPool3p58_pool58_part_0109
    gPool3p58_pool58_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0112 : BasePool := (.leaf ⟨((1055, -442, 7306), (-6890,
    2431, 1142), (-2470,
    -6970, -65)), 2, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0113 : BasePool := (.leaf ⟨((4255, -2210, 5630), (4030,
    -4097, -4654), (4510, 5746,
    -1153)), 2, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0114 : BasePool := (.node gPool3p58_pool58_part_0112
    gPool3p58_pool58_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0115 : BasePool := (.node gPool3p58_pool58_part_0111
    gPool3p58_pool58_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0116 : BasePool := (.leaf ⟨((785, -7162, 1666), (2870,
    1841,
    6562), (-6770,
    -50, 2975)), 2, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0117 : BasePool := (.leaf ⟨((6655, 2374, -2182), (-470,
    5665, 4730), (3190, -4118,
    5249)), 2, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0118 : BasePool := (.node gPool3p58_pool58_part_0116
    gPool3p58_pool58_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0119 : BasePool := (.leaf ⟨((6305, 3662, 1234), (-1010,
    3841, -6238), (-3730, 5150,
    3775)), 2, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0120 : BasePool := (.leaf ⟨((-385, -4798, 5614), (6670,
    -2639, -1798), (3170, 4970, 4465)),
    2, 6, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0121 : BasePool := (.node gPool3p58_pool58_part_0119
    gPool3p58_pool58_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0122 : BasePool := (.node gPool3p58_pool58_part_0118
    gPool3p58_pool58_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0123 : BasePool := (.node gPool3p58_pool58_part_0115
    gPool3p58_pool58_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0124 : BasePool := (.node gPool3p58_pool58_part_0108
    gPool3p58_pool58_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0125 : BasePool := (.node gPool3p58_pool58_part_0093
    gPool3p58_pool58_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0126 : BasePool := (.node gPool3p58_pool58_part_0062
    gPool3p58_pool58_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0127 : BasePool := (.leaf ⟨((7295, -898, 814),
    (-1090, -2689, 6802), (-530, -6830, -2785)), 2, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0128 : BasePool := (.leaf ⟨((-7105, -2050, -50),
    (290, -1183, 7294), (-2030, 7006, 1217)), 2, 6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0129 : BasePool := (.node gPool3p58_pool58_part_0127
    gPool3p58_pool58_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0130 : BasePool := (.leaf ⟨((6145, 1450, -3850),
    (1450, 5713, 4466), (3850, -4466, 4463)), 2, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0131 : BasePool := (.leaf ⟨((-3745, 6170, -1610), (-3590,
    -497, 6446), (5270, 4046, 3247)), 2, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0132 : BasePool := (.node gPool3p58_pool58_part_0130
    gPool3p58_pool58_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0133 : BasePool := (.node gPool3p58_pool58_part_0129
    gPool3p58_pool58_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0134 : BasePool := (.leaf ⟨((-3535, 6370,
    -1270), (-2078, -2479, -6650), (-6154, -2822, 2975)), 3, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0135 : BasePool := (.leaf ⟨((2527, 2486,
    6490), (5786, 3073, -3430), (-3850, 6250, -895)), 3, 1, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0136 : BasePool := (.node gPool3p58_pool58_part_0134
    gPool3p58_pool58_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0137 : BasePool := (.leaf ⟨((-4591, 2662,
    5150), (5770, 2735, 3730), (-562, 6334, -3775)), 3, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0138 : BasePool := (.leaf ⟨((-3857, 3074, -5510),
    (-5726, 1007, 4570), (2650, 6650, 1855)), 3, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0139 : BasePool := (.node gPool3p58_pool58_part_0137
    gPool3p58_pool58_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0140 : BasePool := (.node gPool3p58_pool58_part_0136
    gPool3p58_pool58_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0141 : BasePool := (.node gPool3p58_pool58_part_0133
    gPool3p58_pool58_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0142 : BasePool := (.leaf ⟨((-1327, 5950, -4186), (-6370,
    1105, 3590), (3514, 4250, 4927)), 3, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0143 : BasePool := (.leaf ⟨((7343, -290, -826), (50,
    7105,
    -2050), (874, 2030, 7057)), 3, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0144 : BasePool := (.node gPool3p58_pool58_part_0142
    gPool3p58_pool58_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0145 : BasePool := (.leaf ⟨((6833, -1310, -2506), (-350,
    -6895, 2650), (-2806, -2330, -6433)), 3, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0146 : BasePool := (.leaf ⟨((4321, -1210, 5878), (-2378,
    6305, 3046), (-5510, -3670, 3295)), 3, 2, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0147 : BasePool := (.node gPool3p58_pool58_part_0145
    gPool3p58_pool58_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0148 : BasePool := (.node gPool3p58_pool58_part_0144
    gPool3p58_pool58_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0149 : BasePool := (.leaf ⟨((-7201, 1630, -418), (782,
    1615,
    -7174), (-1490, -7030, -1745)), 3, 2, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0150 : BasePool := (.leaf ⟨((-2017, 6910, 1694), (-350,
    -1855, 7150), (7106, 1870, 833)), 3, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0151 : BasePool := (.node gPool3p58_pool58_part_0149
    gPool3p58_pool58_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0152 : BasePool := (.leaf ⟨((4097, -6110, -754), (2210,
    2305, -6670), (5746, 3470, 3103)), 3, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0153 : BasePool := (.leaf ⟨((4607, 5710, 926), (-4930,
    4495,
    -3190), (-3026, 1370, 6607)), 3, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0154 : BasePool := (.node gPool3p58_pool58_part_0152
    gPool3p58_pool58_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0155 : BasePool := (.node gPool3p58_pool58_part_0151
    gPool3p58_pool58_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0156 : BasePool := (.node gPool3p58_pool58_part_0148
    gPool3p58_pool58_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0157 : BasePool := (.node gPool3p58_pool58_part_0141
    gPool3p58_pool58_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0158 : BasePool := (.leaf ⟨((-5423, 2270, 4486), (-4930,
    -3695, -4090), (986, -5990,
    4223)), 3, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0159 : BasePool := (.leaf ⟨((5441, 1462, 4790), (-2630,
    -5185, 4570), (4262, -5066,
    -3295)), 3, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0160 : BasePool := (.node gPool3p58_pool58_part_0158
    gPool3p58_pool58_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0161 : BasePool := (.leaf ⟨((6511, -3298, -1190), (-3010,
    -6545, 1670), (-1798,
    -986, -7105)), 3, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0162 : BasePool := (.leaf ⟨((-7265, -1330, 370), (-1198,
    5089, -5230), (686, -5198,
    -5215)), 3, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0163 : BasePool := (.node gPool3p58_pool58_part_0161
    gPool3p58_pool58_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0164 : BasePool := (.node gPool3p58_pool58_part_0160
    gPool3p58_pool58_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0165 : BasePool := (.leaf ⟨((1073, -4814, 5510), (4286,
    4927, 3470),
    (-5930, 2690, 3505)), 3, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0166 : BasePool := (.leaf ⟨((6545, 2290, 2570), (-238,
    5809,
    -4570), (-3434,
    3962, 5215)), 3, 4, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0167 : BasePool := (.node gPool3p58_pool58_part_0165
    gPool3p58_pool58_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0168 : BasePool := (.leaf ⟨((2111, -6902, -1610), (-3430,
    -2465, 6070),
    (-6202, -986, -3905)), 4, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0169 : BasePool := (.leaf ⟨((-6463, 3466, -950), (2666,
    3313, -6050), (-2410,
    -5630, -4145)), 4, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0170 : BasePool := (.node gPool3p58_pool58_part_0168
    gPool3p58_pool58_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0171 : BasePool := (.node gPool3p58_pool58_part_0167
    gPool3p58_pool58_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0172 : BasePool := (.node gPool3p58_pool58_part_0164
    gPool3p58_pool58_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0173 : BasePool := (.leaf ⟨((2479, -6370, 2822), (2078,
    3535, 6154), (-6650, -1270, 2975)), 4, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0174 : BasePool := (.leaf ⟨((3281, 1870, 6358), (1342,
    -7135,
    1406), (6490, 530, -3505)), 4, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0175 : BasePool := (.node gPool3p58_pool58_part_0173
    gPool3p58_pool58_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0176 : BasePool := (.leaf ⟨((-3551, 3410, -5518), (-5518,
    -4895, 526), (-3410, 4370, 4895)), 4, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0177 : BasePool := (.leaf ⟨((-2591, -3010, -6238),
    (-3262,
    -5345, 3934), (-6110, 4130, 545)), 4, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0178 : BasePool := (.node gPool3p58_pool58_part_0176
    gPool3p58_pool58_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0179 : BasePool := (.node gPool3p58_pool58_part_0175
    gPool3p58_pool58_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0180 : BasePool := (.leaf ⟨((6415, -1330,
    -3430), (994, 7265, -958), (3542, 370, 6481)), 4, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0181 : BasePool := (.leaf ⟨((1681, 1430, 7058),
    (2858, -6785, 694), (6610, 2570, -2095)), 4, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0182 : BasePool := (.node gPool3p58_pool58_part_0180
    gPool3p58_pool58_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0183 : BasePool := (.leaf ⟨((6511, 1190, -3298),
    (-1498, -5345, -4886), (-3170, 4970, -4465)), 4, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0184 : BasePool := (.leaf ⟨((5713, -1450, 4466),
    (4390, 4145, -4270), (-1666, 5950, 4063)), 4, 3, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0185 : BasePool := (.node gPool3p58_pool58_part_0183
    gPool3p58_pool58_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0186 : BasePool := (.node gPool3p58_pool58_part_0182
    gPool3p58_pool58_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0187 : BasePool := (.node gPool3p58_pool58_part_0179
    gPool3p58_pool58_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0188 : BasePool := (.node gPool3p58_pool58_part_0172
    gPool3p58_pool58_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0189 : BasePool := (.node gPool3p58_pool58_part_0157
    gPool3p58_pool58_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0190 : BasePool := (.leaf ⟨((6719, -2870, -1142), (2842,
    6815, -406), (1210, -70, 7295)), 4, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0191 : BasePool := (.leaf ⟨((-1777, 1930, -6914), (-5350,
    -5105, -50), (-4786, 4990, 2623)), 4, 3, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0192 : BasePool := (.node gPool3p58_pool58_part_0190
    gPool3p58_pool58_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0193 : BasePool := (.leaf ⟨((895, -5110, 5270), (-4922,
    3521, 4250), (-5446, -4022, -2975)), 4, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0194 : BasePool := (.leaf ⟨((-7153, 154, 1870), (-154,
    7297,
    -1190), (-1870, -1190, -7055)), 4, 4, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0195 : BasePool := (.node gPool3p58_pool58_part_0193
    gPool3p58_pool58_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0196 : BasePool := (.node gPool3p58_pool58_part_0192
    gPool3p58_pool58_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0197 : BasePool := (.leaf ⟨((3425, -3950, 5230), (5378,
    -1679, -4790), (3746, 6022, 2095)), 4, 4,
    5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0198 : BasePool := (.leaf ⟨((6305, -3590, -1430), (-3862,
    -5759, -2570), (134, 2938, -6785)), 4, 4, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0199 : BasePool := (.node gPool3p58_pool58_part_0197
    gPool3p58_pool58_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0200 : BasePool := (.leaf ⟨((-7217, -94, 1610), (-1406,
    3983, -6070), (-790, -6230, -3905)), 4, 4,
    11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0201 : BasePool := (.leaf ⟨((6593, 2326, 2410), (2074,
    1343,
    -6970), (-2630, 6890, 545)), 4, 4, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0202 : BasePool := (.node gPool3p58_pool58_part_0200
    gPool3p58_pool58_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0203 : BasePool := (.node gPool3p58_pool58_part_0199
    gPool3p58_pool58_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0204 : BasePool := (.node gPool3p58_pool58_part_0196
    gPool3p58_pool58_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0205 : BasePool := (.leaf ⟨((-5839, -3698, -2630), (4510,
    -4255, -4030), (502,
    -4786, 5615)), 4, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0206 : BasePool := (.leaf ⟨((4321, -5878, -1210), (-5510,
    -3295, -3670), (2378,
    3046, -6305)), 4, 4, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0207 : BasePool := (.node gPool3p58_pool58_part_0205
    gPool3p58_pool58_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0208 : BasePool := (.leaf ⟨((6145, 2210, 3470), (-3950,
    4913, 3866),
    (-1150, -5066, 5263)), 4, 6, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0209 : BasePool := (.leaf ⟨((6415, -994, 3542), (1330,
    7265,
    -370), (-3430,
    958, 6481)), 4, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0210 : BasePool := (.node gPool3p58_pool58_part_0208
    gPool3p58_pool58_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0211 : BasePool := (.node gPool3p58_pool58_part_0207
    gPool3p58_pool58_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0212 : BasePool := (.leaf ⟨((-4495, -2030, -5510), (2590,
    -6913, 434),
    (-5270, -1666, 4913)), 4, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0213 : BasePool := (.leaf ⟨((-2305, 5770, -4010), (-6970,
    -1343, 2074),
    (890, 4426, 5857)), 4, 6, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0214 : BasePool := (.node gPool3p58_pool58_part_0212
    gPool3p58_pool58_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0215 : BasePool := (.leaf ⟨((-4945, 4690, -2870), (-4690,
    -1583,
    5494), (2870, 5494, 4033)), 4, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0216 : BasePool := (.leaf ⟨((-7265, 686, -1198), (-370,
    5215, 5230),
    (1330, 5198, -5089)), 4, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0217 : BasePool := (.node gPool3p58_pool58_part_0215
    gPool3p58_pool58_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0218 : BasePool := (.node gPool3p58_pool58_part_0214
    gPool3p58_pool58_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0219 : BasePool := (.node gPool3p58_pool58_part_0211
    gPool3p58_pool58_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0220 : BasePool := (.node gPool3p58_pool58_part_0204
    gPool3p58_pool58_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0221 : BasePool := (.leaf ⟨((1615, -6970,
    1870), (7174, 1343, -1190), (782, 2074, 7055)), 3, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0222 : BasePool := (.leaf ⟨((-5375, 2750, -4270),
    (4730, 4975, -2750), (1850, -4730, -5375)), 4, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0223 : BasePool := (.node gPool3p58_pool58_part_0221
    gPool3p58_pool58_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0224 : BasePool := (.leaf ⟨((-5185, 5270,
    -170), (-670, -895, -7310), (-5230, -5110, 1105)), 2, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0225 : BasePool := (.leaf ⟨((-7295, 230, -1190),
    (530, 7135, -1870), (1090, -1930, -7055)), 3, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0226 : BasePool := (.node gPool3p58_pool58_part_0224
    gPool3p58_pool58_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0227 : BasePool := (.node gPool3p58_pool58_part_0223
    gPool3p58_pool58_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0228 : BasePool := (.leaf ⟨((6909,
    -2160, -1512), (2160, 2205, 6720), (-1512, -6720, 2691)), 0, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0229 : BasePool := (.leaf ⟨((3051, 6732,
    240), (-468, -51, 7380), (6720, -3060, 405)), 0, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0230 : BasePool := (.node gPool3p58_pool58_part_0228
    gPool3p58_pool58_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0231 : BasePool := (.leaf ⟨((1035, 6888,
    -2484), (7320, -1035, 180), (-180, -2484, -6963)), 0, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0232 : BasePool := (.leaf ⟨((4053, -3780,
    -4896), (-5796, -4365, -1428), (-2160, 4620, -5355)), 0, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0233 : BasePool := (.node gPool3p58_pool58_part_0231
    gPool3p58_pool58_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0234 : BasePool := (.node gPool3p58_pool58_part_0230
    gPool3p58_pool58_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0235 : BasePool := (.node gPool3p58_pool58_part_0227
    gPool3p58_pool58_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0236 : BasePool := (.leaf ⟨((1035, 6120, 4020), (4536,
    -3723, 4500), (5748, 1836, -4275)), 0, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0237 : BasePool := (.leaf ⟨((-6477, 1836, -3060), (-180,
    6165, 4080), (3564, 3648, -5355)), 0, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0238 : BasePool := (.node gPool3p58_pool58_part_0236
    gPool3p58_pool58_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0239 : BasePool := (.leaf ⟨((-5185, 5270, 170), (-5158,
    -5119, 1370), (1094, 842, 7265)), 1, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0240 : BasePool := (.leaf ⟨((385,
    -7370, -470), (-6538, -559, 3410), (-3434, 238, -6545)), 1, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0241 : BasePool := (.node gPool3p58_pool58_part_0239
    gPool3p58_pool58_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0242 : BasePool := (.node gPool3p58_pool58_part_0238
    gPool3p58_pool58_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0243 : BasePool := (.leaf ⟨((-2017, -6910, 1694), (350,
    -1855, -7150), (7106, -1870, 833)), 1, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0244 : BasePool := (.leaf ⟨((2465, -4930, -4930), (6914,
    1055, 2402), (-898, -5410, 4961)), 1, 2, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0245 : BasePool := (.node gPool3p58_pool58_part_0243
    gPool3p58_pool58_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0246 : BasePool := (.leaf ⟨((1825, 2350, -6770), (62,
    -6991,
    -2410), (-7166, 538, -1745)), 1, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0247 : BasePool := (.leaf ⟨((-5887, 290, -4466), (-1870,
    6545, 2890), (4066, 3430, -5137)), 2, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0248 : BasePool := (.node gPool3p58_pool58_part_0246
    gPool3p58_pool58_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0249 : BasePool := (.node gPool3p58_pool58_part_0245
    gPool3p58_pool58_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0250 : BasePool := (.node gPool3p58_pool58_part_0242
    gPool3p58_pool58_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0251 : BasePool := (.node gPool3p58_pool58_part_0235
    gPool3p58_pool58_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0252 : BasePool := (.node gPool3p58_pool58_part_0220
    gPool3p58_pool58_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0253 : BasePool := (.node gPool3p58_pool58_part_0189
    gPool3p58_pool58_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0254 : BasePool := (.node gPool3p58_pool58_part_0126
    gPool3p58_pool58_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0255 : BasePool := (.leaf ⟨((-5857, -2074, -4010),
    (-4426,
    1343, 5770),
    (-890, 6970, -2305)), 2, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0256 : BasePool := (.leaf ⟨((-97, -6754, 3010), (7154,
    -847,
    -1670), (1870,
    2890, 6545)), 2, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0257 : BasePool := (.node gPool3p58_pool58_part_0255
    gPool3p58_pool58_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0258 : BasePool := (.leaf ⟨((-5903, 754, -4390), (-3746,
    3103, 5570), (2410,
    6670, -2095)), 2, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0259 : BasePool := (.leaf ⟨((1055, 7286, -698), (-6070,
    1265, 4030), (4090, -2,
    6161)), 2, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0260 : BasePool := (.node gPool3p58_pool58_part_0258
    gPool3p58_pool58_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0261 : BasePool := (.node gPool3p58_pool58_part_0257
    gPool3p58_pool58_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0262 : BasePool := (.leaf ⟨((-1265, -7274, -418), (5830,
    -1265, 4370),
    (-4370, 418, 5951)), 2, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0263 : BasePool := (.leaf ⟨((-1951, 7090, 782), (-6782,
    -2095, 2074), (2210,
    -170, 7055)), 3, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0264 : BasePool := (.node gPool3p58_pool58_part_0262
    gPool3p58_pool58_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0265 : BasePool := (.leaf ⟨((2017, -7030, -1094), (2410,
    1745, -6770), (6694,
    1490, 2767)), 3, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0266 : BasePool := (.leaf ⟨((-1183, 7294, 290), (-7006,
    -1217, 2030), (2050, 50,
    7105)), 3, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0267 : BasePool := (.node gPool3p58_pool58_part_0265
    gPool3p58_pool58_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0268 : BasePool := (.node gPool3p58_pool58_part_0264
    gPool3p58_pool58_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0269 : BasePool := (.node gPool3p58_pool58_part_0261
    gPool3p58_pool58_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0270 : BasePool := (.leaf ⟨((-5825, 3950, -2270), (3502,
    6239,
    1870), (2914, 398, -6785)), 3, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0271 : BasePool := (.leaf ⟨((-337, 6634, 3250), (-1066,
    -3263, 6550),
    (7310, -170, 1105)), 4, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0272 : BasePool := (.node gPool3p58_pool58_part_0270
    gPool3p58_pool58_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0273 : BasePool := (.leaf ⟨((271, 6830, 2822), (-5678,
    -1615, 4454),
    (4730, -2330, 5185)), 4, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0274 : BasePool := (.leaf ⟨((1105, -6970, 2210), (-1286,
    2015, 6998), (-7198,
    -1430, -911)), 4, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0275 : BasePool := (.node gPool3p58_pool58_part_0273
    gPool3p58_pool58_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0276 : BasePool := (.node gPool3p58_pool58_part_0272
    gPool3p58_pool58_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0277 : BasePool := (.leaf ⟨((7217, 790, -1406), (-1610,
    3905,
    -6070), (94, 6230, 3983)), 4, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0278 : BasePool := (.leaf ⟨((6545, -2570, 2290), (-3434,
    -5215, 3962),
    (238, -4570, -5809)), 4, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0279 : BasePool := (.node gPool3p58_pool58_part_0277
    gPool3p58_pool58_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0280 : BasePool := (.leaf ⟨((5809, 1538, 4310), (-590,
    -6655, 3170),
    (4538, -2834, -5105)), 4, 4, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0281 : BasePool := (.leaf ⟨((1007, -5726, 4570), (3074,
    -3857, -5510),
    (6650, 2650, 1855)), 4, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0282 : BasePool := (.node gPool3p58_pool58_part_0280
    gPool3p58_pool58_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0283 : BasePool := (.node gPool3p58_pool58_part_0279
    gPool3p58_pool58_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0284 : BasePool := (.node gPool3p58_pool58_part_0276
    gPool3p58_pool58_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0285 : BasePool := (.node gPool3p58_pool58_part_0269
    gPool3p58_pool58_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0286 : BasePool := (.leaf ⟨((-833, 1694,
    -7150), (7106, 2017, -350), (1870, -6910, -1855)), 4, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0287 : BasePool := (.leaf ⟨((1135, -7306,
    -142), (4730, 625, 5650), (-5570, -958, 4769)), 4, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0288 : BasePool := (.node gPool3p58_pool58_part_0286
    gPool3p58_pool58_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0289 : BasePool := (.leaf ⟨((1105, 4250,
    5950), (-170, -6001, 4318), (7310, -782, -799)), 3, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0290 : BasePool := (.leaf ⟨((895, 5110, 5270),
    (-7310, 1105, 170), (-670, -5230, 5185)), 2, 0, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0291 : BasePool := (.node gPool3p58_pool58_part_0289
    gPool3p58_pool58_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0292 : BasePool := (.node gPool3p58_pool58_part_0288
    gPool3p58_pool58_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0293 : BasePool := (.leaf ⟨((-4275, 5748,
    1836), (4020, 1035, 6120), (4500, 4536, -3723)), 0, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0294 : BasePool := (.leaf ⟨((-625, 5270, -5150),
    (-394, -5185, -5258), (-7358, -170, 719)), 2, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0295 : BasePool := (.node gPool3p58_pool58_part_0293
    gPool3p58_pool58_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0296 : BasePool := (.leaf ⟨((191, 2750, 6862),
    (-5038, -4975, 2134), (5410, -4730, 1745)), 2, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0297 : BasePool := (.leaf ⟨((5825, 230, -4550), (554,
    7295, 1078), (4522, -1190, 5729)), 2, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0298 : BasePool := (.node gPool3p58_pool58_part_0296
    gPool3p58_pool58_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0299 : BasePool := (.node gPool3p58_pool58_part_0295
    gPool3p58_pool58_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0300 : BasePool := (.node gPool3p58_pool58_part_0292
    gPool3p58_pool58_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0301 : BasePool := (.leaf ⟨((6545,
    -1826, 2918), (-3230, -5425, 3850), (1190, -4682, -5599)), 3, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0302 : BasePool := (.leaf ⟨((3281,
    6490, 1342), (-6358, 3505, -1406), (-1870, -530, 7135)), 4, 3, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0303 : BasePool := (.node gPool3p58_pool58_part_0301
    gPool3p58_pool58_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0304 : BasePool := (.leaf ⟨((2465, -986, -6902), (4930,
    5423, 986), (4930, -4930, 2465)), 4, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0305 : BasePool := (.leaf ⟨((1711,
    -2030, 6902), (-6902, -2465, 986), (2030, -6670, -2465)), 2, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0306 : BasePool := (.node gPool3p58_pool58_part_0304
    gPool3p58_pool58_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0307 : BasePool := (.node gPool3p58_pool58_part_0303
    gPool3p58_pool58_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0308 : BasePool := (.leaf ⟨((-4031, 5510, 2842), (5858,
    4495, -406), (-2030, 2030, -6815)), 3, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0309 : BasePool := (.leaf ⟨((-3857, 2030, -5974), (5510,
    4495, -2030), (3074, -5510, -3857)), 4, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0310 : BasePool := (.node gPool3p58_pool58_part_0308
    gPool3p58_pool58_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0311 : BasePool := (.leaf ⟨((-1073, 4814, -5510), (-986,
    5423, 4930), (7250, 1450, -145)), 3, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0312 : BasePool := (.leaf ⟨((2431, 2890, 6358), (2890,
    -6545, 1870), (6358, 1870, -3281)), 1, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0313 : BasePool := (.node gPool3p58_pool58_part_0311
    gPool3p58_pool58_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0314 : BasePool := (.node gPool3p58_pool58_part_0310
    gPool3p58_pool58_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0315 : BasePool := (.node gPool3p58_pool58_part_0307
    gPool3p58_pool58_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0316 : BasePool := (.node gPool3p58_pool58_part_0300
    gPool3p58_pool58_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0317 : BasePool := (.node gPool3p58_pool58_part_0285
    gPool3p58_pool58_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0318 : BasePool := (.leaf ⟨((1105, 1330, -7190), (170,
    7265,
    1370), (7310, -370,
    1055)), 1, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0319 : BasePool := (.leaf ⟨((2205, 4080, -5760), (6672,
    765,
    3096), (2304, -6120, -3453)),
    0, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0320 : BasePool := (.node gPool3p58_pool58_part_0318
    gPool3p58_pool58_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0321 : BasePool := (.leaf ⟨((-3075, 6480, -1800), (-2448,
    765, 6936), (6264, 3480, 1827)),
    0, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0322 : BasePool := (.leaf ⟨((6915, 720, 2520), (720,
    6315,
    -3780), (-2520, 3780, 5835)), 0, 0, 16,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0323 : BasePool := (.node gPool3p58_pool58_part_0321
    gPool3p58_pool58_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0324 : BasePool := (.node gPool3p58_pool58_part_0320
    gPool3p58_pool58_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0325 : BasePool := (.leaf ⟨((4625, 5270, -2350), (-50,
    -2975, -6770), (-5770, 4250, -1825)),
    1, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0326 : BasePool := (.leaf ⟨((-4705, -3190, -4730),
    (-5390,
    4495, 2330), (1870, 4930, -5185)), 2, 0,
    10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0327 : BasePool := (.node gPool3p58_pool58_part_0325
    gPool3p58_pool58_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0328 : BasePool := (.leaf ⟨((-6145, 2470, -3290), (3470,
    -65, -6530), (-2210, -6970, -1105)), 4,
    0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0329 : BasePool := (.leaf ⟨((-7055, 170, 2210), (-1870,
    -4415, -5630), (1190, -5930, 4255)), 4, 0,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0330 : BasePool := (.node gPool3p58_pool58_part_0328
    gPool3p58_pool58_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0331 : BasePool := (.node gPool3p58_pool58_part_0327
    gPool3p58_pool58_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0332 : BasePool := (.node gPool3p58_pool58_part_0324
    gPool3p58_pool58_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0333 : BasePool := (.leaf ⟨((-3939, -5760, -2448), (5760,
    -2205, -4080), (2448,
    -4080, 5661)), 0, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0334 : BasePool := (.leaf ⟨((5355, 3060, -4080), (-3564,
    6477, 180), (3648, 1836,
    6165)), 0, 4, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0335 : BasePool := (.node gPool3p58_pool58_part_0333
    gPool3p58_pool58_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0336 : BasePool := (.leaf ⟨((-4625, -5042, 2806), (50,
    -3631, -6442), (5770, -4010,
    2305)), 1, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0337 : BasePool := (.leaf ⟨((-4607, 1870, 5474), (350,
    -6895, 2650), (5774, 1910, 4207)),
    2, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0338 : BasePool := (.node gPool3p58_pool58_part_0336
    gPool3p58_pool58_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0339 : BasePool := (.node gPool3p58_pool58_part_0335
    gPool3p58_pool58_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0340 : BasePool := (.leaf ⟨((-671, 790, 7322), (-6278,
    -3905, -154), (3850, -6230,
    1025)), 2, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0341 : BasePool := (.leaf ⟨((3695, -4930, 4090), (6386,
    2465, -2798), (502, 4930, 5489)),
    2, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0342 : BasePool := (.node gPool3p58_pool58_part_0340
    gPool3p58_pool58_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0343 : BasePool := (.leaf ⟨((5825, 3950, -2270), (-3778,
    2129, -5990), (-2546, 5878, 3695)),
    2, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0344 : BasePool := (.leaf ⟨((6655, 2890, 1430), (-3190,
    5423, 3886), (470, -4114, 6127)), 2, 6, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0345 : BasePool := (.node gPool3p58_pool58_part_0343
    gPool3p58_pool58_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0346 : BasePool := (.node gPool3p58_pool58_part_0342
    gPool3p58_pool58_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0347 : BasePool := (.node gPool3p58_pool58_part_0339
    gPool3p58_pool58_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0348 : BasePool := (.node gPool3p58_pool58_part_0332
    gPool3p58_pool58_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0349 : BasePool := (.leaf ⟨((6415, 3542, 994), (-3430,
    6481,
    -958), (-1330,
    370, 7265)), 3, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0350 : BasePool := (.leaf ⟨((3213, -3060, 5916), (5100,
    5355, 0), (-4284, 4080,
    4437)), 0, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0351 : BasePool := (.node gPool3p58_pool58_part_0349
    gPool3p58_pool58_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0352 : BasePool := (.leaf ⟨((1615, -6830, 2330), (6970,
    2095, 1310), (-1870, 1910,
    6895)), 2, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0353 : BasePool := (.leaf ⟨((-3837, -6120, -1584),
    (-3816,
    765, 6288), (-5040, 4080,
    -3555)), 0, 3, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0354 : BasePool := (.node gPool3p58_pool58_part_0352
    gPool3p58_pool58_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0355 : BasePool := (.node gPool3p58_pool58_part_0351
    gPool3p58_pool58_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0356 : BasePool := (.leaf ⟨((2133, 3456, -6180), (-720,
    -6315, -3780),
    (-7044, 1692, -1485)), 0, 4, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0357 : BasePool := (.leaf ⟨((-7105, -2030, -290), (-986,
    2465, 6902),
    (-1798, 6670, -2639)), 4, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0358 : BasePool := (.node gPool3p58_pool58_part_0356
    gPool3p58_pool58_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0359 : BasePool := (.leaf ⟨((4913, -5066, -2210), (-5270,
    -5185,
    170), (-1666, 1462, -7055)), 4, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0360 : BasePool := (.leaf ⟨((-4321, -4930, -3422),
    (-5522,
    1615, 4646),
    (-2350, 5270, -4625)), 2, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0361 : BasePool := (.node gPool3p58_pool58_part_0359
    gPool3p58_pool58_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0362 : BasePool := (.node gPool3p58_pool58_part_0358
    gPool3p58_pool58_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0363 : BasePool := (.node gPool3p58_pool58_part_0355
    gPool3p58_pool58_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0364 : BasePool := (.leaf ⟨((-2801, 5950, -3382),
    (1618, -2975, -6574), (-6650, -3230, -175)), 2, 3, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0365 : BasePool := (.leaf ⟨((5537, 2470, -4234),
    (-3850, 6145, -1450), (3034, 3290, 5887)), 3, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0366 : BasePool := (.node gPool3p58_pool58_part_0364
    gPool3p58_pool58_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0367 : BasePool := (.leaf ⟨((6545, -3410, -470),
    (-3230, -6433, 1694), (-1190, -1294, -7183)), 4, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0368 : BasePool := (.leaf ⟨((-3123, -5364, -4020),
    (3060, 2805, -6120), (5964, -4248, 1035)), 0, 1, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0369 : BasePool := (.node gPool3p58_pool58_part_0367
    gPool3p58_pool58_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0370 : BasePool := (.node gPool3p58_pool58_part_0366
    gPool3p58_pool58_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0371 : BasePool := (.leaf ⟨((-7317,
    1056, 180), (-240, -405, -7380), (-1044, -7308, 435)), 0, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0372 : BasePool := (.leaf ⟨((1073, 4814,
    5510), (-4286, 4927, -3470), (-5930, -2690, 3505)), 1, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0373 : BasePool := (.node gPool3p58_pool58_part_0371
    gPool3p58_pool58_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0374 : BasePool := (.leaf ⟨((4495,
    -1370, 5710), (5626, -1055, -4682), (1682, 7190, 401)), 1, 2, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0375 : BasePool := (.leaf ⟨((-3857, -5510,
    -3074), (-2650, -1855, 6650), (-5726, 4570, -1007)), 1, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0376 : BasePool := (.node gPool3p58_pool58_part_0374
    gPool3p58_pool58_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0377 : BasePool := (.node gPool3p58_pool58_part_0373
    gPool3p58_pool58_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0378 : BasePool := (.node gPool3p58_pool58_part_0370
    gPool3p58_pool58_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0379 : BasePool := (.node gPool3p58_pool58_part_0363
    gPool3p58_pool58_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0380 : BasePool := (.node gPool3p58_pool58_part_0348
    gPool3p58_pool58_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0381 : BasePool := (.node gPool3p58_pool58_part_0317
    gPool3p58_pool58_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0382 : BasePool := (.leaf ⟨((-625, -5650, 4730), (-958,
    4769, 5570), (-7306, -142, -1135)),
    1, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0383 : BasePool := (.leaf ⟨((6415, -1946, -3122), (3430,
    895, 6490), (-1330, -7078, 1679)), 1, 6,
    9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0384 : BasePool := (.node gPool3p58_pool58_part_0382
    gPool3p58_pool58_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0385 : BasePool := (.leaf ⟨((-4495, 5234, -2662), (-4930,
    -5185, -1870), (-3190, 638, 6641)), 1,
    6, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0386 : BasePool := (.leaf ⟨((7297, -1190, -154), (-1190,
    -7055, -1870), (154, 1870, -7153)), 2, 2, 3,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0387 : BasePool := (.node gPool3p58_pool58_part_0385
    gPool3p58_pool58_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0388 : BasePool := (.node gPool3p58_pool58_part_0384
    gPool3p58_pool58_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0389 : BasePool := (.leaf ⟨((-3551, -3410, -5518), (5518,
    -4895, -526), (-3410, -4370,
    4895)), 2, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0390 : BasePool := (.leaf ⟨((-2527, -3850, -5786),
    (-6490,
    -895, 3430), (-2486, 6250,
    -3073)), 2, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0391 : BasePool := (.node gPool3p58_pool58_part_0389
    gPool3p58_pool58_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0392 : BasePool := (.leaf ⟨((7265, 170, -1370), (1094,
    -5185, 5158), (-842,
    -5270, -5119)), 2, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0393 : BasePool := (.leaf ⟨((-3745, -6034, 2062), (-3970,
    335, -6230), (4990,
    -4262, -3409)), 2, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0394 : BasePool := (.node gPool3p58_pool58_part_0392
    gPool3p58_pool58_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0395 : BasePool := (.node gPool3p58_pool58_part_0391
    gPool3p58_pool58_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0396 : BasePool := (.node gPool3p58_pool58_part_0388
    gPool3p58_pool58_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0397 : BasePool := (.leaf ⟨((-3295, 1090, 6530), (6242,
    -1919, 3470), (2206, 7058, -65)), 3, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0398 : BasePool := (.leaf ⟨((3103, -4054, 5350), (6554,
    3103,
    -1450), (-1450, 5350, 4895)), 3, 4, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0399 : BasePool := (.node gPool3p58_pool58_part_0397
    gPool3p58_pool58_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0400 : BasePool := (.leaf ⟨((2595, 1080, -6840), (3240,
    -6645, 180), (-6120, -3060, -2805)), 0, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0401 : BasePool := (.leaf ⟨((-2205, 6720, 2160), (192,
    -2205,
    7056), (7056, 2160, 483)), 0, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0402 : BasePool := (.node gPool3p58_pool58_part_0400
    gPool3p58_pool58_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0403 : BasePool := (.node gPool3p58_pool58_part_0399
    gPool3p58_pool58_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0404 : BasePool := (.leaf ⟨((3311, -370, 6602), (-4798,
    -5215, 2114), (4550, -5230, -2575)), 1, 3, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0405 : BasePool := (.leaf ⟨((-4415, -170, 5930), (5626,
    -2465, 4118), (1882, 6970, 1601)), 2, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0406 : BasePool := (.node gPool3p58_pool58_part_0404
    gPool3p58_pool58_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0407 : BasePool := (.leaf ⟨((-4415, 3694, -4642), (5630,
    785, -4730), (-1870, -6358, -3281)), 2, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0408 : BasePool := (.leaf ⟨((1519, -4250, 5858), (6758,
    2975,
    406), (-2590, 5270, 4495)), 2, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0409 : BasePool := (.node gPool3p58_pool58_part_0407
    gPool3p58_pool58_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0410 : BasePool := (.node gPool3p58_pool58_part_0406
    gPool3p58_pool58_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0411 : BasePool := (.node gPool3p58_pool58_part_0403
    gPool3p58_pool58_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0412 : BasePool := (.node gPool3p58_pool58_part_0396
    gPool3p58_pool58_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0413 : BasePool := (.leaf ⟨((-3185,
    -3818, 5474), (-230, -5999, -4318), (6670, -2030, 2465)), 2, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0414 : BasePool := (.leaf ⟨((-145, -4930,
    -5510), (6554, 2465, -2378), (3422, -4930, 4321)), 2, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0415 : BasePool := (.node gPool3p58_pool58_part_0413
    gPool3p58_pool58_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0416 : BasePool := (.leaf ⟨((-5643, 2676,
    3960), (4620, 1485, 5580), (1224, 6732, -2805)), 0, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0417 : BasePool := (.leaf ⟨((5301, -4968, 1380),
    (-4968, -5451, -540), (1380, -540, -7245)), 0, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0418 : BasePool := (.node gPool3p58_pool58_part_0416
    gPool3p58_pool58_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0419 : BasePool := (.node gPool3p58_pool58_part_0415
    gPool3p58_pool58_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0420 : BasePool := (.leaf ⟨((2975,
    -6766, 238), (6770, 2975, -50), (-50, 238, 7391)), 2, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0421 : BasePool := (.leaf ⟨((-5105, 3170, -4310),
    (1930, -4465, -5570), (-4990, -4970, 2255)), 3, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0422 : BasePool := (.node gPool3p58_pool58_part_0420
    gPool3p58_pool58_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0423 : BasePool := (.leaf ⟨((-2305, 6970,
    -890), (-6670, -2465, -2030), (-2210, 170, 7055)), 4, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0424 : BasePool := (.leaf ⟨((7009, -638, -2270),
    (-2290, -145, -7030), (562, 7366, -335)), 1, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0425 : BasePool := (.node gPool3p58_pool58_part_0423
    gPool3p58_pool58_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0426 : BasePool := (.node gPool3p58_pool58_part_0422
    gPool3p58_pool58_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0427 : BasePool := (.node gPool3p58_pool58_part_0419
    gPool3p58_pool58_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0428 : BasePool := (.leaf ⟨((-1679, 7078, 1330), (-6490,
    -895, -3430), (-3122, -1946, 6415)), 1, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0429 : BasePool := (.leaf ⟨((-463, -1666, 7190), (-6034,
    -4063, -1330), (4250, -5950, -1105)), 1, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0430 : BasePool := (.node gPool3p58_pool58_part_0428
    gPool3p58_pool58_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0431 : BasePool := (.leaf ⟨((-2639, 6670, -1798), (-4798,
    -385, 5614), (4970, 3170, 4465)), 2, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0432 : BasePool := (.leaf ⟨((-161, -6902, -2650), (-3130,
    2465, -6230), (6698, 986, -2975)), 2, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0433 : BasePool := (.node gPool3p58_pool58_part_0431
    gPool3p58_pool58_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0434 : BasePool := (.node gPool3p58_pool58_part_0430
    gPool3p58_pool58_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0435 : BasePool := (.leaf ⟨((-1871, -3722, 6110), (-1370,
    6385, 3470), (-7022, -254, -2305)), 2, 4, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0436 : BasePool := (.leaf ⟨((-65, 6530, -3470), (-6158,
    -1969, -3590), (-4094, 2858, 5455)), 3, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0437 : BasePool := (.node gPool3p58_pool58_part_0435
    gPool3p58_pool58_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0438 : BasePool := (.leaf ⟨((1903, 5654, -4370), (4954,
    -4303, -3410), (-5150, -2050, -4895)), 3, 1, 15,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0439 : BasePool := (.leaf ⟨((2305, 2210, 6670), (5042,
    4369,
    -3190), (-4894, 5542, -145)), 3, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0440 : BasePool := (.node gPool3p58_pool58_part_0438
    gPool3p58_pool58_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0441 : BasePool := (.node gPool3p58_pool58_part_0437
    gPool3p58_pool58_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0442 : BasePool := (.node gPool3p58_pool58_part_0434
    gPool3p58_pool58_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0443 : BasePool := (.node gPool3p58_pool58_part_0427
    gPool3p58_pool58_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0444 : BasePool := (.node gPool3p58_pool58_part_0412
    gPool3p58_pool58_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0445 : BasePool := (.leaf ⟨((1489, 6998, -1870), (5510,
    145,
    4930), (4702,
    -2386, -5185)), 4, 4, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0446 : BasePool := (.leaf ⟨((-1825, -4250, 5770), (2182,
    -6001, -3730), (6826, 782,
    2735)), 4, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0447 : BasePool := (.node gPool3p58_pool58_part_0445
    gPool3p58_pool58_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0448 : BasePool := (.leaf ⟨((2431, -6358, -2890), (-4250,
    -3775, 4730), (-5542,
    106, -4895)), 4, 4, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0449 : BasePool := (.leaf ⟨((-4495, 5858, 406), (-2590,
    -1519, -6758), (-5270,
    -4250, 2975)), 2, 6, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0450 : BasePool := (.node gPool3p58_pool58_part_0448
    gPool3p58_pool58_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0451 : BasePool := (.node gPool3p58_pool58_part_0447
    gPool3p58_pool58_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0452 : BasePool := (.leaf ⟨((-1519, -6758, -2590), (4250,
    -2975,
    5270), (-5858, -406, 4495)), 3, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0453 : BasePool := (.leaf ⟨((1615, 4930, 5270), (-2686,
    5423, -4250),
    (-6698, -986, 2975)), 2, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0454 : BasePool := (.node gPool3p58_pool58_part_0452
    gPool3p58_pool58_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0455 : BasePool := (.leaf ⟨((4895, 4370, -3410), (4730,
    -5665, -470),
    (-2890, -1870, -6545)), 2, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0456 : BasePool := (.leaf ⟨((3555, 4080, -5040), (-240,
    -5661, -4752),
    (-6480, 2448, -2589)), 0, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0457 : BasePool := (.node gPool3p58_pool58_part_0455
    gPool3p58_pool58_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0458 : BasePool := (.node gPool3p58_pool58_part_0454
    gPool3p58_pool58_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0459 : BasePool := (.node gPool3p58_pool58_part_0451
    gPool3p58_pool58_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0460 : BasePool := (.leaf ⟨((-1711, -6902, 2030),
    (3290, 1105, 6530), (-6398, 2414, 2815)), 3, 4, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0461 : BasePool := (.leaf ⟨((-161, 6698, -3130), (2650,
    2975, 6230), (6902, -986, -2465)), 4, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0462 : BasePool := (.node gPool3p58_pool58_part_0460
    gPool3p58_pool58_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0463 : BasePool := (.leaf ⟨((2465, 4930, 4930), (6862,
    -2641, -790), (1234, 4838, -5455)), 4, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0464 : BasePool := (.leaf ⟨((5423, -986, 4930), (4250,
    -2975,
    -5270), (2686, 6698, -1615)), 4, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0465 : BasePool := (.node gPool3p58_pool58_part_0463
    gPool3p58_pool58_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0466 : BasePool := (.node gPool3p58_pool58_part_0462
    gPool3p58_pool58_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0467 : BasePool := (.leaf ⟨((-6895, -1310, -2330),
    (-1910, -2095, 6830), (-1870, 6970, 1615)), 4, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0468 : BasePool := (.leaf ⟨((2305, -6670, 2210), (6970,
    2465, 170), (-890, 2030, 7055)), 4, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0469 : BasePool := (.node gPool3p58_pool58_part_0467
    gPool3p58_pool58_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0470 : BasePool := (.leaf ⟨((4975, 4730, 2750), (2750,
    -5375, 4270), (4730, -1850, -5375)), 4, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0471 : BasePool := (.leaf ⟨((5619, 1692, -4500), (3708,
    -5931,
    2400), (-3060, -4080, -5355)), 0, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0472 : BasePool := (.node gPool3p58_pool58_part_0470
    gPool3p58_pool58_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0473 : BasePool := (.node gPool3p58_pool58_part_0469
    gPool3p58_pool58_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0474 : BasePool := (.node gPool3p58_pool58_part_0466
    gPool3p58_pool58_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0475 : BasePool := (.node gPool3p58_pool58_part_0459
    gPool3p58_pool58_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0476 : BasePool := (.leaf ⟨((-4145,
    -4390, -4270), (-3890, -2095, 5930), (-4730, 5570, -1135)), 4, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0477 : BasePool := (.leaf ⟨((-4495,
    5710, -1370), (5510, 3505, -3470), (-2030, -3130, -6385)), 4, 0, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0478 : BasePool := (.node gPool3p58_pool58_part_0476
    gPool3p58_pool58_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0479 : BasePool := (.leaf ⟨((-6239, -2210, 3298), (3298,
    -6305, 2014), (2210, 3170, 6305)), 1, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0480 : BasePool := (.leaf ⟨((-5999, -2030, -3818), (4318,
    -2465, -5474), (230, -6670, 3185)), 1, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0481 : BasePool := (.node gPool3p58_pool58_part_0479
    gPool3p58_pool58_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0482 : BasePool := (.node gPool3p58_pool58_part_0478
    gPool3p58_pool58_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0483 : BasePool := (.leaf ⟨((6415, -3122, 1946), (-1330,
    1679, 7078), (-3430, -6490, 895)), 2, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0484 : BasePool := (.leaf ⟨((-5663, 3434, -3290), (-2134,
    2737, 6530), (4250, 5950, -1105)), 3, 4, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0485 : BasePool := (.node gPool3p58_pool58_part_0483
    gPool3p58_pool58_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0486 : BasePool := (.leaf ⟨((2689, -1798, 6650), (1610,
    7105, 1270), (-6698, 986, 2975)), 4, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0487 : BasePool := (.leaf ⟨((-4097, 2210, -5746), (-4030,
    4255, 4510), (4654, 5630, -1153)), 4, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0488 : BasePool := (.node gPool3p58_pool58_part_0486
    gPool3p58_pool58_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0489 : BasePool := (.node gPool3p58_pool58_part_0485
    gPool3p58_pool58_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0490 : BasePool := (.node gPool3p58_pool58_part_0482
    gPool3p58_pool58_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0491 : BasePool := (.leaf ⟨((-881, -70, -7342), (2842,
    6815,
    -406), (6770, -2870, -785)), 4,
    3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0492 : BasePool := (.leaf ⟨((-5839, -2630, -3698), (-502,
    -5615, 4786), (-4510, 4030, 4255)), 4, 3,
    10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0493 : BasePool := (.node gPool3p58_pool58_part_0491
    gPool3p58_pool58_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0494 : BasePool := (.leaf ⟨((-7183, 1450, 994), (-1610,
    -7105, -1270), (706, -1450, 7217)), 4,
    3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0495 : BasePool := (.leaf ⟨((4033, -1594, 5990), (-4006,
    4783, 3970), (-4730, -5410, 1745)), 4, 4, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0496 : BasePool := (.node gPool3p58_pool58_part_0494
    gPool3p58_pool58_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0497 : BasePool := (.node gPool3p58_pool58_part_0493
    gPool3p58_pool58_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0498 : BasePool := (.leaf ⟨((-5185, -3782, -3674),
    (-5270,
    3551, 3782), (-170, 5270, -5185)),
    4, 6, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0499 : BasePool := (.leaf ⟨((-545, 2030, -7090), (-6970,
    -2465, -170), (-2410, 6670, 2095)), 4, 0,
    9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0500 : BasePool := (.node gPool3p58_pool58_part_0498
    gPool3p58_pool58_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0501 : BasePool := (.leaf ⟨((1035, 4536, -5748), (-6120,
    3723, 1836), (4020, 4500, 4275)), 0, 6,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0502 : BasePool := (.leaf ⟨((-5185, -5270, 170), (-394,
    625,
    7358), (-5258, 5150, -719)), 3, 2, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0503 : BasePool := (.node gPool3p58_pool58_part_0501
    gPool3p58_pool58_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0504 : BasePool := (.node gPool3p58_pool58_part_0500
    gPool3p58_pool58_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0505 : BasePool := (.node gPool3p58_pool58_part_0497
    gPool3p58_pool58_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0506 : BasePool := (.node gPool3p58_pool58_part_0490
    gPool3p58_pool58_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0507 : BasePool := (.node gPool3p58_pool58_part_0475
    gPool3p58_pool58_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0508 : BasePool := (.node gPool3p58_pool58_part_0444
    gPool3p58_pool58_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0509 : BasePool := (.node gPool3p58_pool58_part_0381
    gPool3p58_pool58_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p58_pool58_part_0510 : BasePool := (.node gPool3p58_pool58_part_0254
    gPool3p58_pool58_part_0509)

/-- Generated certificate root. -/
noncomputable def pool58 : BasePool := gPool3p58_pool58_part_0510

theorem pool58_ok : poolValid 17 29 dirs17 dirs29 pool58 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
