/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p68 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool68` for the quad geo pool3p68 case. -/
noncomputable abbrev gPool3p68_pool68_part_0000 : BasePool := (.leaf ⟨((3425, 1814, 6298), (230,
    -7135, 1930), (6550, -698, -3361)), 2, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0001 : BasePool := (.leaf ⟨((769, -7258, -1190), (-6650,
    -175,
    -3230), (3142, 1406, -6545)), 3, 1, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0002 : BasePool := (.node gPool3p68_pool68_part_0000
    gPool3p68_pool68_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0003 : BasePool := (.leaf ⟨((-4079, 5678, 2410), (-1870,
    1615, -6970), (-5878, -4454, 545)), 3, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0004 : BasePool := (.leaf ⟨((2801, 1618, 6650), (-5950,
    -2975,
    3230), (3382, -6574, 175)), 3, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0005 : BasePool := (.node gPool3p68_pool68_part_0003
    gPool3p68_pool68_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0006 : BasePool := (.node gPool3p68_pool68_part_0002
    gPool3p68_pool68_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0007 : BasePool := (.leaf ⟨((-961, -5270, -5098),
    (-6602, -1615, 2914), (-3190, 4930, -4495)), 3, 2, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0008 : BasePool := (.leaf ⟨((-2639, 290, -6902),
    (-3298, -6545, 986), (-6070, 3430, 2465)), 3, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0009 : BasePool := (.node gPool3p68_pool68_part_0007
    gPool3p68_pool68_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0010 : BasePool := (.leaf ⟨((-2639, 290, -6902),
    (5902, -3745, -2414), (-3590, -6370, 1105)), 3, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0011 : BasePool := (.leaf ⟨((2465, 4930, -4930),
    (-3106, -3905, -5458), (-6242, 3890, 769)), 3, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0012 : BasePool := (.node gPool3p68_pool68_part_0010
    gPool3p68_pool68_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0013 : BasePool := (.node gPool3p68_pool68_part_0009
    gPool3p68_pool68_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0014 : BasePool := (.node gPool3p68_pool68_part_0006
    gPool3p68_pool68_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0015 : BasePool := (.leaf ⟨((-385, 6670, 3170), (4046,
    -2465, 5678), (6178, 2030, -3521)), 3, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0016 : BasePool := (.leaf ⟨((5423,
    -4250, -2686), (-1450, -5105, 5150), (-4814, -3250, -4577)), 3, 2, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0017 : BasePool := (.node gPool3p68_pool68_part_0015
    gPool3p68_pool68_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0018 : BasePool := (.leaf ⟨((527, 5410, -5014), (-7310,
    1055, 370), (986, 4930, 5423)), 3, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0019 : BasePool := (.leaf ⟨((4097,
    1930, 5846), (-170, 7055, -2210), (-6154, 1090, 3953)), 3, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0020 : BasePool := (.node gPool3p68_pool68_part_0018
    gPool3p68_pool68_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0021 : BasePool := (.node gPool3p68_pool68_part_0017
    gPool3p68_pool68_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0022 : BasePool := (.leaf ⟨((-1615, -2330, 6830), (4454,
    5185, 2822), (-5678, 4730, 271)), 3, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0023 : BasePool := (.leaf ⟨((2975,
    3730, -5650), (-6766, 1855, -2338), (238, 6110, 4159)), 3, 2, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0024 : BasePool := (.node gPool3p68_pool68_part_0022
    gPool3p68_pool68_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0025 : BasePool := (.leaf ⟨((-4655, 5270, 2290), (3430,
    4913, -4334), (-4610, -1666, -5537)), 3, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0026 : BasePool := (.leaf ⟨((-145, -4250, 6050), (3190,
    5423, 3886), (-6670, 2686, 1727)), 3, 6, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0027 : BasePool := (.node gPool3p68_pool68_part_0025
    gPool3p68_pool68_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0028 : BasePool := (.node gPool3p68_pool68_part_0024
    gPool3p68_pool68_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0029 : BasePool := (.node gPool3p68_pool68_part_0021
    gPool3p68_pool68_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0030 : BasePool := (.node gPool3p68_pool68_part_0014
    gPool3p68_pool68_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0031 : BasePool := (.leaf ⟨((5665, -4066, -2462), (-1870,
    1615, -6970), (4370, 5962, 209)),
    3, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0032 : BasePool := (.leaf ⟨((-1265, 2, -7286), (-4030,
    -6161, 698), (-6070, 4090, 1055)), 3, 6, 16,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0033 : BasePool := (.node gPool3p68_pool68_part_0031
    gPool3p68_pool68_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0034 : BasePool := (.leaf ⟨((6545, -2570, -2290), (-1190,
    2927, -6686), (3230, 6286, 2177)), 3, 6,
    18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0035 : BasePool := (.leaf ⟨((-4097, 4454, 4250), (-2746,
    3247, -6050), (-5510, -4930, -145)), 4, 1, 2,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0036 : BasePool := (.node gPool3p68_pool68_part_0034
    gPool3p68_pool68_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0037 : BasePool := (.node gPool3p68_pool68_part_0033
    gPool3p68_pool68_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0038 : BasePool := (.leaf ⟨((-1055, -4090, -6070), (698,
    -6161, 4030), (-7286, 2, 1265)), 4,
    1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0039 : BasePool := (.leaf ⟨((2975, -4250, -5270), (-4102,
    -5711, 2290), (-5386, 2002, -4655)), 4, 1, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0040 : BasePool := (.node gPool3p68_pool68_part_0038
    gPool3p68_pool68_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0041 : BasePool := (.leaf ⟨((-4031, 5642, 2570), (-5510,
    -1855, -4570), (-2842, -4406, 5215)), 4, 1,
    12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0042 : BasePool := (.leaf ⟨((719, -5258, -5150), (-170,
    -5185, 5270), (-7358, -394, -625)), 4, 1, 14,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0043 : BasePool := (.node gPool3p68_pool68_part_0041
    gPool3p68_pool68_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0044 : BasePool := (.node gPool3p68_pool68_part_0040
    gPool3p68_pool68_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0045 : BasePool := (.node gPool3p68_pool68_part_0037
    gPool3p68_pool68_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0046 : BasePool := (.leaf ⟨((-2255, -4990, 4970), (7042,
    -1519, 1670), (-106, 5242,
    5215)), 4, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0047 : BasePool := (.leaf ⟨((2465, 6070, 3430), (6902,
    -2639, -290), (986, 3298, -6545)),
    4, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0048 : BasePool := (.node gPool3p68_pool68_part_0046
    gPool3p68_pool68_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0049 : BasePool := (.leaf ⟨((5425, 3230, -3850), (-5006,
    2975, -4558), (-442, 5950,
    4369)), 4, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0050 : BasePool := (.leaf ⟨((3521, -2030, 6178), (-5678,
    2465, 4046), (-3170, -6670,
    -385)), 4, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0051 : BasePool := (.node gPool3p68_pool68_part_0049
    gPool3p68_pool68_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0052 : BasePool := (.node gPool3p68_pool68_part_0048
    gPool3p68_pool68_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0053 : BasePool := (.leaf ⟨((-2465, 170, -6970), (-5626,
    -4415, 1882),
    (-4118, 5930, 1601)), 4, 2, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0054 : BasePool := (.leaf ⟨((-7199, 1610, 518), (-518,
    -4255, 6026), (1610,
    5830, 4255)), 4, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0055 : BasePool := (.node gPool3p68_pool68_part_0053
    gPool3p68_pool68_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0056 : BasePool := (.leaf ⟨((2975, 3730, 5650), (1666,
    -6385, 3338), (6562,
    -70, -3409)), 4, 2, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0057 : BasePool := (.leaf ⟨((1055, -7190, -1370), (-4682,
    401, -5710), (5626, 1682,
    -4495)), 4, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0058 : BasePool := (.node gPool3p68_pool68_part_0056
    gPool3p68_pool68_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0059 : BasePool := (.node gPool3p68_pool68_part_0055
    gPool3p68_pool68_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0060 : BasePool := (.node gPool3p68_pool68_part_0052
    gPool3p68_pool68_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0061 : BasePool := (.node gPool3p68_pool68_part_0045
    gPool3p68_pool68_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0062 : BasePool := (.node gPool3p68_pool68_part_0030
    gPool3p68_pool68_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0063 : BasePool := (.leaf ⟨((4591, -4438, -3730),
    (-5110, -5345, 70), (-2738, 2534, -6385)), 4, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0064 : BasePool := (.leaf ⟨((-1343, -2326, 6890),
    (-2074, -6593, -2630), (6970, -2410, 545)), 4, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0065 : BasePool := (.node gPool3p68_pool68_part_0063
    gPool3p68_pool68_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0066 : BasePool := (.leaf ⟨((7105, 986,
    -1798), (1670, -6545, 3010), (-1190, -3298, -6511)), 4, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0067 : BasePool := (.leaf ⟨((-6545, -238,
    3434), (-2290, 5809, -3962), (-2570, -4570, -5215)), 4, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0068 : BasePool := (.node gPool3p68_pool68_part_0066
    gPool3p68_pool68_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0069 : BasePool := (.node gPool3p68_pool68_part_0065
    gPool3p68_pool68_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0070 : BasePool := (.leaf ⟨((-4255, 3178, 5146), (1190,
    -5729, 4522), (5930, 3430, 2785)), 4, 6, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0071 : BasePool := (.leaf ⟨((7055, 2210, -170), (-2158,
    6719, -2210), (-506, 2158, 7055)), 2, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0072 : BasePool := (.node gPool3p68_pool68_part_0070
    gPool3p68_pool68_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0073 : BasePool := (.leaf ⟨((-6545, -3230, 1190), (2290,
    -2177, 6686), (-2570, 6286, 2927)), 2, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0074 : BasePool := (.leaf ⟨((2849, 2890, 6182), (682,
    6545,
    -3374), (-6790, 1870, 2255)), 3, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0075 : BasePool := (.node gPool3p68_pool68_part_0073
    gPool3p68_pool68_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0076 : BasePool := (.node gPool3p68_pool68_part_0072
    gPool3p68_pool68_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0077 : BasePool := (.node gPool3p68_pool68_part_0069
    gPool3p68_pool68_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0078 : BasePool := (.leaf ⟨((-5777, 3890, -2486), (-4510,
    -3905, 4370), (986, 4930, 5423)), 3, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0079 : BasePool := (.leaf ⟨((4465, -5570, -1930), (-5518,
    -4801, 1090), (-2074, 782, -7055)), 2, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0080 : BasePool := (.node gPool3p68_pool68_part_0078
    gPool3p68_pool68_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0081 : BasePool := (.leaf ⟨((-6049, 2282, -3590), (-4250,
    -2975, 5270), (182, 6374, 3745)), 2, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0082 : BasePool := (.leaf ⟨((-3841, 2438, 5830), (-5830,
    1265, -4370), (-2438, -6866, 1265)), 2, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0083 : BasePool := (.node gPool3p68_pool68_part_0081
    gPool3p68_pool68_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0084 : BasePool := (.node gPool3p68_pool68_part_0080
    gPool3p68_pool68_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0085 : BasePool := (.leaf ⟨((-3905, 4510, 4370), (-3890,
    -5777, 2486), (4930, -986, 5423)), 2, 6,
    12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0086 : BasePool := (.leaf ⟨((-4655, -5270, -2290),
    (-3430,
    4913, -4334), (4610, -1666, -5537)), 2, 6, 2,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0087 : BasePool := (.node gPool3p68_pool68_part_0085
    gPool3p68_pool68_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0088 : BasePool := (.leaf ⟨((-1265, -2, 7286), (4030,
    -6161,
    698), (6070, 4090, 1055)), 2, 6, 9,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0089 : BasePool := (.leaf ⟨((4255, -5930, -1190), (-5630,
    -4415, 1870), (-2210, -170, -7055)), 1, 0, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0090 : BasePool := (.node gPool3p68_pool68_part_0088
    gPool3p68_pool68_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0091 : BasePool := (.node gPool3p68_pool68_part_0087
    gPool3p68_pool68_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0092 : BasePool := (.node gPool3p68_pool68_part_0084
    gPool3p68_pool68_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0093 : BasePool := (.node gPool3p68_pool68_part_0077
    gPool3p68_pool68_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0094 : BasePool := (.leaf ⟨((-3915, 5220, 3480), (2844,
    5133, -4500),
    (-5592, -1044, -4725)), 0, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0095 : BasePool := (.leaf ⟨((143, -2926, -6790), (-5474,
    -4607, 1870),
    (-4970, 4990, -2255)), 1, 1, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0096 : BasePool := (.node gPool3p68_pool68_part_0094
    gPool3p68_pool68_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0097 : BasePool := (.leaf ⟨((-3905, -1610, -6070),
    (-6202,
    2111,
    3430), (986, 6902, -2465)), 2, 4, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0098 : BasePool := (.leaf ⟨((5455, -170, -4990), (790,
    7327,
    614),
    (4930, -986, 5423)), 2, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0099 : BasePool := (.node gPool3p68_pool68_part_0097
    gPool3p68_pool68_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0100 : BasePool := (.node gPool3p68_pool68_part_0096
    gPool3p68_pool68_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0101 : BasePool := (.leaf ⟨((1055, 7310, 370), (-5410,
    527,
    5014), (4930, -986, 5423)), 2, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0102 : BasePool := (.leaf ⟨((3151, -4318, -5110), (-6670,
    -2465,
    -2030), (-518, 5474, -4945)), 4, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0103 : BasePool := (.node gPool3p68_pool68_part_0101
    gPool3p68_pool68_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0104 : BasePool := (.leaf ⟨((2095, -2410, -6670), (-4118,
    5249, -3190), (5774, 4618, 145)), 4, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0105 : BasePool := (.leaf ⟨((5729, 3178, 3430), (-1190,
    -4255,
    5930), (4522, -5146, -2785)), 4, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0106 : BasePool := (.node gPool3p68_pool68_part_0104
    gPool3p68_pool68_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0107 : BasePool := (.node gPool3p68_pool68_part_0103
    gPool3p68_pool68_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0108 : BasePool := (.node gPool3p68_pool68_part_0100
    gPool3p68_pool68_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0109 : BasePool := (.leaf ⟨((1615, -5522,
    4646), (-4930, -4321, -3422), (5270, -2350, -4625)), 2, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0110 : BasePool := (.leaf ⟨((1615, 5522,
    -4646), (4930, -4321, -3422), (-5270, -2350, -4625)), 3, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0111 : BasePool := (.node gPool3p68_pool68_part_0109
    gPool3p68_pool68_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0112 : BasePool := (.leaf ⟨((5643,
    -1224, 4620), (-3960, 2805, 5580), (-2676, -6732, 1485)), 0, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0113 : BasePool := (.leaf ⟨((-527, 2414,
    6970), (-7310, -1105, -170), (986, -6902, 2465)), 3, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0114 : BasePool := (.node gPool3p68_pool68_part_0112
    gPool3p68_pool68_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0115 : BasePool := (.node gPool3p68_pool68_part_0111
    gPool3p68_pool68_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0116 : BasePool := (.leaf ⟨((-895, -1150, -7250), (-3850,
    -6145, 1450), (-6250, 3950, 145)), 2, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0117 : BasePool := (.leaf ⟨((-765, 3480, 6480), (-408,
    -6525, 3456), (7344, 0, 867)), 0, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0118 : BasePool := (.node gPool3p68_pool68_part_0116
    gPool3p68_pool68_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0119 : BasePool := (.leaf ⟨((-6525, 3456, -408), (0,
    -867,
    -7344), (-3480, -6480, 765)), 0, 6, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0120 : BasePool := (.leaf ⟨((3745,
    -3590, 5270), (182, -6049, -4250), (6374, 2282, -2975)), 2, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0121 : BasePool := (.node gPool3p68_pool68_part_0119
    gPool3p68_pool68_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0122 : BasePool := (.node gPool3p68_pool68_part_0118
    gPool3p68_pool68_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0123 : BasePool := (.node gPool3p68_pool68_part_0115
    gPool3p68_pool68_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0124 : BasePool := (.node gPool3p68_pool68_part_0108
    gPool3p68_pool68_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0125 : BasePool := (.node gPool3p68_pool68_part_0093
    gPool3p68_pool68_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0126 : BasePool := (.node gPool3p68_pool68_part_0062
    gPool3p68_pool68_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0127 : BasePool := (.leaf ⟨((3775, -4250, 4730), (-1882,
    -6001, -3890), (6074, 782,
    -4145)), 2, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0128 : BasePool := (.leaf ⟨((-5249, -782, 5150), (4930,
    1615, 5270), (-1682, 7174, -625)),
    2, 1, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0129 : BasePool := (.node gPool3p68_pool68_part_0127
    gPool3p68_pool68_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0130 : BasePool := (.leaf ⟨((4769, -958, -5570), (-5650,
    -625, -4730), (142, 7306, -1135)),
    2, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0131 : BasePool := (.leaf ⟨((-2575, 4550, 5230), (6602,
    3311, 370), (-2114, 4798, -5215)), 2, 1, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0132 : BasePool := (.node gPool3p68_pool68_part_0130
    gPool3p68_pool68_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0133 : BasePool := (.node gPool3p68_pool68_part_0129
    gPool3p68_pool68_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0134 : BasePool := (.leaf ⟨((-2177, -3230, -6286), (2290,
    -6545, 2570), (-6686, -1190,
    2927)), 2, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0135 : BasePool := (.leaf ⟨((-5215, -370, 5230), (686,
    7265,
    1198), (-5198, 1330, -5089)),
    2, 2, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0136 : BasePool := (.node gPool3p68_pool68_part_0134
    gPool3p68_pool68_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0137 : BasePool := (.leaf ⟨((-2161, -6970, 1198), (6698,
    -1615, 2686), (-2270, 1870,
    6785)), 2, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0138 : BasePool := (.leaf ⟨((-5567, -3170, -3694), (2270,
    -6655, 2290), (-4306, 590,
    5983)), 2, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0139 : BasePool := (.node gPool3p68_pool68_part_0137
    gPool3p68_pool68_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0140 : BasePool := (.node gPool3p68_pool68_part_0136
    gPool3p68_pool68_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0141 : BasePool := (.node gPool3p68_pool68_part_0133
    gPool3p68_pool68_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0142 : BasePool := (.leaf ⟨((1601, 3890, 6082), (4418,
    -5455,
    2326), (5710, 3130, -3505)), 2, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0143 : BasePool := (.leaf ⟨((-799, 2750, -6818), (-4318,
    5375, 2674),
    (5950, 4270, 1025)), 2, 3, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0144 : BasePool := (.node gPool3p68_pool68_part_0142
    gPool3p68_pool68_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0145 : BasePool := (.leaf ⟨((5729, -3430, 3178), (4522,
    2785, -5146),
    (1190, 5930, 4255)), 2, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0146 : BasePool := (.leaf ⟨((-5455, 3590, -3470), (-2858,
    1969, 6530), (4094,
    6158, -65)), 2, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0147 : BasePool := (.node gPool3p68_pool68_part_0145
    gPool3p68_pool68_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0148 : BasePool := (.node gPool3p68_pool68_part_0144
    gPool3p68_pool68_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0149 : BasePool := (.leaf ⟨((2095, -2570, -6610), (-6970,
    527,
    -2414), (1310, 6914, -2273)), 2, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0150 : BasePool := (.leaf ⟨((1855, 2650, 6650), (5510,
    3857,
    -3074),
    (-4570, 5726, -1007)), 2, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0151 : BasePool := (.node gPool3p68_pool68_part_0149
    gPool3p68_pool68_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0152 : BasePool := (.leaf ⟨((-3103, 6670, -754), (-5570,
    -2095,
    4390), (3746, 2410, 5903)), 3, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0153 : BasePool := (.leaf ⟨((-3295, 370, -6610), (-6574,
    -1055, 3218),
    (-782, 7310, 799)), 3, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0154 : BasePool := (.node gPool3p68_pool68_part_0152
    gPool3p68_pool68_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0155 : BasePool := (.node gPool3p68_pool68_part_0151
    gPool3p68_pool68_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0156 : BasePool := (.node gPool3p68_pool68_part_0148
    gPool3p68_pool68_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0157 : BasePool := (.node gPool3p68_pool68_part_0141
    gPool3p68_pool68_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0158 : BasePool := (.leaf ⟨((5777, -530, 4586),
    (1090, 7295, -530), (-4486, 1090, 5777)), 3, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0159 : BasePool := (.leaf ⟨((-5713, -2030, -4234),
    (-2030, -4945, 5110), (-4234, 5110, 3263)), 3, 2, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0160 : BasePool := (.node gPool3p68_pool68_part_0158
    gPool3p68_pool68_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0161 : BasePool := (.leaf ⟨((383, -7250,
    1406), (-6910, 145, 2630), (-2606, -1450, -6767)), 3, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0162 : BasePool := (.leaf ⟨((-2273, 6914,
    -1310), (2414, -527, -6970), (-6610, -2570, -2095)), 3, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0163 : BasePool := (.node gPool3p68_pool68_part_0161
    gPool3p68_pool68_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0164 : BasePool := (.node gPool3p68_pool68_part_0160
    gPool3p68_pool68_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0165 : BasePool := (.leaf ⟨((1025, 7294, -658), (4270,
    -1135, -5930), (-5950, 442, -4369)), 3, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0166 : BasePool := (.leaf ⟨((-3745, -290, -6370), (3970,
    -5887, -2066), (-4990, -4466, 3137)), 3, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0167 : BasePool := (.node gPool3p68_pool68_part_0165
    gPool3p68_pool68_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0168 : BasePool := (.leaf ⟨((2255, 4990, 4970), (1870,
    4607,
    -5474), (-6790, 2926, 143)), 3, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0169 : BasePool := (.leaf ⟨((6655, 470, 3190), (-1430,
    -6127, 3886), (2890, -4114, -5423)), 3, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0170 : BasePool := (.node gPool3p68_pool68_part_0168
    gPool3p68_pool68_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0171 : BasePool := (.node gPool3p68_pool68_part_0167
    gPool3p68_pool68_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0172 : BasePool := (.node gPool3p68_pool68_part_0164
    gPool3p68_pool68_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0173 : BasePool := (.leaf ⟨((1937, -2834, -6550), (-1534,
    6463, -3250), (6970, 2210, 1105)), 3, 1,
    6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0174 : BasePool := (.leaf ⟨((5825, -554, -4522), (-230,
    7295, -1190), (4550, 1078, 5729)), 3, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0175 : BasePool := (.node gPool3p68_pool68_part_0173
    gPool3p68_pool68_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0176 : BasePool := (.leaf ⟨((-3505, -5510, 3470), (5930,
    -1073, 4286), (-2690, 4814, 4927)), 3, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0177 : BasePool := (.leaf ⟨((-6545, -3298, -986), (-1870,
    5185, -4930), (2890, -4114, -5423)), 3, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0178 : BasePool := (.node gPool3p68_pool68_part_0176
    gPool3p68_pool68_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0179 : BasePool := (.node gPool3p68_pool68_part_0175
    gPool3p68_pool68_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0180 : BasePool := (.leaf ⟨((-5345, -4886, -1498), (4970,
    -4465, -3170), (1190, -3298, 6511)), 2,
    5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0181 : BasePool := (.leaf ⟨((-4415, -3422, -4846), (5630,
    -4321, -2078), (-1870, -4930, 5185)), 2, 5,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0182 : BasePool := (.node gPool3p68_pool68_part_0180
    gPool3p68_pool68_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0183 : BasePool := (.leaf ⟨((2639, -5198, 4550), (6670,
    3185, -230), (-1798, 4186, 5825)), 3, 1,
    12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0184 : BasePool := (.leaf ⟨((895, -5110, -5270), (-3850,
    -4847, 4046), (-6250, 2254, -3247)), 3, 6, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0185 : BasePool := (.node gPool3p68_pool68_part_0183
    gPool3p68_pool68_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0186 : BasePool := (.node gPool3p68_pool68_part_0182
    gPool3p68_pool68_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0187 : BasePool := (.node gPool3p68_pool68_part_0179
    gPool3p68_pool68_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0188 : BasePool := (.node gPool3p68_pool68_part_0172
    gPool3p68_pool68_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0189 : BasePool := (.node gPool3p68_pool68_part_0157
    gPool3p68_pool68_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0190 : BasePool := (.leaf ⟨((-145, -3422, 6554), (-5510,
    -4321,
    -2378), (4930, -4930, -2465)), 3, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0191 : BasePool := (.leaf ⟨((929, -622, -7310), (4990,
    5455,
    170),
    (5378, -4954, 1105)), 2, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0192 : BasePool := (.node gPool3p68_pool68_part_0190
    gPool3p68_pool68_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0193 : BasePool := (.leaf ⟨((-5215, 3962, -3434), (-4570,
    -5809,
    238), (-2570, 2290, 6545)), 2, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0194 : BasePool := (.leaf ⟨((-6305, -134, -3862), (1430,
    6785, -2570),
    (3590, -2938, -5759)), 2, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0195 : BasePool := (.node gPool3p68_pool68_part_0193
    gPool3p68_pool68_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0196 : BasePool := (.node gPool3p68_pool68_part_0192
    gPool3p68_pool68_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0197 : BasePool := (.leaf ⟨((545, 5878, 4454), (2410,
    4079,
    -5678), (-6970, 1870, -1615)), 3, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0198 : BasePool := (.leaf ⟨((5185, 3026, 4318), (-670,
    6385,
    -3670),
    (-5230, 2182, 4751)), 3, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0199 : BasePool := (.node gPool3p68_pool68_part_0197
    gPool3p68_pool68_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0200 : BasePool := (.leaf ⟨((1105, -5950, -4250), (6370,
    -1327,
    3514), (-3590, -4186, 4927)), 3, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0201 : BasePool := (.leaf ⟨((895, 4922, 5446), (5110,
    3521,
    -4022),
    (-5270, 4250, -2975)), 3, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0202 : BasePool := (.node gPool3p68_pool68_part_0200
    gPool3p68_pool68_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0203 : BasePool := (.node gPool3p68_pool68_part_0199
    gPool3p68_pool68_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0204 : BasePool := (.node gPool3p68_pool68_part_0196
    gPool3p68_pool68_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0205 : BasePool := (.leaf ⟨((2095, -5626, 4318),
    (6970, 2465, -170), (-1310, 4118, 6001)), 3, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0206 : BasePool := (.leaf ⟨((4145, -2606, -5542), (-5630,
    -4255, -2210), (-2410, 5458, -4369)), 3, 6, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0207 : BasePool := (.node gPool3p68_pool68_part_0205
    gPool3p68_pool68_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0208 : BasePool := (.leaf ⟨((1855, 5510, 4570),
    (2650, 3857, -5726), (-6650, 3074, -1007)), 3, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0209 : BasePool := (.leaf ⟨((-4655, 1630, 5510), (1330,
    -6593, 3074), (5590, 2926, 3857)), 2, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0210 : BasePool := (.node gPool3p68_pool68_part_0208
    gPool3p68_pool68_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0211 : BasePool := (.node gPool3p68_pool68_part_0207
    gPool3p68_pool68_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0212 : BasePool := (.leaf ⟨((-4365, -5796, 1428),
    (-3780, 4053, 4896), (-4620, 2160, -5355)), 0, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0213 : BasePool := (.leaf ⟨((6545, -1670, -3010),
    (-986, -7105, 1798), (-3298, -1190, -6511)), 3, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0214 : BasePool := (.node gPool3p68_pool68_part_0212
    gPool3p68_pool68_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0215 : BasePool := (.leaf ⟨((671, -4690,
    -5678), (3122, 5345, -4046), (6670, -2030, 2465)), 2, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0216 : BasePool := (.leaf ⟨((1745, -4730,
    -5410), (2134, -4975, 5038), (-6862, -2750, 191)), 3, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0217 : BasePool := (.node gPool3p68_pool68_part_0215
    gPool3p68_pool68_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0218 : BasePool := (.node gPool3p68_pool68_part_0214
    gPool3p68_pool68_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0219 : BasePool := (.node gPool3p68_pool68_part_0211
    gPool3p68_pool68_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0220 : BasePool := (.node gPool3p68_pool68_part_0204
    gPool3p68_pool68_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0221 : BasePool := (.leaf ⟨((-1135, 4270, 5930), (-4730,
    4145, -3890), (-5570, -4390, 2095)), 3, 0, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0222 : BasePool := (.leaf ⟨((3425, 3746, -5378), (5230,
    2095, 4790), (3950, -6022, -1679)), 2, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0223 : BasePool := (.node gPool3p68_pool68_part_0221
    gPool3p68_pool68_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0224 : BasePool := (.leaf ⟨((-5249, 1682, -4930), (3190,
    -4495, -4930), (-4118, -5626, 2465)), 4, 4, 4,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0225 : BasePool := (.leaf ⟨((-3505, 2690, 5930), (6490,
    895,
    3430), (530, 6830, -2785)), 1, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0226 : BasePool := (.node gPool3p68_pool68_part_0224
    gPool3p68_pool68_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0227 : BasePool := (.node gPool3p68_pool68_part_0223
    gPool3p68_pool68_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0228 : BasePool := (.leaf ⟨((-2997, -3480, 5796), (4296,
    3915, 4572), (-5220, 5220, 435)), 0, 3,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0229 : BasePool := (.leaf ⟨((4495, -2330, -5390), (-4930,
    -5185, -1870), (-3190, 4730, -4705)), 1, 0, 5,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0230 : BasePool := (.node gPool3p68_pool68_part_0228
    gPool3p68_pool68_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0231 : BasePool := (.leaf ⟨((4415, -170, 5930), (1870,
    7055,
    -1190), (-5630, 2210, 4255)), 3, 0, 3,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0232 : BasePool := (.leaf ⟨((1827, -2136, -6840), (3480,
    6435, -1080), (6264, -2952, 2595)), 0, 4, 7,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0233 : BasePool := (.node gPool3p68_pool68_part_0231
    gPool3p68_pool68_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0234 : BasePool := (.node gPool3p68_pool68_part_0230
    gPool3p68_pool68_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0235 : BasePool := (.node gPool3p68_pool68_part_0227
    gPool3p68_pool68_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0236 : BasePool := (.leaf ⟨((145, 6910, 2630), (-5510,
    1855,
    -4570), (-4930, -1870,
    5185)), 2, 0, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0237 : BasePool := (.leaf ⟨((-5133, 4356, -3060), (5220,
    3285, -4080), (-1044, -4992,
    -5355)), 0, 1, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0238 : BasePool := (.node gPool3p68_pool68_part_0236
    gPool3p68_pool68_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0239 : BasePool := (.leaf ⟨((-405, 4620, -5760), (7212,
    1485, 684), (1584, -5580,
    -4587)), 0, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0240 : BasePool := (.leaf ⟨((-7125, 1188, -1584), (1980,
    4275, -5700), (0, -5916, -4437)),
    0, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0241 : BasePool := (.node gPool3p68_pool68_part_0239
    gPool3p68_pool68_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0242 : BasePool := (.node gPool3p68_pool68_part_0238
    gPool3p68_pool68_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0243 : BasePool := (.leaf ⟨((4591, 4438, 3730), (5110,
    -5345, 70), (2738, 2534,
    -6385)), 1, 1, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0244 : BasePool := (.leaf ⟨((1055, 7190, 1370), (4682,
    401,
    -5710), (-5626, 1682,
    -4495)), 1, 1, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0245 : BasePool := (.node gPool3p68_pool68_part_0243
    gPool3p68_pool68_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0246 : BasePool := (.leaf ⟨((5425, -3230, 3850), (5006,
    2975, -4558), (442, 5950,
    4369)), 1, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0247 : BasePool := (.leaf ⟨((3521, 2030, -6178), (5678,
    2465, 4046), (3170, -6670, -385)),
    1, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0248 : BasePool := (.node gPool3p68_pool68_part_0246
    gPool3p68_pool68_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0249 : BasePool := (.node gPool3p68_pool68_part_0245
    gPool3p68_pool68_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0250 : BasePool := (.node gPool3p68_pool68_part_0242
    gPool3p68_pool68_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0251 : BasePool := (.node gPool3p68_pool68_part_0235
    gPool3p68_pool68_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0252 : BasePool := (.node gPool3p68_pool68_part_0220
    gPool3p68_pool68_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0253 : BasePool := (.node gPool3p68_pool68_part_0189
    gPool3p68_pool68_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0254 : BasePool := (.node gPool3p68_pool68_part_0126
    gPool3p68_pool68_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0255 : BasePool := (.leaf ⟨((-2465, -170,
    6970), (5626, -4415, 1882), (4118, 5930, 1601)), 1, 3, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0256 : BasePool := (.leaf ⟨((-7199, -1610, -518),
    (518, -4255, 6026), (-1610, 5830, 4255)), 1, 3, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0257 : BasePool := (.node gPool3p68_pool68_part_0255
    gPool3p68_pool68_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0258 : BasePool := (.leaf ⟨((2975, -3730, -5650),
    (-1666, -6385, 3338), (-6562, -70, -3409)), 1, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0259 : BasePool := (.leaf ⟨((-4097, -4454, -4250),
    (2746, 3247, -6050), (5510, -4930, -145)), 1, 4, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0260 : BasePool := (.node gPool3p68_pool68_part_0258
    gPool3p68_pool68_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0261 : BasePool := (.node gPool3p68_pool68_part_0257
    gPool3p68_pool68_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0262 : BasePool := (.leaf ⟨((-2255,
    4990, -4970), (-7042, -1519, 1670), (106, 5242, 5215)), 1, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0263 : BasePool := (.leaf ⟨((719, 5258,
    5150), (170, -5185, 5270), (7358, -394, -625)), 1, 4, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0264 : BasePool := (.node gPool3p68_pool68_part_0262
    gPool3p68_pool68_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0265 : BasePool := (.leaf ⟨((-4031, -5642,
    -2570), (5510, -1855, -4570), (2842, -4406, 5215)), 1, 4, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0266 : BasePool := (.leaf ⟨((-1055, 4090,
    6070), (-698, -6161, 4030), (7286, 2, 1265)), 1, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0267 : BasePool := (.node gPool3p68_pool68_part_0265
    gPool3p68_pool68_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0268 : BasePool := (.node gPool3p68_pool68_part_0264
    gPool3p68_pool68_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0269 : BasePool := (.node gPool3p68_pool68_part_0261
    gPool3p68_pool68_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0270 : BasePool := (.leaf ⟨((2975, 4250, 5270), (4102,
    -5711, 2290), (5386, 2002, -4655)), 1, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0271 : BasePool := (.leaf ⟨((2465, -6070, -3430), (-6902,
    -2639, -290), (-986, 3298, -6545)), 1, 4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0272 : BasePool := (.node gPool3p68_pool68_part_0270
    gPool3p68_pool68_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0273 : BasePool := (.leaf ⟨((7105, -986, 1798), (-1670,
    -6545, 3010), (1190, -3298, -6511)), 1, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0274 : BasePool := (.leaf ⟨((-4255, -3178, -5146),
    (-1190,
    -5729, 4522), (-5930, 3430, 2785)), 1, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0275 : BasePool := (.node gPool3p68_pool68_part_0273
    gPool3p68_pool68_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0276 : BasePool := (.node gPool3p68_pool68_part_0272
    gPool3p68_pool68_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0277 : BasePool := (.leaf ⟨((-6545, 238, -3434), (2290,
    5809, -3962), (2570, -4570, -5215)), 1, 6, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0278 : BasePool := (.leaf ⟨((-2639, -290, 6902), (3298,
    -6545, 986), (6070, 3430, 2465)), 2, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0279 : BasePool := (.node gPool3p68_pool68_part_0277
    gPool3p68_pool68_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0280 : BasePool := (.leaf ⟨((-2639, -290, 6902), (-5902,
    -3745, -2414), (3590, -6370, 1105)), 2, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0281 : BasePool := (.leaf ⟨((-961, 5270, 5098), (6602,
    -1615, 2914), (3190, 4930, -4495)), 2, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0282 : BasePool := (.node gPool3p68_pool68_part_0280
    gPool3p68_pool68_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0283 : BasePool := (.node gPool3p68_pool68_part_0279
    gPool3p68_pool68_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0284 : BasePool := (.node gPool3p68_pool68_part_0276
    gPool3p68_pool68_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0285 : BasePool := (.node gPool3p68_pool68_part_0269
    gPool3p68_pool68_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0286 : BasePool := (.leaf ⟨((-385, -6670, -3170), (-4046,
    -2465, 5678), (-6178, 2030,
    -3521)), 2, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0287 : BasePool := (.leaf ⟨((5423, 4250, 2686), (1450,
    -5105, 5150), (4814, -3250,
    -4577)), 2, 3, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0288 : BasePool := (.node gPool3p68_pool68_part_0286
    gPool3p68_pool68_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0289 : BasePool := (.leaf ⟨((2465, -4930, 4930), (3106,
    -3905, -5458), (6242,
    3890, 769)), 2, 3, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0290 : BasePool := (.leaf ⟨((527, -5410, 5014), (7310,
    1055,
    370), (-986, 4930,
    5423)), 2, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0291 : BasePool := (.node gPool3p68_pool68_part_0289
    gPool3p68_pool68_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0292 : BasePool := (.node gPool3p68_pool68_part_0288
    gPool3p68_pool68_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0293 : BasePool := (.leaf ⟨((4097, -1930, -5846), (170,
    7055, -2210),
    (6154, 1090, 3953)), 2, 3, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0294 : BasePool := (.leaf ⟨((-1615, 2330, -6830), (-4454,
    5185, 2822), (5678,
    4730, 271)), 2, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0295 : BasePool := (.node gPool3p68_pool68_part_0293
    gPool3p68_pool68_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0296 : BasePool := (.leaf ⟨((2975, -3730, 5650), (6766,
    1855, -2338), (-238,
    6110, 4159)), 2, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0297 : BasePool := (.leaf ⟨((-4079, -5678, -2410), (1870,
    1615, -6970), (5878,
    -4454, 545)), 2, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0298 : BasePool := (.node gPool3p68_pool68_part_0296
    gPool3p68_pool68_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0299 : BasePool := (.node gPool3p68_pool68_part_0295
    gPool3p68_pool68_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0300 : BasePool := (.node gPool3p68_pool68_part_0292
    gPool3p68_pool68_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0301 : BasePool := (.leaf ⟨((769, 7258, 1190), (6650,
    -175,
    -3230), (-3142, 1406, -6545)), 2, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0302 : BasePool := (.leaf ⟨((2801, -1618, -6650), (5950,
    -2975,
    3230), (-3382, -6574, 175)), 2, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0303 : BasePool := (.node gPool3p68_pool68_part_0301
    gPool3p68_pool68_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0304 : BasePool := (.leaf ⟨((5665, 4066, 2462), (1870,
    1615,
    -6970), (-4370, 5962, 209)), 2, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0305 : BasePool := (.leaf ⟨((6545, 2570, 2290), (1190,
    2927,
    -6686),
    (-3230, 6286, 2177)), 2, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0306 : BasePool := (.node gPool3p68_pool68_part_0304
    gPool3p68_pool68_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0307 : BasePool := (.node gPool3p68_pool68_part_0303
    gPool3p68_pool68_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0308 : BasePool := (.leaf ⟨((2975, 5950, 3230), (5858,
    -4031, 2030), (3394, 1742, -6335)), 3, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0309 : BasePool := (.leaf ⟨((2465, -2030, -6670), (-4318,
    -5999, 230), (-5474, 3818, -3185)), 3, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0310 : BasePool := (.node gPool3p68_pool68_part_0308
    gPool3p68_pool68_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0311 : BasePool := (.leaf ⟨((3505, -3130, 5710),
    (-2326, 5455, 4418), (-6082, -3890, 1601)), 3, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0312 : BasePool := (.leaf ⟨((-545, 2630, -6890), (-7366,
    145, 638), (362, 6910, 2609)), 3, 3, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0313 : BasePool := (.node gPool3p68_pool68_part_0311
    gPool3p68_pool68_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0314 : BasePool := (.node gPool3p68_pool68_part_0310
    gPool3p68_pool68_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0315 : BasePool := (.node gPool3p68_pool68_part_0307
    gPool3p68_pool68_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0316 : BasePool := (.node gPool3p68_pool68_part_0300
    gPool3p68_pool68_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0317 : BasePool := (.node gPool3p68_pool68_part_0285
    gPool3p68_pool68_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0318 : BasePool := (.leaf ⟨((-5825, 230, -4550), (-4186,
    -3185, 5198), (-1798, 6670, 2639)), 3, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0319 : BasePool := (.leaf ⟨((209,
    -4370, -5962), (-2462, -5665, 4066), (-6970, 1870, -1615)), 3, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0320 : BasePool := (.node gPool3p68_pool68_part_0318
    gPool3p68_pool68_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0321 : BasePool := (.leaf ⟨((3569, 670, -6442), (-2942,
    -6385, -2294), (-5770, 3670, -2815)), 3, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0322 : BasePool := (.leaf ⟨((3311, 370, 6602), (4798,
    -5215,
    -2114), (4550, 5230, -2575)), 3, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0323 : BasePool := (.node gPool3p68_pool68_part_0321
    gPool3p68_pool68_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0324 : BasePool := (.node gPool3p68_pool68_part_0320
    gPool3p68_pool68_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0325 : BasePool := (.leaf ⟨((-6785, 1430, -2570), (-134,
    6305, 3862), (2938, 3590, -5759)), 3, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0326 : BasePool := (.leaf ⟨((-625, -4730, -5650), (7306,
    -1135, 142), (-958, -5570, 4769)), 3, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0327 : BasePool := (.node gPool3p68_pool68_part_0325
    gPool3p68_pool68_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0328 : BasePool := (.leaf ⟨((5249, -1682, -4930), (5150,
    625, 5270), (-782, -7174, 1615)), 3, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0329 : BasePool := (.leaf ⟨((-1153, 4654, 5630), (-5746,
    -4097, 2210), (4510, -4030, 4255)), 3, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0330 : BasePool := (.node gPool3p68_pool68_part_0328
    gPool3p68_pool68_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0331 : BasePool := (.node gPool3p68_pool68_part_0327
    gPool3p68_pool68_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0332 : BasePool := (.node gPool3p68_pool68_part_0324
    gPool3p68_pool68_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0333 : BasePool := (.leaf ⟨((-5345, 1190, -4970), (5110,
    1343, -5174), (70, -7174, -1793)),
    3, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0334 : BasePool := (.leaf ⟨((3425, -1814, -6298), (-230,
    -7135, 1930), (-6550, -698, -3361)), 3, 6,
    16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0335 : BasePool := (.node gPool3p68_pool68_part_0333
    gPool3p68_pool68_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0336 : BasePool := (.leaf ⟨((1153, -5746, -4510), (-4654,
    -4097, 4030), (-5630, 2210, -4255)), 4,
    1, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0337 : BasePool := (.leaf ⟨((3521, -4922, -4250), (-5110,
    895, -5270), (4022, 5446, -2975)), 4, 1, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0338 : BasePool := (.node gPool3p68_pool68_part_0336
    gPool3p68_pool68_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0339 : BasePool := (.node gPool3p68_pool68_part_0335
    gPool3p68_pool68_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0340 : BasePool := (.leaf ⟨((2609, 1870, -6662), (6862,
    -1615, 2234), (-890, -6970, -2305)),
    4, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0341 : BasePool := (.leaf ⟨((1025, 4270, 5950), (-7294,
    1135, 442), (-658, -5930, 4369)), 4, 3, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0342 : BasePool := (.node gPool3p68_pool68_part_0340
    gPool3p68_pool68_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0343 : BasePool := (.leaf ⟨((-2575, -2270, 6550), (-1454,
    -6655, -2878), (6778, -2290, 1871)), 4, 3,
    13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0344 : BasePool := (.leaf ⟨((-143, 5474, 4970), (-2926,
    -4607, 4990), (6790, -1870, 2255)), 4, 4, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0345 : BasePool := (.node gPool3p68_pool68_part_0343
    gPool3p68_pool68_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0346 : BasePool := (.node gPool3p68_pool68_part_0342
    gPool3p68_pool68_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0347 : BasePool := (.node gPool3p68_pool68_part_0339
    gPool3p68_pool68_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0348 : BasePool := (.node gPool3p68_pool68_part_0332
    gPool3p68_pool68_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0349 : BasePool := (.leaf ⟨((7055, -2210, 170), (2158,
    6719,
    -2210), (506,
    2158, 7055)), 3, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0350 : BasePool := (.leaf ⟨((4255, 5930, 1190), (5630,
    -4415, 1870), (2210, -170,
    -7055)), 4, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0351 : BasePool := (.node gPool3p68_pool68_part_0349
    gPool3p68_pool68_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0352 : BasePool := (.leaf ⟨((2095, 2410, 6670), (4118,
    5249,
    -3190), (-5774, 4618,
    145)), 1, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0353 : BasePool := (.leaf ⟨((5729, -3178, -3430), (1190,
    -4255, 5930), (-4522, -5146,
    -2785)), 1, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0354 : BasePool := (.node gPool3p68_pool68_part_0352
    gPool3p68_pool68_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0355 : BasePool := (.node gPool3p68_pool68_part_0351
    gPool3p68_pool68_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0356 : BasePool := (.leaf ⟨((-3905, 1610, 6070), (6202,
    2111, 3430),
    (-986, 6902, -2465)), 3, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0357 : BasePool := (.leaf ⟨((5455, 170, 4990), (-790,
    7327,
    614), (-4930,
    -986, 5423)), 3, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0358 : BasePool := (.node gPool3p68_pool68_part_0356
    gPool3p68_pool68_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0359 : BasePool := (.leaf ⟨((1055, -7310, -370), (5410,
    527,
    5014), (-4930,
    -986, 5423)), 3, 6, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0360 : BasePool := (.leaf ⟨((143, 2926, 6790), (5474,
    -4607,
    1870), (4970, 4990,
    -2255)), 4, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0361 : BasePool := (.node gPool3p68_pool68_part_0359
    gPool3p68_pool68_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0362 : BasePool := (.node gPool3p68_pool68_part_0358
    gPool3p68_pool68_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0363 : BasePool := (.node gPool3p68_pool68_part_0355
    gPool3p68_pool68_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0364 : BasePool := (.leaf ⟨((2849, -2890, -6182), (-682,
    6545,
    -3374), (6790, 1870, 2255)), 2, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0365 : BasePool := (.leaf ⟨((-5777, -3890, 2486), (4510,
    -3905, 4370),
    (-986, 4930, 5423)), 2, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0366 : BasePool := (.node gPool3p68_pool68_part_0364
    gPool3p68_pool68_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0367 : BasePool := (.leaf ⟨((-6545, 3230, -1190), (-2290,
    -2177,
    6686), (2570, 6286, 2927)), 3, 6, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0368 : BasePool := (.leaf ⟨((-6049, -2282, 3590), (4250,
    -2975, 5270),
    (-182, 6374, 3745)), 3, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0369 : BasePool := (.node gPool3p68_pool68_part_0367
    gPool3p68_pool68_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0370 : BasePool := (.node gPool3p68_pool68_part_0366
    gPool3p68_pool68_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0371 : BasePool := (.leaf ⟨((-3841, -2438, -5830), (5830,
    1265,
    -4370), (2438, -6866, 1265)), 3, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0372 : BasePool := (.leaf ⟨((4465, 5570, 1930), (5518,
    -4801, 1090),
    (2074, 782, -7055)), 3, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0373 : BasePool := (.node gPool3p68_pool68_part_0371
    gPool3p68_pool68_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0374 : BasePool := (.leaf ⟨((5105, 5350, 50), (-5150,
    4895,
    2050),
    (1450, -1450, 7105)), 3, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0375 : BasePool := (.leaf ⟨((-3295, -1090, -6530), (5510,
    -4495, -2030),
    (-3670, -5770, 2815)), 2, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0376 : BasePool := (.node gPool3p68_pool68_part_0374
    gPool3p68_pool68_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0377 : BasePool := (.node gPool3p68_pool68_part_0373
    gPool3p68_pool68_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0378 : BasePool := (.node gPool3p68_pool68_part_0370
    gPool3p68_pool68_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0379 : BasePool := (.node gPool3p68_pool68_part_0363
    gPool3p68_pool68_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0380 : BasePool := (.node gPool3p68_pool68_part_0348
    gPool3p68_pool68_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0381 : BasePool := (.node gPool3p68_pool68_part_0317
    gPool3p68_pool68_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0382 : BasePool := (.leaf ⟨((-7245, 1428, -396), (780,
    5355,
    5040), (1260, 4896, -5397)), 0, 5, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0383 : BasePool := (.leaf ⟨((-3695,
    -4090, -4930), (-5410, -1055, 4930), (-3430, 6070, -2465)), 4, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0384 : BasePool := (.node gPool3p68_pool68_part_0382
    gPool3p68_pool68_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0385 : BasePool := (.leaf ⟨((5835, -3780, 2520), (-4284,
    -3213, 5100), (-1512, -5484, -4725)), 0, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0386 : BasePool := (.leaf ⟨((-2353, -6970, -754), (-950,
    1105, -7250), (6946, -2210, -1247)), 1, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0387 : BasePool := (.node gPool3p68_pool68_part_0385
    gPool3p68_pool68_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0388 : BasePool := (.node gPool3p68_pool68_part_0384
    gPool3p68_pool68_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0389 : BasePool := (.leaf ⟨((-7201, -1630, -418), (-782,
    1615, 7174), (-1490, 7030, -1745)), 1, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0390 : BasePool := (.leaf ⟨((6671, -2650, 1778), (-2822,
    -2975, 6154), (-1490, -6230, -3695)), 1, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0391 : BasePool := (.node gPool3p68_pool68_part_0389
    gPool3p68_pool68_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0392 : BasePool := (.leaf ⟨((-5423, -2270, 4486), (4930,
    -3695, 4090), (986, 5990, 4223)), 1, 2, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0393 : BasePool := (.leaf ⟨((-65, -3470, -6530), (-4094,
    5455, -2858), (6158, 3590, -1969)), 1, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0394 : BasePool := (.node gPool3p68_pool68_part_0392
    gPool3p68_pool68_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0395 : BasePool := (.node gPool3p68_pool68_part_0391
    gPool3p68_pool68_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0396 : BasePool := (.node gPool3p68_pool68_part_0388
    gPool3p68_pool68_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0397 : BasePool := (.leaf ⟨((6511, -3470, 502), (-3502,
    -6385, 1286), (-170, -1370, -7265)),
    1, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0398 : BasePool := (.leaf ⟨((-2543, -4226, -5510), (3026,
    4607, -4930), (6250, -3950, 145)), 1, 4,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0399 : BasePool := (.node gPool3p68_pool68_part_0397
    gPool3p68_pool68_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0400 : BasePool := (.leaf ⟨((4255, 4510, 4030), (-3698,
    5839, -2630), (-4786, -502, 5615)), 1, 4,
    12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0401 : BasePool := (.leaf ⟨((6385, 670, 3670), (2942,
    3569,
    -5770), (-2294, 6442, 2815)), 1, 4, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0402 : BasePool := (.node gPool3p68_pool68_part_0400
    gPool3p68_pool68_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0403 : BasePool := (.node gPool3p68_pool68_part_0399
    gPool3p68_pool68_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0404 : BasePool := (.leaf ⟨((7055, 2210, 170), (-782,
    1951,
    7090), (2074, -6782, 2095)), 1,
    4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0405 : BasePool := (.leaf ⟨((4369, 4558, 3850), (-5950,
    2975, 3230), (442, -5006, 5425)), 1, 4, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0406 : BasePool := (.node gPool3p68_pool68_part_0404
    gPool3p68_pool68_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0407 : BasePool := (.leaf ⟨((-145, 2042, 7106), (5510,
    4769,
    -1258), (-4930, 5270, -1615)), 1, 5, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0408 : BasePool := (.leaf ⟨((-1297, -5146, -5150),
    (-6554,
    3103, -1450), (3170, 4310, -5105)), 2, 1, 13,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0409 : BasePool := (.node gPool3p68_pool68_part_0407
    gPool3p68_pool68_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0410 : BasePool := (.node gPool3p68_pool68_part_0406
    gPool3p68_pool68_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0411 : BasePool := (.node gPool3p68_pool68_part_0403
    gPool3p68_pool68_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0412 : BasePool := (.node gPool3p68_pool68_part_0396
    gPool3p68_pool68_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0413 : BasePool := (.leaf ⟨((6127, -470, -4114), (-1430,
    6655, -2890),
    (3886, 3190, 5423)), 2, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0414 : BasePool := (.leaf ⟨((-3953, 1090, -6154), (2210,
    7055, -170), (5846,
    -1930, -4097)), 2, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0415 : BasePool := (.node gPool3p68_pool68_part_0413
    gPool3p68_pool68_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0416 : BasePool := (.leaf ⟨((-7391, -50, -238), (238,
    -2975,
    -6766), (-50,
    -6770, 2975)), 2, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0417 : BasePool := (.leaf ⟨((6415, 1330, -3430), (-994,
    7265, 958), (3542, -370,
    6481)), 2, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0418 : BasePool := (.node gPool3p68_pool68_part_0416
    gPool3p68_pool68_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0419 : BasePool := (.node gPool3p68_pool68_part_0415
    gPool3p68_pool68_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0420 : BasePool := (.leaf ⟨((3281, -1870, 6358), (-1342,
    -7135, -1406),
    (6490, -530, -3505)), 2, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0421 : BasePool := (.leaf ⟨((-5185, -5230, 670), (4114,
    -3425, 5102), (-3298,
    3950, 5311)), 2, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0422 : BasePool := (.node gPool3p68_pool68_part_0420
    gPool3p68_pool68_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0423 : BasePool := (.leaf ⟨((2975, 6230, 2650), (-986,
    -2465, 6902), (6698,
    -3130, -161)), 2, 2, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0424 : BasePool := (.leaf ⟨((-7057, -2050, 826), (2030,
    -7105, -290), (874, -50,
    7343)), 2, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0425 : BasePool := (.node gPool3p68_pool68_part_0423
    gPool3p68_pool68_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0426 : BasePool := (.node gPool3p68_pool68_part_0422
    gPool3p68_pool68_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0427 : BasePool := (.node gPool3p68_pool68_part_0419
    gPool3p68_pool68_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0428 : BasePool := (.leaf ⟨((-5263, 3470, -3866), (1150,
    6145,
    3950), (5066, 2210, -4913)), 2, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0429 : BasePool := (.leaf ⟨((-145, -7366, -638), (2630,
    545,
    -6890),
    (6910, -362, 2609)), 2, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0430 : BasePool := (.node gPool3p68_pool68_part_0428
    gPool3p68_pool68_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0431 : BasePool := (.leaf ⟨((-7105, 290, -2030), (-2050,
    -1183, 7006),
    (-50, 7294, 1217)), 2, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0432 : BasePool := (.leaf ⟨((-4495, -2914, 5098), (4930,
    1615, 5270), (-3190,
    6602, 961)), 2, 5, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0433 : BasePool := (.node gPool3p68_pool68_part_0431
    gPool3p68_pool68_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0434 : BasePool := (.node gPool3p68_pool68_part_0430
    gPool3p68_pool68_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0435 : BasePool := (.leaf ⟨((-4975, -2134, 5038), (4730,
    1745, 5410),
    (-2750, 6862, 191)), 2, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0436 : BasePool := (.leaf ⟨((-5665, -4618, 1126), (470,
    1199, 7282), (-4730,
    5650, -625)), 2, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0437 : BasePool := (.node gPool3p68_pool68_part_0435
    gPool3p68_pool68_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0438 : BasePool := (.leaf ⟨((5089, -1198, 5230), (-1330,
    -7265, -370),
    (5198, -686, -5215)), 3, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0439 : BasePool := (.leaf ⟨((3103, 6554, 1450), (-4054,
    3103, -5350),
    (-5350, 1450, 4895)), 3, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0440 : BasePool := (.node gPool3p68_pool68_part_0438
    gPool3p68_pool68_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0441 : BasePool := (.node gPool3p68_pool68_part_0437
    gPool3p68_pool68_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0442 : BasePool := (.node gPool3p68_pool68_part_0434
    gPool3p68_pool68_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0443 : BasePool := (.node gPool3p68_pool68_part_0427
    gPool3p68_pool68_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0444 : BasePool := (.node gPool3p68_pool68_part_0412
    gPool3p68_pool68_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0445 : BasePool := (.leaf ⟨((-1825,
    -6770, -2350), (2066, 1825, -6862), (6862, -2350, 1441)), 3, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0446 : BasePool := (.leaf ⟨((3745, -3970,
    4990), (6034, 335, -4262), (2062, 6230, 3409)), 3, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0447 : BasePool := (.node gPool3p68_pool68_part_0445
    gPool3p68_pool68_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0448 : BasePool := (.leaf ⟨((-6305, -3730,
    -1010), (1234, -3775, 6238), (-3662, 5150, 3841)), 3, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0449 : BasePool := (.leaf ⟨((383, 6910, 2606),
    (7250, 145, -1450), (-1406, 2630, -6767)), 3, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0450 : BasePool := (.node gPool3p68_pool68_part_0448
    gPool3p68_pool68_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0451 : BasePool := (.node gPool3p68_pool68_part_0447
    gPool3p68_pool68_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0452 : BasePool := (.leaf ⟨((4207,
    5774, -1910), (5474, -4607, -1870), (-2650, -350, -6895)), 3, 4, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0453 : BasePool := (.leaf ⟨((6271, -478,
    -3890), (-3470, 2735, -5930), (1822, 6854, 2095)), 3, 4, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0454 : BasePool := (.node gPool3p68_pool68_part_0452
    gPool3p68_pool68_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0455 : BasePool := (.leaf ⟨((5825,
    -2546, -3778), (-2270, 3695, -5990), (3950, 5878, 2129)), 3, 5, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0456 : BasePool := (.leaf ⟨((2735, 478,
    6854), (3470, 6271, -1822), (-5930, 3890, 2095)), 3, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0457 : BasePool := (.node gPool3p68_pool68_part_0455
    gPool3p68_pool68_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0458 : BasePool := (.node gPool3p68_pool68_part_0454
    gPool3p68_pool68_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0459 : BasePool := (.node gPool3p68_pool68_part_0451
    gPool3p68_pool68_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0460 : BasePool := (.leaf ⟨((-7055, -1090, 1930), (-2210,
    3953, -5846), (-170, -6154, -4097)), 3, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0461 : BasePool := (.leaf ⟨((-5809, -3962, 2290), (4570,
    -5215, 2570), (238, 3434, 6545)), 4, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0462 : BasePool := (.node gPool3p68_pool68_part_0460
    gPool3p68_pool68_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0463 : BasePool := (.leaf ⟨((3103, 6554, -1450), (5146,
    -1297, 5150), (4310, -3170, -5105)), 4, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0464 : BasePool := (.leaf ⟨((2623, 6914, 50), (4786,
    -1777,
    -5350), (-4990, 1930, -5105)), 4, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0465 : BasePool := (.node gPool3p68_pool68_part_0463
    gPool3p68_pool68_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0466 : BasePool := (.node gPool3p68_pool68_part_0462
    gPool3p68_pool68_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0467 : BasePool := (.leaf ⟨((2737, 6866, 230), (6766,
    -2737,
    1190), (1190, -230, -7295)), 4, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0468 : BasePool := (.leaf ⟨((1343, 6970, 2074), (-6890,
    545,
    2630), (2326, -2410, 6593)), 4, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0469 : BasePool := (.node gPool3p68_pool68_part_0467
    gPool3p68_pool68_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0470 : BasePool := (.leaf ⟨((-5567, 2270, -4306), (3170,
    6655, -590), (3694, -2290, -5983)), 4, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0471 : BasePool := (.leaf ⟨((-4577, -5410, 2114), (1490,
    -3695, -6230), (5614, -3430, 3377)), 4, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0472 : BasePool := (.node gPool3p68_pool68_part_0470
    gPool3p68_pool68_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0473 : BasePool := (.node gPool3p68_pool68_part_0469
    gPool3p68_pool68_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0474 : BasePool := (.node gPool3p68_pool68_part_0466
    gPool3p68_pool68_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0475 : BasePool := (.node gPool3p68_pool68_part_0459
    gPool3p68_pool68_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0476 : BasePool := (.leaf ⟨((1199, 5650, 4618), (-7282,
    625,
    1126), (470, -4730, 5665)), 4,
    3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0477 : BasePool := (.leaf ⟨((3857, 2650, -5726), (5510,
    1855, 4570), (3074, -6650, -1007)), 4, 3, 12,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0478 : BasePool := (.node gPool3p68_pool68_part_0476
    gPool3p68_pool68_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0479 : BasePool := (.leaf ⟨((-6833, -2806, 350), (2506,
    -6433, -2650), (1310, -2330, 6895)), 4, 4,
    13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0480 : BasePool := (.leaf ⟨((-2465, -3430, -6070),
    (-6902,
    2111, 1610), (986, 6202, -3905)), 4, 4, 18,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0481 : BasePool := (.node gPool3p68_pool68_part_0479
    gPool3p68_pool68_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0482 : BasePool := (.node gPool3p68_pool68_part_0478
    gPool3p68_pool68_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0483 : BasePool := (.leaf ⟨((7295, -230, -1190), (1190,
    2737, 6766), (230, -6866, 2737)), 4,
    5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0484 : BasePool := (.leaf ⟨((5615, -1646, 4522), (-4130,
    -5215, 3230), (2470, -4978, -4879)), 4, 5, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0485 : BasePool := (.node gPool3p68_pool68_part_0483
    gPool3p68_pool68_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0486 : BasePool := (.leaf ⟨((-145, -2042, -7106), (-5510,
    4769, -1258), (4930, 5270, -1615)), 4, 5,
    4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0487 : BasePool := (.leaf ⟨((-2975, 2822, -6154), (-6650,
    -2479, 2078), (-1270, 6370, 3535)), 4, 5, 13,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0488 : BasePool := (.node gPool3p68_pool68_part_0486
    gPool3p68_pool68_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0489 : BasePool := (.node gPool3p68_pool68_part_0485
    gPool3p68_pool68_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0490 : BasePool := (.node gPool3p68_pool68_part_0482
    gPool3p68_pool68_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0491 : BasePool := (.leaf ⟨((7265, -1094, -842), (170,
    5185,
    -5270), (1370, 5158,
    5119)), 4, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0492 : BasePool := (.leaf ⟨((7295, 898, 814), (1090,
    -2689,
    -6802), (-530, 6830, -2785)),
    4, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0493 : BasePool := (.node gPool3p68_pool68_part_0491
    gPool3p68_pool68_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0494 : BasePool := (.leaf ⟨((-2465, 4930, -4930), (5678,
    -1615, -4454), (-4046, -5270,
    -3247)), 2, 3, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0495 : BasePool := (.leaf ⟨((1297, -6554, -3170), (-5146,
    -3103, 4310), (-5150, 1450,
    -5105)), 1, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0496 : BasePool := (.node gPool3p68_pool68_part_0494
    gPool3p68_pool68_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0497 : BasePool := (.node gPool3p68_pool68_part_0493
    gPool3p68_pool68_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0498 : BasePool := (.leaf ⟨((4769, -958, 5570), (-5650,
    -625, 4730), (-142,
    -7306, -1135)), 1, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0499 : BasePool := (.leaf ⟨((175, -3230, -6650), (-6574,
    2975, -1618), (3382, 5950,
    -2801)), 1, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0500 : BasePool := (.node gPool3p68_pool68_part_0498
    gPool3p68_pool68_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0501 : BasePool := (.leaf ⟨((1073, 7250, 986), (-7310,
    1105,
    -170), (-314, -950,
    7327)), 1, 3, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0502 : BasePool := (.leaf ⟨((7055, 2210, 170), (-2158,
    6719,
    2210), (506, -2158, 7055)), 1,
    4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0503 : BasePool := (.node gPool3p68_pool68_part_0501
    gPool3p68_pool68_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0504 : BasePool := (.node gPool3p68_pool68_part_0500
    gPool3p68_pool68_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0505 : BasePool := (.node gPool3p68_pool68_part_0497
    gPool3p68_pool68_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0506 : BasePool := (.node gPool3p68_pool68_part_0490
    gPool3p68_pool68_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0507 : BasePool := (.node gPool3p68_pool68_part_0475
    gPool3p68_pool68_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0508 : BasePool := (.node gPool3p68_pool68_part_0444
    gPool3p68_pool68_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0509 : BasePool := (.node gPool3p68_pool68_part_0381
    gPool3p68_pool68_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p68_pool68_part_0510 : BasePool := (.node gPool3p68_pool68_part_0254
    gPool3p68_pool68_part_0509)

/-- Generated certificate root. -/
noncomputable def pool68 : BasePool := gPool3p68_pool68_part_0510

theorem pool68_ok : poolValid 17 29 dirs17 dirs29 pool68 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
