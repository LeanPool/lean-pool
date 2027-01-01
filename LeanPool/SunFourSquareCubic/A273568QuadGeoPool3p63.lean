/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p63 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool63` for the quad geo pool3p63 case. -/
noncomputable abbrev gPool3p63_pool63_part_0000 : BasePool := (.leaf ⟨((2129, 5990, 3778), (-5878,
    3695, -2546), (-3950, -2270, 5825)), 2, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0001 : BasePool := (.leaf ⟨((-673, 5510, -4886), (-2330,
    4495,
    5390), (6986, 2030, 1327)), 2, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0002 : BasePool := (.node gPool3p63_pool63_part_0000
    gPool3p63_pool63_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0003 : BasePool := (.leaf ⟨((1615, 6970, -1870), (-4454,
    -545,
    -5878), (-5678, 2410, 4079)), 2, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0004 : BasePool := (.leaf ⟨((-271, 5678, -4730), (6830,
    -1615,
    -2330), (-2822, -4454, -5185)), 2, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0005 : BasePool := (.node gPool3p63_pool63_part_0003
    gPool3p63_pool63_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0006 : BasePool := (.node gPool3p63_pool63_part_0002
    gPool3p63_pool63_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0007 : BasePool := (.leaf ⟨((-1055, -7310, -370),
    (3218, -799, 6610), (-6574, 782, 3295)), 2, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0008 : BasePool := (.leaf ⟨((-2095, -4390, -5570),
    (-7078,
    929, 1930), (-446, 5878, -4465)), 2, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0009 : BasePool := (.node gPool3p63_pool63_part_0007
    gPool3p63_pool63_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0010 : BasePool := (.leaf ⟨((-4097, 2746, 5510), (-4454,
    3247, -4930), (-4250, -6050, -145)), 2, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0011 : BasePool := (.leaf ⟨((-2975, -6650, -1270),
    (-6698,
    2689, 1610), (-986, 1798, -7105)), 2, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0012 : BasePool := (.node gPool3p63_pool63_part_0010
    gPool3p63_pool63_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0013 : BasePool := (.node gPool3p63_pool63_part_0009
    gPool3p63_pool63_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0014 : BasePool := (.node gPool3p63_pool63_part_0006
    gPool3p63_pool63_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0015 : BasePool := (.leaf ⟨((2465,
    -6070, 3430), (-6902, -2639, 290), (986, -3298, -6545)), 2, 4, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0016 : BasePool := (.leaf ⟨((-7105, 1670,
    -1190), (-1450, -1057, 7174), (1450, 7126, 1343)), 2, 5, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0017 : BasePool := (.node gPool3p63_pool63_part_0015
    gPool3p63_pool63_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0018 : BasePool := (.leaf ⟨((-3745,
    -4054, -4922), (6170, -3745, -1610), (-1610, -4922, 5279)), 2, 5, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0019 : BasePool := (.leaf ⟨((4895,
    5150, 2050), (4370, -1903, -5654), (-3410, 4954, -4303)), 2, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0020 : BasePool := (.node gPool3p63_pool63_part_0018
    gPool3p63_pool63_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0021 : BasePool := (.node gPool3p63_pool63_part_0017
    gPool3p63_pool63_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0022 : BasePool := (.leaf ⟨((2639, 6070, -3298), (-6902,
    2465, -986), (290, 3430, 6545)), 3, 2, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0023 : BasePool := (.leaf ⟨((4321, -2350, -5522), (-3422,
    4625, -4646), (4930, 5270, 1615)), 3, 2, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0024 : BasePool := (.node gPool3p63_pool63_part_0022
    gPool3p63_pool63_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0025 : BasePool := (.leaf ⟨((-1903, -5150, -4954), (4370,
    -4895, 3410), (-5654, -2050, 4303)), 3, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0026 : BasePool := (.leaf ⟨((1679, 6490, 3122), (7078,
    -895,
    -1946), (-1330, 3430, -6415)), 3, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0027 : BasePool := (.node gPool3p63_pool63_part_0025
    gPool3p63_pool63_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0028 : BasePool := (.node gPool3p63_pool63_part_0024
    gPool3p63_pool63_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0029 : BasePool := (.node gPool3p63_pool63_part_0021
    gPool3p63_pool63_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0030 : BasePool := (.node gPool3p63_pool63_part_0014
    gPool3p63_pool63_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0031 : BasePool := (.leaf ⟨((-2975, 6770, -50), (-6766,
    -2975, -238), (-238, -50,
    7391)), 3, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0032 : BasePool := (.leaf ⟨((3023, 5350, -4114), (-4730,
    4895, 2890), (4814, 1450, 5423)),
    3, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0033 : BasePool := (.node gPool3p63_pool63_part_0031
    gPool3p63_pool63_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0034 : BasePool := (.leaf ⟨((-463, -7190, -1666), (4250,
    1105, -5950), (6034, -1330,
    4063)), 3, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0035 : BasePool := (.leaf ⟨((833, 1870, 7106), (7150,
    -1855,
    -350), (1694, 6910, -2017)),
    3, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0036 : BasePool := (.node gPool3p63_pool63_part_0034
    gPool3p63_pool63_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0037 : BasePool := (.node gPool3p63_pool63_part_0033
    gPool3p63_pool63_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0038 : BasePool := (.leaf ⟨((2689, 6650, 1798), (-6698,
    2975, -986), (-1610,
    -1270, 7105)), 3, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0039 : BasePool := (.leaf ⟨((4079, 5878, -1870), (-2410,
    -545, -6970), (-5678, 4454,
    1615)), 3, 4, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0040 : BasePool := (.node gPool3p63_pool63_part_0038
    gPool3p63_pool63_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0041 : BasePool := (.leaf ⟨((-7055, 1190, 1870), (2198,
    4561, 5390), (-286, 5698,
    -4705)), 3, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0042 : BasePool := (.leaf ⟨((929, 7078, -1930), (4390,
    -2095, -5570), (-5878, -446,
    -4465)), 3, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0043 : BasePool := (.node gPool3p63_pool63_part_0041
    gPool3p63_pool63_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0044 : BasePool := (.node gPool3p63_pool63_part_0040
    gPool3p63_pool63_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0045 : BasePool := (.node gPool3p63_pool63_part_0037
    gPool3p63_pool63_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0046 : BasePool := (.leaf ⟨((-2465, 5678, -4046), (2030,
    -3521,
    -6178), (-6670, -3170, -385)), 3, 5, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0047 : BasePool := (.leaf ⟨((-7055, 2210, -170), (-2210,
    -7057,
    -26), (-170, 26, 7393)), 3, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0048 : BasePool := (.node gPool3p63_pool63_part_0046
    gPool3p63_pool63_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0049 : BasePool := (.leaf ⟨((2465, 6862, -1234), (4930,
    -2641,
    -4838), (-4930, 790, -5455)), 3, 5, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0050 : BasePool := (.leaf ⟨((-3505, -4874, -4318), (5930,
    -4415,
    170), (-2690, -3382, 6001)), 3, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0051 : BasePool := (.node gPool3p63_pool63_part_0049
    gPool3p63_pool63_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0052 : BasePool := (.node gPool3p63_pool63_part_0048
    gPool3p63_pool63_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0053 : BasePool := (.leaf ⟨((1055, -6914, 2402), (4930,
    2465, 4930), (-5410, 898, 4961)), 3, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0054 : BasePool := (.leaf ⟨((145, 6554, -3422), (-7370,
    -145,
    -590), (-590, 3422, 6529)), 3, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0055 : BasePool := (.node gPool3p63_pool63_part_0053
    gPool3p63_pool63_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0056 : BasePool := (.leaf ⟨((65, 7306, 1142), (-2470,
    -1055,
    6890), (6970, -442, 2431)), 3, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0057 : BasePool := (.leaf ⟨((6895, -1870, 1910), (-2446,
    -6545, 2422),
    (1078, -2890, -6721)), 4, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0058 : BasePool := (.node gPool3p63_pool63_part_0056
    gPool3p63_pool63_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0059 : BasePool := (.node gPool3p63_pool63_part_0055
    gPool3p63_pool63_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0060 : BasePool := (.node gPool3p63_pool63_part_0052
    gPool3p63_pool63_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0061 : BasePool := (.node gPool3p63_pool63_part_0045
    gPool3p63_pool63_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0062 : BasePool := (.node gPool3p63_pool63_part_0030
    gPool3p63_pool63_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0063 : BasePool := (.leaf ⟨((5887,
    -3970, 2066), (290, 3745, 6370), (-4466, -4990, 3137)), 4, 2, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0064 : BasePool := (.leaf ⟨((2017, -2410,
    -6694), (7030, 1745, 1490), (1094, -6770, 2767)), 4, 2, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0065 : BasePool := (.node gPool3p63_pool63_part_0063
    gPool3p63_pool63_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0066 : BasePool := (.leaf ⟨((-5887, 1450,
    4234), (-3290, -6145, -2470), (3034, -3850, 5537)), 4, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0067 : BasePool := (.leaf ⟨((4369, -2410,
    -5458), (-5542, -4145, -2606), (-2210, 5630, -4255)), 4, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0068 : BasePool := (.node gPool3p63_pool63_part_0066
    gPool3p63_pool63_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0069 : BasePool := (.node gPool3p63_pool63_part_0065
    gPool3p63_pool63_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0070 : BasePool := (.leaf ⟨((497, -6170, -4046), (-3590,
    -3745, 5270), (-6446, 1610, -3247)), 4, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0071 : BasePool := (.leaf ⟨((6463, -3250, -1534), (-2210,
    -1105, -6970), (2834, 6550, -1937)), 4, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0072 : BasePool := (.node gPool3p63_pool63_part_0070
    gPool3p63_pool63_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0073 : BasePool := (.leaf ⟨((385, 1466, 7238), (7370,
    385,
    -470), (-470, 7238, -1441)), 4, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0074 : BasePool := (.leaf ⟨((1105, 2414, 6902), (-6530,
    -2815, 2030), (3290, -6398, 1711)), 4, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0075 : BasePool := (.node gPool3p63_pool63_part_0073
    gPool3p63_pool63_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0076 : BasePool := (.node gPool3p63_pool63_part_0072
    gPool3p63_pool63_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0077 : BasePool := (.node gPool3p63_pool63_part_0069
    gPool3p63_pool63_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0078 : BasePool := (.leaf ⟨((625, -7282, -1126), (5650,
    1199, -4618), (4730, -470, 5665)), 4, 5, 9,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0079 : BasePool := (.leaf ⟨((4145, -5630, 2410), (6050,
    3313, -2666), (950, 3466, 6463)), 4, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0080 : BasePool := (.node gPool3p63_pool63_part_0078
    gPool3p63_pool63_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0081 : BasePool := (.leaf ⟨((-65, 6970, 2470), (6530,
    -1105,
    3290), (3470, 2210, -6145)), 1, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0082 : BasePool := (.leaf ⟨((5455, 4990, -170), (-3590,
    3745, -5270), (-3470, 3970, 5185)), 1, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0083 : BasePool := (.node gPool3p63_pool63_part_0081
    gPool3p63_pool63_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0084 : BasePool := (.node gPool3p63_pool63_part_0080
    gPool3p63_pool63_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0085 : BasePool := (.leaf ⟨((5665, -4370, 1870), (-4730,
    -4895, 2890), (-470, -3410, -6545)), 1, 0,
    4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0086 : BasePool := (.leaf ⟨((-5665, -470, 4730), (1870,
    6545, 2890), (-4370, 3410, -4895)), 3, 0, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0087 : BasePool := (.node gPool3p63_pool63_part_0085
    gPool3p63_pool63_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0088 : BasePool := (.leaf ⟨((2785, -4522, -5146), (3430,
    5729, -3178), (5930, -1190, 4255)), 4, 5,
    3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0089 : BasePool := (.leaf ⟨((145, -1450, 7250), (230,
    -7247,
    -1454), (7390, 254, -97)), 4, 6, 16,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0090 : BasePool := (.node gPool3p63_pool63_part_0088
    gPool3p63_pool63_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0091 : BasePool := (.node gPool3p63_pool63_part_0087
    gPool3p63_pool63_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0092 : BasePool := (.node gPool3p63_pool63_part_0084
    gPool3p63_pool63_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0093 : BasePool := (.node gPool3p63_pool63_part_0077
    gPool3p63_pool63_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0094 : BasePool := (.leaf ⟨((-7105, 986, -1798), (-2030,
    -2465, 6670), (290,
    6902, 2639)), 1, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0095 : BasePool := (.leaf ⟨((145, -6050, -4250), (4930,
    3247, -4454), (5510, -2746,
    4097)), 1, 5, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0096 : BasePool := (.node gPool3p63_pool63_part_0094
    gPool3p63_pool63_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0097 : BasePool := (.leaf ⟨((145, -4250, -6050), (5510,
    4097, -2746), (4930, -4454,
    3247)), 1, 6, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0098 : BasePool := (.leaf ⟨((-3915, -6120, 1380), (2088,
    -2805, -6516), (5916, -3060,
    3213)), 0, 2, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0099 : BasePool := (.node gPool3p63_pool63_part_0097
    gPool3p63_pool63_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0100 : BasePool := (.node gPool3p63_pool63_part_0096
    gPool3p63_pool63_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0101 : BasePool := (.leaf ⟨((4751, -5230, -2182), (4318,
    5185, -3026),
    (3670, 670, 6385)), 1, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0102 : BasePool := (.leaf ⟨((-6001, 3890, -1882), (-782,
    -4145, -6074), (-4250,
    -4730, 3775)), 1, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0103 : BasePool := (.node gPool3p63_pool63_part_0101
    gPool3p63_pool63_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0104 : BasePool := (.leaf ⟨((-1217, 7006, -2030), (-7294,
    -1183, 290),
    (-50, 2050, 7105)), 1, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0105 : BasePool := (.leaf ⟨((895, -4922, 5446), (-5110,
    3521, 4022), (-5270,
    -4250, -2975)), 1, 6, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0106 : BasePool := (.node gPool3p63_pool63_part_0104
    gPool3p63_pool63_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0107 : BasePool := (.node gPool3p63_pool63_part_0103
    gPool3p63_pool63_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0108 : BasePool := (.node gPool3p63_pool63_part_0100
    gPool3p63_pool63_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0109 : BasePool := (.leaf ⟨((1825, -4250, -5770), (5942,
    -2431, 3670), (-4006, -5542, 2815)), 2, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0110 : BasePool := (.leaf ⟨((-7009, 2290, -562), (-638,
    -145,
    7366), (2270, 7030, 335)), 3, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0111 : BasePool := (.node gPool3p63_pool63_part_0109
    gPool3p63_pool63_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0112 : BasePool := (.leaf ⟨((-3631, -6110, 2042), (2158,
    1055,
    6994), (-6070, 4030, 1265)), 3, 2, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0113 : BasePool := (.leaf ⟨((-1055, -6070, 4090), (-7286,
    1265, -2),
    (-698, -4030, -6161)), 3, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0114 : BasePool := (.node gPool3p63_pool63_part_0112
    gPool3p63_pool63_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0115 : BasePool := (.node gPool3p63_pool63_part_0111
    gPool3p63_pool63_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0116 : BasePool := (.leaf ⟨((-4097, -4654, 4030), (-5746,
    1153, -4510), (2210, -5630, -4255)), 3, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0117 : BasePool := (.leaf ⟨((2975, -6230, 2650), (986,
    -2465,
    -6902), (6698, 3130, -161)), 4, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0118 : BasePool := (.node gPool3p63_pool63_part_0116
    gPool3p63_pool63_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0119 : BasePool := (.leaf ⟨((-4145, -4270, -4390), (274,
    -5425, 5018), (-6118, 2650, 3199)), 4, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0120 : BasePool := (.leaf ⟨((671, 3850, 6278), (7322,
    -1025,
    -154), (790, 6230, -3905)), 3, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0121 : BasePool := (.node gPool3p63_pool63_part_0119
    gPool3p63_pool63_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0122 : BasePool := (.node gPool3p63_pool63_part_0118
    gPool3p63_pool63_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0123 : BasePool := (.node gPool3p63_pool63_part_0115
    gPool3p63_pool63_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0124 : BasePool := (.node gPool3p63_pool63_part_0108
    gPool3p63_pool63_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0125 : BasePool := (.node gPool3p63_pool63_part_0093
    gPool3p63_pool63_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0126 : BasePool := (.node gPool3p63_pool63_part_0062
    gPool3p63_pool63_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0127 : BasePool := (.leaf ⟨((3213, 5100, -4284), (-84,
    -4725, -5688), (-6660, 2520, -1995)), 0, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0128 : BasePool := (.leaf ⟨((-5777, 4510, -986), (3890,
    3905, -4930), (-2486, -4370, -5423)), 1, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0129 : BasePool := (.node gPool3p63_pool63_part_0127
    gPool3p63_pool63_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0130 : BasePool := (.leaf ⟨((4063, 5950, 1666), (-4270,
    4145, -4390), (-4466, 1450, 5713)), 1, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0131 : BasePool := (.leaf ⟨((-4655, -3430, 4610), (-3674,
    -2785, -5782), (4418, -5930, 49)), 4, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0132 : BasePool := (.node gPool3p63_pool63_part_0130
    gPool3p63_pool63_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0133 : BasePool := (.node gPool3p63_pool63_part_0129
    gPool3p63_pool63_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0134 : BasePool := (.leaf ⟨((3695, -5990, 2270), (-1490,
    1745, 7030), (-6230, -3970, -335)), 3, 0,
    13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0135 : BasePool := (.leaf ⟨((-2805, -180, 6840), (-3060,
    -6579, -1428), (6120, -3372, 2421)), 0, 6, 17,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0136 : BasePool := (.node gPool3p63_pool63_part_0134
    gPool3p63_pool63_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0137 : BasePool := (.leaf ⟨((-2815, -2030, 6530), (526,
    -7105, -1982), (6818, -290, 2849)), 3, 2,
    13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0138 : BasePool := (.leaf ⟨((2801, -6650, 1618), (-3382,
    175, 6574), (-5950, -3230, -2975)), 4, 2, 7,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0139 : BasePool := (.node gPool3p63_pool63_part_0137
    gPool3p63_pool63_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0140 : BasePool := (.node gPool3p63_pool63_part_0136
    gPool3p63_pool63_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0141 : BasePool := (.node gPool3p63_pool63_part_0133
    gPool3p63_pool63_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0142 : BasePool := (.leaf ⟨((385, 3170, -6670), (5614,
    -4465, -1798), (-4798, -4970,
    -2639)), 4, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0143 : BasePool := (.leaf ⟨((-527, -6970, 2414), (-2570,
    -2095, -6610), (6914, -1310,
    -2273)), 4, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0144 : BasePool := (.node gPool3p63_pool63_part_0142
    gPool3p63_pool63_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0145 : BasePool := (.leaf ⟨((-6895, -1910, 1870), (2650,
    -4207, 5474), (-350,
    5774, 4607)), 4, 5, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0146 : BasePool := (.leaf ⟨((-4495, 406, 5858), (-2330,
    -6895, -1310), (5390, -2642,
    4319)), 3, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0147 : BasePool := (.node gPool3p63_pool63_part_0145
    gPool3p63_pool63_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0148 : BasePool := (.node gPool3p63_pool63_part_0144
    gPool3p63_pool63_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0149 : BasePool := (.leaf ⟨((-3647, -5950, -2446), (5230,
    -1105, -5110),
    (3746, -4250, 4753)), 4, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0150 : BasePool := (.leaf ⟨((5105, -3170, -4310), (2834,
    6655, -1538), (4538,
    -590, 5809)), 4, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0151 : BasePool := (.node gPool3p63_pool63_part_0149
    gPool3p63_pool63_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0152 : BasePool := (.leaf ⟨((4495, -5510, -2030), (1090,
    3295, -6530), (5770,
    3670, 2815)), 1, 0, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0153 : BasePool := (.leaf ⟨((1395, 4500, 5700), (-7020,
    -651, 2232), (1860, -5832,
    4149)), 0, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0154 : BasePool := (.node gPool3p63_pool63_part_0152
    gPool3p63_pool63_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0155 : BasePool := (.node gPool3p63_pool63_part_0151
    gPool3p63_pool63_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0156 : BasePool := (.node gPool3p63_pool63_part_0148
    gPool3p63_pool63_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0157 : BasePool := (.node gPool3p63_pool63_part_0141
    gPool3p63_pool63_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0158 : BasePool := (.leaf ⟨((2209, 6370, -3038), (3038,
    2015, 6434), (6370, -3170, -2015)), 1, 2, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0159 : BasePool := (.leaf ⟨((1615, -7106, 1258), (-1630,
    -1615,
    -7030), (7030, 1258, -1919)), 1, 6, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0160 : BasePool := (.node gPool3p63_pool63_part_0158
    gPool3p63_pool63_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0161 : BasePool := (.leaf ⟨((6767, -1010, -2806), (-670,
    -7295, 1010), (-2906, -670, -6767)), 3, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0162 : BasePool := (.leaf ⟨((1825, -4006, -5942), (5770,
    -2815, 3670), (-4250, -5542, 2431)), 3, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0163 : BasePool := (.node gPool3p63_pool63_part_0161
    gPool3p63_pool63_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0164 : BasePool := (.node gPool3p63_pool63_part_0160
    gPool3p63_pool63_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0165 : BasePool := (.leaf ⟨((-1951, -2210,
    6782), (782, -7055, -2074), (7090, 170, 2095)), 3, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0166 : BasePool := (.leaf ⟨((-7055, -170, -2210),
    (1930, -4097, -5846), (-1090, -6154, 3953)), 1, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0167 : BasePool := (.node gPool3p63_pool63_part_0165
    gPool3p63_pool63_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0168 : BasePool := (.leaf ⟨((-6545, 986, 3298),
    (3430, 2465, 6070), (-290, 6902, -2639)), 3, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0169 : BasePool := (.leaf ⟨((4495, -4930, -3190), (5234,
    5185, -638), (2662, -1870, 6641)), 4, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0170 : BasePool := (.node gPool3p63_pool63_part_0168
    gPool3p63_pool63_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0171 : BasePool := (.node gPool3p63_pool63_part_0167
    gPool3p63_pool63_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0172 : BasePool := (.node gPool3p63_pool63_part_0164
    gPool3p63_pool63_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0173 : BasePool := (.leaf ⟨((4145, 2606,
    -5542), (5630, -4255, 2210), (-2410, -5458, -4369)), 1, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0174 : BasePool := (.leaf ⟨((5663, -4250,
    2134), (-3290, -1105, 6530), (-3434, -5950, -2737)), 4, 2, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0175 : BasePool := (.node gPool3p63_pool63_part_0173
    gPool3p63_pool63_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0176 : BasePool := (.leaf ⟨((7135,
    -530, 1870), (-230, -7295, -1190), (1930, 1090, -7055)), 1, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0177 : BasePool := (.leaf ⟨((2465, 170,
    6970), (2030, 7055, -890), (-6670, 2210, 2305)), 2, 0, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0178 : BasePool := (.node gPool3p63_pool63_part_0176
    gPool3p63_pool63_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0179 : BasePool := (.node gPool3p63_pool63_part_0175
    gPool3p63_pool63_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0180 : BasePool := (.leaf ⟨((-785,
    6770, -2870), (4730, -1745, -5410), (-5630, -2410, -4145)), 3, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0181 : BasePool := (.leaf ⟨((-145,
    6050, -4250), (1450, -4145, -5950), (-7250, -950, -1105)), 2, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0182 : BasePool := (.node gPool3p63_pool63_part_0180
    gPool3p63_pool63_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0183 : BasePool := (.leaf ⟨((1105, -7190, -1330), (7310,
    1055, 370), (-170, -1370, 7265)), 2, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0184 : BasePool := (.leaf ⟨((3695, -2270, 5990), (6230,
    -335, -3970), (1490, 7030, 1745)), 3, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0185 : BasePool := (.node gPool3p63_pool63_part_0183
    gPool3p63_pool63_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0186 : BasePool := (.node gPool3p63_pool63_part_0182
    gPool3p63_pool63_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0187 : BasePool := (.node gPool3p63_pool63_part_0179
    gPool3p63_pool63_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0188 : BasePool := (.node gPool3p63_pool63_part_0172
    gPool3p63_pool63_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0189 : BasePool := (.node gPool3p63_pool63_part_0157
    gPool3p63_pool63_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0190 : BasePool := (.leaf ⟨((765, 6120, -4080), (7272,
    -1245, -504), (-1104, -3960,
    -6147)), 0, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0191 : BasePool := (.leaf ⟨((765, -6480, 3480), (2448,
    -3075, -6264), (6936, 1800, 1827)),
    0, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0192 : BasePool := (.node gPool3p63_pool63_part_0190
    gPool3p63_pool63_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0193 : BasePool := (.leaf ⟨((-867, -7344, 0), (-6480,
    765,
    -3480), (3456, -408, -6525)), 0,
    4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0194 : BasePool := (.leaf ⟨((-1395, -6732, -2724), (180,
    -2805, 6840), (-7260, 1224, 693)), 0, 6, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0195 : BasePool := (.node gPool3p63_pool63_part_0193
    gPool3p63_pool63_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0196 : BasePool := (.node gPool3p63_pool63_part_0192
    gPool3p63_pool63_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0197 : BasePool := (.leaf ⟨((5355, 5100, 0), (780, -819,
    -7308), (-5040, 5292, -1131)), 0,
    6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0198 : BasePool := (.leaf ⟨((-6525, 408, -3456), (-3480,
    -765, 6480), (0, 7344, 867)), 0, 5, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0199 : BasePool := (.node gPool3p63_pool63_part_0197
    gPool3p63_pool63_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0200 : BasePool := (.leaf ⟨((-5355, 3060, 4080), (4500,
    5619, 1692), (-2400, 3708, -5931)), 0, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0201 : BasePool := (.leaf ⟨((-2161, -1198, 6970), (-2270,
    -6785, -1870), (6698, -2686, 1615)), 2, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0202 : BasePool := (.node gPool3p63_pool63_part_0200
    gPool3p63_pool63_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0203 : BasePool := (.node gPool3p63_pool63_part_0199
    gPool3p63_pool63_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0204 : BasePool := (.node gPool3p63_pool63_part_0196
    gPool3p63_pool63_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0205 : BasePool := (.leaf ⟨((463, 6034, 4250), (1666,
    4063,
    -5950), (-7190, 1330, -1105)),
    2, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0206 : BasePool := (.leaf ⟨((-5567, 3694, 3170), (-4306,
    -5983, -590), (2270, -2290, 6655)), 2, 1,
    10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0207 : BasePool := (.node gPool3p63_pool63_part_0205
    gPool3p63_pool63_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0208 : BasePool := (.leaf ⟨((5729, -3178, 3430), (1190,
    -4255, -5930), (4522, 5146, -2785)), 2,
    1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0209 : BasePool := (.leaf ⟨((-6239, 3298, 2210), (-2210,
    -6305, 3170), (3298, 2014, 6305)), 2, 1, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0210 : BasePool := (.node gPool3p63_pool63_part_0208
    gPool3p63_pool63_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0211 : BasePool := (.node gPool3p63_pool63_part_0207
    gPool3p63_pool63_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0212 : BasePool := (.leaf ⟨((-5455, 3470, -3590), (-4094,
    -65, 6158), (2858, 6530, 1969)),
    2, 2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0213 : BasePool := (.leaf ⟨((-2767, -6670, 1594), (3950,
    -145, 6250), (-5606, 3190, 3617)), 2, 2,
    16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0214 : BasePool := (.node gPool3p63_pool63_part_0212
    gPool3p63_pool63_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0215 : BasePool := (.leaf ⟨((3775, -4730, 4250), (6074,
    4145, -782), (-1882, 3890, 6001)), 2, 3,
    1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0216 : BasePool := (.leaf ⟨((3745, -5270, 3590), (6374,
    2975, -2282), (182, 4250, 6049)), 2, 3, 3,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0217 : BasePool := (.node gPool3p63_pool63_part_0215
    gPool3p63_pool63_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0218 : BasePool := (.node gPool3p63_pool63_part_0214
    gPool3p63_pool63_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0219 : BasePool := (.node gPool3p63_pool63_part_0211
    gPool3p63_pool63_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0220 : BasePool := (.node gPool3p63_pool63_part_0204
    gPool3p63_pool63_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0221 : BasePool := (.leaf ⟨((4769, 5570, 958), (142,
    1135,
    -7306), (-5650,
    4730, 625)), 2, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0222 : BasePool := (.leaf ⟨((527, 7310, -986), (-1150,
    -895,
    -7250), (-7286, 670,
    1073)), 2, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0223 : BasePool := (.node gPool3p63_pool63_part_0221
    gPool3p63_pool63_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0224 : BasePool := (.leaf ⟨((175, -6650, 3230), (3382,
    -2801, -5950), (6574, 1618,
    2975)), 2, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0225 : BasePool := (.leaf ⟨((-2177, 6286, 3230), (6686,
    2927, -1190), (-2290, 2570,
    -6545)), 2, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0226 : BasePool := (.node gPool3p63_pool63_part_0224
    gPool3p63_pool63_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0227 : BasePool := (.node gPool3p63_pool63_part_0223
    gPool3p63_pool63_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0228 : BasePool := (.leaf ⟨((-5215, -5230, 370), (5198,
    -5089, 1330),
    (-686, 1198, 7265)), 2, 4, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0229 : BasePool := (.leaf ⟨((1105, -3290, 6530), (-4250,
    -5663, -2134),
    (5950, -3434, -2737)), 2, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0230 : BasePool := (.node gPool3p63_pool63_part_0228
    gPool3p63_pool63_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0231 : BasePool := (.leaf ⟨((2465, 6554, -2378), (170,
    2465,
    6970),
    (6970, -2378, 671)), 2, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0232 : BasePool := (.leaf ⟨((1615, -7106, -1258), (-4930,
    -145, -5510), (5270,
    2042, -4769)), 2, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0233 : BasePool := (.node gPool3p63_pool63_part_0231
    gPool3p63_pool63_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0234 : BasePool := (.node gPool3p63_pool63_part_0230
    gPool3p63_pool63_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0235 : BasePool := (.node gPool3p63_pool63_part_0227
    gPool3p63_pool63_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0236 : BasePool := (.leaf ⟨((6655, 442, 3194), (2890,
    2431,
    -6358), (-1430, 6970, 2015)), 2, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0237 : BasePool := (.leaf ⟨((2095, 6610, 2570), (-1310,
    -2273, 6914),
    (6970, -2414, 527)), 2, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0238 : BasePool := (.node gPool3p63_pool63_part_0236
    gPool3p63_pool63_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0239 : BasePool := (.leaf ⟨((1855, -6650, -2650), (4570,
    -1007, 5726),
    (-5510, -3074, 3857)), 2, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0240 : BasePool := (.leaf ⟨((1105, 5110, -5230), (-4250,
    4753, 3746),
    (5950, 2446, 3647)), 2, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0241 : BasePool := (.node gPool3p63_pool63_part_0239
    gPool3p63_pool63_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0242 : BasePool := (.node gPool3p63_pool63_part_0238
    gPool3p63_pool63_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0243 : BasePool := (.leaf ⟨((-2975, 4558, 5006), (5950,
    4369,
    -442), (-3230, 3850, -5425)), 2, 6, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0244 : BasePool := (.leaf ⟨((-2255, 4310, -5570), (-982,
    5599,
    4730), (6974, 2182, -1135)), 3, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0245 : BasePool := (.node gPool3p63_pool63_part_0243
    gPool3p63_pool63_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0246 : BasePool := (.leaf ⟨((-401, 3470, -6518), (-4318,
    5185,
    3026), (5990, 3970, 1745)), 3, 2, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0247 : BasePool := (.leaf ⟨((1855, 5930, -4010), (-7126,
    1135, -1618),
    (-682, 4270, 5999)), 3, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0248 : BasePool := (.node gPool3p63_pool63_part_0246
    gPool3p63_pool63_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0249 : BasePool := (.node gPool3p63_pool63_part_0245
    gPool3p63_pool63_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0250 : BasePool := (.node gPool3p63_pool63_part_0242
    gPool3p63_pool63_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0251 : BasePool := (.node gPool3p63_pool63_part_0235
    gPool3p63_pool63_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0252 : BasePool := (.node gPool3p63_pool63_part_0220
    gPool3p63_pool63_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0253 : BasePool := (.node gPool3p63_pool63_part_0189
    gPool3p63_pool63_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0254 : BasePool := (.node gPool3p63_pool63_part_0126
    gPool3p63_pool63_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0255 : BasePool := (.leaf ⟨((-1343, 6890, 2326), (-6970,
    -545, -2410), (-2074, -2630, 6593)), 3, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0256 : BasePool := (.leaf ⟨((607, 7370, -26), (1450,
    -145,
    -7250), (-7226, 590, -1457)), 3, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0257 : BasePool := (.node gPool3p63_pool63_part_0255
    gPool3p63_pool63_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0258 : BasePool := (.leaf ⟨((1423, -2290, 6886), (7250,
    145,
    -1450), (314, 7030, 2273)), 3, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0259 : BasePool := (.leaf ⟨((463, -6034, -4250), (-1666,
    4063, -5950), (7190, 1330, -1105)), 3, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0260 : BasePool := (.node gPool3p63_pool63_part_0258
    gPool3p63_pool63_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0261 : BasePool := (.node gPool3p63_pool63_part_0257
    gPool3p63_pool63_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0262 : BasePool := (.leaf ⟨((5137, 5234, -950), (2434,
    -3487, -6050), (-4730, 3890, -4145)), 3, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0263 : BasePool := (.leaf ⟨((1247, -5546, 4730), (6554,
    -1247, -3190), (3190, 4730, 4705)), 3, 4, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0264 : BasePool := (.node gPool3p63_pool63_part_0262
    gPool3p63_pool63_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0265 : BasePool := (.leaf ⟨((5777, -4586, 530), (-4486,
    -5777, -1090), (1090, 530, -7295)), 3, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0266 : BasePool := (.leaf ⟨((-5713, 4234, 2030), (4234,
    3263, 5110), (2030, 5110, -4945)), 3, 4, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0267 : BasePool := (.node gPool3p63_pool63_part_0265
    gPool3p63_pool63_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0268 : BasePool := (.node gPool3p63_pool63_part_0264
    gPool3p63_pool63_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0269 : BasePool := (.node gPool3p63_pool63_part_0261
    gPool3p63_pool63_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0270 : BasePool := (.leaf ⟨((2111, 6202, -3430), (1610,
    -3905, -6070), (-6902, 986, -2465)), 3, 4,
    14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0271 : BasePool := (.leaf ⟨((-2815, -6530, 2030), (6818,
    -2849, 290), (526, 1982, 7105)), 3, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0272 : BasePool := (.node gPool3p63_pool63_part_0270
    gPool3p63_pool63_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0273 : BasePool := (.leaf ⟨((4625, -4646, 3422), (-5270,
    -1615, 4930), (-2350, -5522, -4321)), 3, 5, 6,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0274 : BasePool := (.leaf ⟨((-1105, -1118, 7226), (7310,
    1,
    1118), (-170, 7310, 1105)), 3, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0275 : BasePool := (.node gPool3p63_pool63_part_0273
    gPool3p63_pool63_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0276 : BasePool := (.node gPool3p63_pool63_part_0272
    gPool3p63_pool63_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0277 : BasePool := (.leaf ⟨((6545, -3374, -682), (1870,
    2255, 6790), (-2890, -6182, 2849)), 3, 5,
    17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0278 : BasePool := (.leaf ⟨((1615, 7106, 1258), (4930,
    -145,
    -5510), (-5270, 2042, -4769)), 3, 5, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0279 : BasePool := (.node gPool3p63_pool63_part_0277
    gPool3p63_pool63_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0280 : BasePool := (.leaf ⟨((-3535, 6154, 2078), (1270,
    2975, -6650), (-6370, -2822, -2479)), 3, 6,
    3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0281 : BasePool := (.leaf ⟨((785, 7342, -406), (-6770,
    881,
    2842), (2870, 70, 6815)), 3, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0282 : BasePool := (.node gPool3p63_pool63_part_0280
    gPool3p63_pool63_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0283 : BasePool := (.node gPool3p63_pool63_part_0279
    gPool3p63_pool63_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0284 : BasePool := (.node gPool3p63_pool63_part_0276
    gPool3p63_pool63_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0285 : BasePool := (.node gPool3p63_pool63_part_0269
    gPool3p63_pool63_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0286 : BasePool := (.leaf ⟨((-1055, -4090, 6070), (-7190,
    1727, -86), (-1370, -5914,
    -4223)), 3, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0287 : BasePool := (.leaf ⟨((2255, -4970, -4990), (6790,
    143, 2926), (-1870, -5474,
    4607)), 3, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0288 : BasePool := (.node gPool3p63_pool63_part_0286
    gPool3p63_pool63_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0289 : BasePool := (.leaf ⟨((1025, 658, -7294), (5950,
    -4369, 442), (-4270, -5930,
    -1135)), 3, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0290 : BasePool := (.leaf ⟨((-7105, 1954, -622), (-2030,
    -6385, 3130), (290, 3178,
    6671)), 3, 6, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0291 : BasePool := (.node gPool3p63_pool63_part_0289
    gPool3p63_pool63_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0292 : BasePool := (.node gPool3p63_pool63_part_0288
    gPool3p63_pool63_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0293 : BasePool := (.leaf ⟨((117, -7320, 1044), (-456,
    1035,
    7308),
    (-7380, -180, -435)), 0, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0294 : BasePool := (.leaf ⟨((-2575, 6602, -2114), (4550,
    3311, 4798), (5230,
    370, -5215)), 2, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0295 : BasePool := (.node gPool3p63_pool63_part_0293
    gPool3p63_pool63_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0296 : BasePool := (.leaf ⟨((175, 6650, -3230), (-3382,
    -2801, -5950), (-6574,
    1618, 2975)), 3, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0297 : BasePool := (.leaf ⟨((6545, 3010, 1670), (3298,
    -6511, -1190), (986, 1798,
    -7105)), 3, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0298 : BasePool := (.node gPool3p63_pool63_part_0296
    gPool3p63_pool63_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0299 : BasePool := (.node gPool3p63_pool63_part_0295
    gPool3p63_pool63_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0300 : BasePool := (.node gPool3p63_pool63_part_0292
    gPool3p63_pool63_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0301 : BasePool := (.leaf ⟨((1105, -5110, 5230), (4522,
    -3679,
    -4550), (5746, 3878, 2575)), 3, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0302 : BasePool := (.leaf ⟨((-7245, -1260, -780), (-1260,
    3189,
    6552), (-780, 6552, -3339)), 0, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0303 : BasePool := (.node gPool3p63_pool63_part_0301
    gPool3p63_pool63_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0304 : BasePool := (.leaf ⟨((3857, 5590, -2926), (-5510,
    4655,
    1630), (3074, 1330, 6593)), 3, 3, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0305 : BasePool := (.leaf ⟨((-3915, 5916, 2088), (1380,
    3213, -6516),
    (-6120, -3060, -2805)), 0, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0306 : BasePool := (.node gPool3p63_pool63_part_0304
    gPool3p63_pool63_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0307 : BasePool := (.node gPool3p63_pool63_part_0303
    gPool3p63_pool63_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0308 : BasePool := (.leaf ⟨((3263, -4234, 5110), (-4234,
    -5713, -2030), (5110, -2030, -4945)), 2, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0309 : BasePool := (.leaf ⟨((-6895, 2642, 406), (1310,
    4319,
    -5858), (-2330, -5390, -4495)), 2, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0310 : BasePool := (.node gPool3p63_pool63_part_0308
    gPool3p63_pool63_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0311 : BasePool := (.leaf ⟨((-1615, 2234, 6862), (-6970,
    -2305, -890), (1870, -6662, 2609)), 2, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0312 : BasePool := (.leaf ⟨((-5759, 3590, 2938), (-3862,
    -6305, 134), (2570, -1430, 6785)), 3, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0313 : BasePool := (.node gPool3p63_pool63_part_0311
    gPool3p63_pool63_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0314 : BasePool := (.node gPool3p63_pool63_part_0310
    gPool3p63_pool63_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0315 : BasePool := (.node gPool3p63_pool63_part_0307
    gPool3p63_pool63_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0316 : BasePool := (.node gPool3p63_pool63_part_0300
    gPool3p63_pool63_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0317 : BasePool := (.node gPool3p63_pool63_part_0285
    gPool3p63_pool63_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0318 : BasePool := (.leaf ⟨((527, -7310, 986), (1150,
    -895,
    -7250), (7286, 670, 1073)), 3, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0319 : BasePool := (.leaf ⟨((-4879,
    2470, -4978), (-4522, -5615, 1646), (-3230, 4130, 5215)), 3, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0320 : BasePool := (.node gPool3p63_pool63_part_0318
    gPool3p63_pool63_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0321 : BasePool := (.leaf ⟨((4655, -2290, -5270), (2002,
    -5711, 4250), (-5386, -4102, -2975)), 2, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0322 : BasePool := (.leaf ⟨((-145, -7250, -1450), (4250,
    1105, -5950), (6050, -950, 4145)), 3, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0323 : BasePool := (.node gPool3p63_pool63_part_0321
    gPool3p63_pool63_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0324 : BasePool := (.node gPool3p63_pool63_part_0320
    gPool3p63_pool63_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0325 : BasePool := (.leaf ⟨((-1825, 5770, 4250), (-6826,
    -2735, 782), (2182, -3730, 6001)), 3, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0326 : BasePool := (.leaf ⟨((3425, 5378, -3746), (3950,
    1679, 6022), (5230, -4790, -2095)), 2, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0327 : BasePool := (.node gPool3p63_pool63_part_0325
    gPool3p63_pool63_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0328 : BasePool := (.leaf ⟨((4145, 5542, 2606), (2410,
    -4369, 5458), (5630, -2210, -4255)), 3, 5, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0329 : BasePool := (.leaf ⟨((-2815, 5770, -3670), (2030,
    4495, 5510), (6530, 1090, -3295)), 3, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0330 : BasePool := (.node gPool3p63_pool63_part_0328
    gPool3p63_pool63_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0331 : BasePool := (.node gPool3p63_pool63_part_0327
    gPool3p63_pool63_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0332 : BasePool := (.node gPool3p63_pool63_part_0324
    gPool3p63_pool63_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0333 : BasePool := (.leaf ⟨((5355, -5100, 0), (-780,
    -819,
    -7308), (5040, 5292, -1131)), 0, 6, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0334 : BasePool := (.leaf ⟨((-145, 7250, 1450), (-4250,
    1105, -5950), (-6050, -950, 4145)), 2, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0335 : BasePool := (.node gPool3p63_pool63_part_0333
    gPool3p63_pool63_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0336 : BasePool := (.leaf ⟨((1105, 7190, 1330), (-7310,
    1055, 370), (170, -1370, 7265)), 3, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0337 : BasePool := (.leaf ⟨((405, 1056, 7308), (240,
    -7317,
    1044), (7380, 180, -435)), 0, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0338 : BasePool := (.node gPool3p63_pool63_part_0336
    gPool3p63_pool63_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0339 : BasePool := (.node gPool3p63_pool63_part_0335
    gPool3p63_pool63_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0340 : BasePool := (.leaf ⟨((929, 7310, 622), (-5378,
    1105,
    -4954), (-4990, 170, 5455)), 2, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0341 : BasePool := (.leaf ⟨((-3905, -4370, -4510),
    (-4930,
    5423, -986), (3890, 2486, -5777)), 2, 5, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0342 : BasePool := (.node gPool3p63_pool63_part_0340
    gPool3p63_pool63_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0343 : BasePool := (.leaf ⟨((-1105, 1118, -7226), (-7310,
    1,
    1118), (170, 7310, 1105)), 2, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0344 : BasePool := (.leaf ⟨((-5345, 1498, 4886), (-1190,
    6511, -3298), (-4970, -3170, -4465)), 2, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0345 : BasePool := (.node gPool3p63_pool63_part_0343
    gPool3p63_pool63_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0346 : BasePool := (.node gPool3p63_pool63_part_0342
    gPool3p63_pool63_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0347 : BasePool := (.node gPool3p63_pool63_part_0339
    gPool3p63_pool63_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0348 : BasePool := (.node gPool3p63_pool63_part_0332
    gPool3p63_pool63_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0349 : BasePool := (.leaf ⟨((2975, -3230, -5950), (-2974,
    5215, -4318), (6082, 4130,
    799)), 3, 3, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0350 : BasePool := (.leaf ⟨((-6593, 2630, 2074), (-2410,
    -545, -6970), (-2326, -6890,
    1343)), 3, 3, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0351 : BasePool := (.node gPool3p63_pool63_part_0349
    gPool3p63_pool63_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0352 : BasePool := (.leaf ⟨((2095, -4318, 5626), (1310,
    6001, 4118), (-6970, -170,
    2465)), 3, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0353 : BasePool := (.leaf ⟨((545, -4454, -5878), (6970,
    -1615, 1870), (-2410, -5678, 4079)),
    3, 6, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0354 : BasePool := (.node gPool3p63_pool63_part_0352
    gPool3p63_pool63_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0355 : BasePool := (.node gPool3p63_pool63_part_0351
    gPool3p63_pool63_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0356 : BasePool := (.leaf ⟨((-3505, -3470, 5510), (-2690,
    -4927, -4814), (5930,
    -4286, 1073)), 3, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0357 : BasePool := (.leaf ⟨((-7295, 1010, 670), (-670,
    -6767, 2906), (1010, 2806,
    6767)), 3, 6, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0358 : BasePool := (.node gPool3p63_pool63_part_0356
    gPool3p63_pool63_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0359 : BasePool := (.leaf ⟨((895, -5446, -4922), (5270,
    -2975, 4250), (-5110,
    -4022, 3521)), 3, 6, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0360 : BasePool := (.leaf ⟨((1105, 4250, 5950), (3590,
    4927,
    -4186), (-6370, 3514,
    -1327)), 3, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0361 : BasePool := (.node gPool3p63_pool63_part_0359
    gPool3p63_pool63_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0362 : BasePool := (.node gPool3p63_pool63_part_0358
    gPool3p63_pool63_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0363 : BasePool := (.node gPool3p63_pool63_part_0355
    gPool3p63_pool63_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0364 : BasePool := (.leaf ⟨((1105, -5110, 5230), (4250,
    4753,
    3746), (-5950, 2446, 3647)), 3, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0365 : BasePool := (.leaf ⟨((-6895, -1870, -1910), (-350,
    -4607,
    5774), (-2650, 5474, 4207)), 2, 5, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0366 : BasePool := (.node gPool3p63_pool63_part_0364
    gPool3p63_pool63_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0367 : BasePool := (.leaf ⟨((-1105, -6970, -2210), (6550,
    -1937, 2834), (-3250, -1534, 6463)), 2, 5, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0368 : BasePool := (.leaf ⟨((2815, -526, -6818), (-2030,
    -7105, -290), (-6530, 1982, -2849)), 3, 5, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0369 : BasePool := (.node gPool3p63_pool63_part_0367
    gPool3p63_pool63_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0370 : BasePool := (.node gPool3p63_pool63_part_0366
    gPool3p63_pool63_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0371 : BasePool := (.leaf ⟨((-2465, -2030,
    -6670), (-170, -7055, 2210), (-6970, 890, 2305)), 2, 0, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0372 : BasePool := (.leaf ⟨((-145, -6050, 4250),
    (-1450, -4145, -5950), (7250, -950, -1105)), 3, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0373 : BasePool := (.node gPool3p63_pool63_part_0371
    gPool3p63_pool63_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0374 : BasePool := (.leaf ⟨((-2465, 2030,
    6670), (170, -7055, 2210), (6970, 890, 2305)), 3, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0375 : BasePool := (.leaf ⟨((-4655, -5510, -1630),
    (5590, -3857, -2926), (1330, -3074, 6593)), 2, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0376 : BasePool := (.node gPool3p63_pool63_part_0374
    gPool3p63_pool63_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0377 : BasePool := (.node gPool3p63_pool63_part_0373
    gPool3p63_pool63_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0378 : BasePool := (.node gPool3p63_pool63_part_0370
    gPool3p63_pool63_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0379 : BasePool := (.node gPool3p63_pool63_part_0363
    gPool3p63_pool63_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0380 : BasePool := (.node gPool3p63_pool63_part_0348
    gPool3p63_pool63_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0381 : BasePool := (.node gPool3p63_pool63_part_0317
    gPool3p63_pool63_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0382 : BasePool := (.leaf ⟨((785, -7342, 406), (6770,
    881,
    2842), (-2870, 70, 6815)), 2, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0383 : BasePool := (.leaf ⟨((-6335, -3230, 2030), (3430,
    -6545, 290), (1670, 1190, 7105)), 2, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0384 : BasePool := (.node gPool3p63_pool63_part_0382
    gPool3p63_pool63_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0385 : BasePool := (.leaf ⟨((-6593, -2630, -2074), (2410,
    -545, -6970), (2326, -6890, 1343)), 2, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0386 : BasePool := (.leaf ⟨((-3521, 5110, 4022), (4922,
    -895, 5446), (4250, 5270, -2975)), 2, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0387 : BasePool := (.node gPool3p63_pool63_part_0385
    gPool3p63_pool63_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0388 : BasePool := (.node gPool3p63_pool63_part_0384
    gPool3p63_pool63_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0389 : BasePool := (.leaf ⟨((1423, 2290, -6886), (-7250,
    145, -1450), (-314, 7030, 2273)), 2, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0390 : BasePool := (.leaf ⟨((-2767, 6670, -1594), (-3950,
    -145, 6250), (5606, 3190, 3617)), 3, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0391 : BasePool := (.node gPool3p63_pool63_part_0389
    gPool3p63_pool63_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0392 : BasePool := (.leaf ⟨((2639, -4550, 5198), (1798,
    5825, 4186), (-6670, -230, 3185)), 3, 3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0393 : BasePool := (.leaf ⟨((6145, 3950, 1150), (-3950,
    5087, 3634), (1150, -3634, 6337)), 3, 6, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0394 : BasePool := (.node gPool3p63_pool63_part_0392
    gPool3p63_pool63_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0395 : BasePool := (.node gPool3p63_pool63_part_0391
    gPool3p63_pool63_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0396 : BasePool := (.node gPool3p63_pool63_part_0388
    gPool3p63_pool63_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0397 : BasePool := (.leaf ⟨((-2805, -6516, 2088), (-3060,
    3213, 5916), (-6120, 1380, -3915)), 0, 6,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0398 : BasePool := (.leaf ⟨((3857, -5590, 2926), (5510,
    4655, 1630), (-3074, 1330, 6593)), 2, 2, 16,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0399 : BasePool := (.node gPool3p63_pool63_part_0397
    gPool3p63_pool63_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0400 : BasePool := (.leaf ⟨((-4207, -2650, -5474), (1910,
    -6895, 1870), (-5774, -350, 4607)), 2, 3,
    4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0401 : BasePool := (.leaf ⟨((1855, -5930, 4010), (-2650,
    -4417, -5306), (6650, -106, -3233)), 2, 5, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0402 : BasePool := (.node gPool3p63_pool63_part_0400
    gPool3p63_pool63_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0403 : BasePool := (.node gPool3p63_pool63_part_0399
    gPool3p63_pool63_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0404 : BasePool := (.leaf ⟨((-4255, 1610, 5830), (-5930,
    -2513, -3634), (1190, -6766,
    2737)), 2, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0405 : BasePool := (.leaf ⟨((1937, 6550, 2834), (-6970,
    1105, 2210), (1534, -3250, 6463)),
    3, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0406 : BasePool := (.node gPool3p63_pool63_part_0404
    gPool3p63_pool63_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0407 : BasePool := (.leaf ⟨((1855, 5930, -4010), (2650,
    -4417, -5306), (-6650, -106,
    -3233)), 3, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0408 : BasePool := (.leaf ⟨((-2305, -2210, -6670), (6110,
    -4097, -754), (-3470, -5746,
    3103)), 3, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0409 : BasePool := (.node gPool3p63_pool63_part_0407
    gPool3p63_pool63_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0410 : BasePool := (.node gPool3p63_pool63_part_0406
    gPool3p63_pool63_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0411 : BasePool := (.node gPool3p63_pool63_part_0403
    gPool3p63_pool63_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0412 : BasePool := (.node gPool3p63_pool63_part_0396
    gPool3p63_pool63_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0413 : BasePool := (.leaf ⟨((-2805, 6516, -2088), (3060,
    3213, 5916), (6120, 1380, -3915)), 0, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0414 : BasePool := (.leaf ⟨((-4945, 2030, 5110), (2030,
    -5713,
    4234), (5110, 4234, 3263)), 2, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0415 : BasePool := (.node gPool3p63_pool63_part_0413
    gPool3p63_pool63_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0416 : BasePool := (.leaf ⟨((-5345, -4130, -3010), (2030,
    -5713,
    4234), (-4690, 2234, 5263)), 2, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0417 : BasePool := (.leaf ⟨((-2465, 6070, -3430), (986,
    3905, 6202),
    (6902, 1610, -2111)), 2, 3, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0418 : BasePool := (.node gPool3p63_pool63_part_0416
    gPool3p63_pool63_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0419 : BasePool := (.node gPool3p63_pool63_part_0415
    gPool3p63_pool63_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0420 : BasePool := (.leaf ⟨((-3521, -5110, -4022),
    (-4922,
    -895, 5446), (-4250, 5270, -2975)), 3, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0421 : BasePool := (.leaf ⟨((2465, -6554, 2378), (-170,
    2465,
    6970), (-6970, -2378, 671)), 3, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0422 : BasePool := (.node gPool3p63_pool63_part_0420
    gPool3p63_pool63_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0423 : BasePool := (.leaf ⟨((5423, -3886, -3190), (986,
    5423,
    -4930), (4930, 3190, 4495)), 1, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0424 : BasePool := (.leaf ⟨((5185, 4454, 2822), (170,
    -4097,
    6154),
    (5270, -4250, -2975)), 4, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0425 : BasePool := (.node gPool3p63_pool63_part_0423
    gPool3p63_pool63_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0426 : BasePool := (.node gPool3p63_pool63_part_0422
    gPool3p63_pool63_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0427 : BasePool := (.node gPool3p63_pool63_part_0419
    gPool3p63_pool63_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0428 : BasePool := (.leaf ⟨((-145, 1450, 7250),
    (6050, -4145, 950), (4250, 5950, -1105)), 3, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0429 : BasePool := (.leaf ⟨((5185, -670, -5230), (5270,
    895, 5110), (170, -7310, 1105)), 4, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0430 : BasePool := (.node gPool3p63_pool63_part_0428
    gPool3p63_pool63_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0431 : BasePool := (.leaf ⟨((-981, -7260, -1008), (5700,
    -1395, 4500), (-4608, -180, 5781)), 0, 2, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0432 : BasePool := (.leaf ⟨((-3425, 5230, 3950), (6550,
    2575,
    2270), (230, 4550, -5825)), 2, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0433 : BasePool := (.node gPool3p63_pool63_part_0431
    gPool3p63_pool63_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0434 : BasePool := (.node gPool3p63_pool63_part_0430
    gPool3p63_pool63_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0435 : BasePool := (.leaf ⟨((-145, -1450, -7250),
    (-6050, -4145, 950), (-4250, 5950, -1105)), 2, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0436 : BasePool := (.leaf ⟨((5215, 4970, 1670),
    (-4130, 5345, -3010), (-3230, 1190, 6545)), 4, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0437 : BasePool := (.node gPool3p63_pool63_part_0435
    gPool3p63_pool63_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0438 : BasePool := (.leaf ⟨((765, -6120,
    4080), (-7272, -1245, -504), (1104, -3960, -6147)), 0, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0439 : BasePool := (.leaf ⟨((6545, -2890,
    -1870), (-3410, -4895, -4370), (470, 4730, -5665)), 1, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0440 : BasePool := (.node gPool3p63_pool63_part_0438
    gPool3p63_pool63_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0441 : BasePool := (.node gPool3p63_pool63_part_0437
    gPool3p63_pool63_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0442 : BasePool := (.node gPool3p63_pool63_part_0434
    gPool3p63_pool63_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0443 : BasePool := (.node gPool3p63_pool63_part_0427
    gPool3p63_pool63_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0444 : BasePool := (.node gPool3p63_pool63_part_0412
    gPool3p63_pool63_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0445 : BasePool := (.leaf ⟨((-6145, 2470, 3290), (3470,
    -65,
    6530), (2210, 6970, -1105)), 3, 0, 9,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0446 : BasePool := (.leaf ⟨((-1077, -3780, -6264), (7236,
    -1485, -348), (-1080, -6180, 3915)), 0, 3, 12,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0447 : BasePool := (.node gPool3p63_pool63_part_0445
    gPool3p63_pool63_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0448 : BasePool := (.leaf ⟨((1055, -5410, -4930), (-2402,
    -4961, 4930), (-6914, 898, -2465)), 1, 1,
    1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0449 : BasePool := (.leaf ⟨((6719, -2158, 2210), (2210,
    7055, 170), (-2158, 506, 7055)), 1, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0450 : BasePool := (.node gPool3p63_pool63_part_0448
    gPool3p63_pool63_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0451 : BasePool := (.node gPool3p63_pool63_part_0447
    gPool3p63_pool63_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0452 : BasePool := (.leaf ⟨((1025, -5950, -4270), (-658,
    -4369, 5930), (-7294, -442, -1135)), 1, 1,
    2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0453 : BasePool := (.leaf ⟨((2609, 6662, -1870), (-890,
    2305, 6970), (6862, -2234, 1615)), 1, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0454 : BasePool := (.node gPool3p63_pool63_part_0452
    gPool3p63_pool63_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0455 : BasePool := (.leaf ⟨((1937, -1534, -6970), (2834,
    -6463, 2210), (-6550, -3250, -1105)), 1, 1, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0456 : BasePool := (.leaf ⟨((1855, -4010, -5930), (682,
    -5999, 4270), (-7126, -1618, -1135)), 1, 1, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0457 : BasePool := (.node gPool3p63_pool63_part_0455
    gPool3p63_pool63_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0458 : BasePool := (.node gPool3p63_pool63_part_0454
    gPool3p63_pool63_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0459 : BasePool := (.node gPool3p63_pool63_part_0451
    gPool3p63_pool63_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0460 : BasePool := (.leaf ⟨((-2479, 2078, 6650), (-6370,
    -3535, -1270), (2822, -6154,
    2975)), 1, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0461 : BasePool := (.leaf ⟨((-4097, 4654, 4030), (5746,
    1153, 4510), (2210, 5630, -4255)),
    1, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0462 : BasePool := (.node gPool3p63_pool63_part_0460
    gPool3p63_pool63_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0463 : BasePool := (.leaf ⟨((-143, -4970, -5474), (6790,
    -2255, 1870), (-2926, -4990,
    4607)), 1, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0464 : BasePool := (.leaf ⟨((-1951, 2210, 6782), (-782,
    -7055, 2074), (7090, -170, 2095)),
    1, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0465 : BasePool := (.node gPool3p63_pool63_part_0463
    gPool3p63_pool63_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0466 : BasePool := (.node gPool3p63_pool63_part_0462
    gPool3p63_pool63_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0467 : BasePool := (.leaf ⟨((1615, 1870, 6970), (4066,
    5665,
    -2462), (-5962, 4370,
    209)), 1, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0468 : BasePool := (.leaf ⟨((527, -5410, -5014), (7310,
    1055, -370), (986, -4930, 5423)),
    1, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0469 : BasePool := (.node gPool3p63_pool63_part_0467
    gPool3p63_pool63_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0470 : BasePool := (.leaf ⟨((3521, 4250, 4922), (-4022,
    -2975, 5446), (5110, -5270, 895)),
    1, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0471 : BasePool := (.leaf ⟨((2527, 6490, -2486), (3850,
    895,
    6250), (5786, -3430, -3073)), 1, 3, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0472 : BasePool := (.node gPool3p63_pool63_part_0470
    gPool3p63_pool63_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0473 : BasePool := (.node gPool3p63_pool63_part_0469
    gPool3p63_pool63_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0474 : BasePool := (.node gPool3p63_pool63_part_0466
    gPool3p63_pool63_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0475 : BasePool := (.node gPool3p63_pool63_part_0459
    gPool3p63_pool63_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0476 : BasePool := (.leaf ⟨((-769, 3890, 6242), (-5458,
    3905, -3106),
    (-4930, -4930, 2465)), 1, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0477 : BasePool := (.leaf ⟨((-3377, -6230, -2114),
    (-3430,
    3695, -5410),
    (5614, -1490, -4577)), 1, 3, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0478 : BasePool := (.node gPool3p63_pool63_part_0476
    gPool3p63_pool63_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0479 : BasePool := (.leaf ⟨((5423, -2890, -4114), (-3190,
    -6655,
    470), (-3886, 1430, -6127)), 1, 3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0480 : BasePool := (.leaf ⟨((1105, 6370, -3590), (2414,
    -3745,
    -5902), (-6902, -290, -2639)), 1, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0481 : BasePool := (.node gPool3p63_pool63_part_0479
    gPool3p63_pool63_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0482 : BasePool := (.node gPool3p63_pool63_part_0478
    gPool3p63_pool63_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0483 : BasePool := (.leaf ⟨((-911, -6998, 2210),
    (-1430, -2015, -6970), (7198, -1286, -1105)), 2, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0484 : BasePool := (.leaf ⟨((2927, 6686, -1190),
    (6286, -2177, 3230), (2570, -2290, -6545)), 2, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0485 : BasePool := (.node gPool3p63_pool63_part_0483
    gPool3p63_pool63_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0486 : BasePool := (.leaf ⟨((-2639, -6902,
    290), (-3590, 1105, -6370), (5902, -2414, -3745)), 2, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0487 : BasePool := (.leaf ⟨((5137, -5234, 950),
    (-2434, -3487, -6050), (4730, 3890, -4145)), 2, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0488 : BasePool := (.node gPool3p63_pool63_part_0486
    gPool3p63_pool63_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0489 : BasePool := (.node gPool3p63_pool63_part_0485
    gPool3p63_pool63_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0490 : BasePool := (.node gPool3p63_pool63_part_0482
    gPool3p63_pool63_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0491 : BasePool := (.leaf ⟨((2465, -4930, 4930), (6242,
    -769, -3890), (3106, 5458, 3905)), 2, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0492 : BasePool := (.leaf ⟨((-545,
    7090, 2030), (-7022, -1121, 2030), (2254, -1778, 6815)), 2, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0493 : BasePool := (.node gPool3p63_pool63_part_0491
    gPool3p63_pool63_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0494 : BasePool := (.leaf ⟨((5423,
    -2686, -4250), (4814, 4577, 3250), (1450, -5150, 5105)), 2, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0495 : BasePool := (.leaf ⟨((-5729, 1078,
    4550), (-1190, -7295, 230), (4522, -554, 5825)), 2, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0496 : BasePool := (.node gPool3p63_pool63_part_0494
    gPool3p63_pool63_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0497 : BasePool := (.node gPool3p63_pool63_part_0493
    gPool3p63_pool63_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0498 : BasePool := (.leaf ⟨((4097, 5846, 1930), (6154,
    -3953, -1090), (170, 2210, -7055)), 2, 1, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0499 : BasePool := (.leaf ⟨((2465, -3130, -6230), (-6902,
    -161, -2650), (986, 6698, -2975)), 2, 1, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0500 : BasePool := (.node gPool3p63_pool63_part_0498
    gPool3p63_pool63_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0501 : BasePool := (.leaf ⟨((-4079, 2410, 5678), (5878,
    -545, 4454), (1870, 6970, -1615)), 2, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0502 : BasePool := (.leaf ⟨((5615, -4030, -2630), (-4786,
    -4255, -3698), (502, 4510, -5839)), 2, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0503 : BasePool := (.node gPool3p63_pool63_part_0501
    gPool3p63_pool63_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0504 : BasePool := (.node gPool3p63_pool63_part_0500
    gPool3p63_pool63_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0505 : BasePool := (.node gPool3p63_pool63_part_0497
    gPool3p63_pool63_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0506 : BasePool := (.node gPool3p63_pool63_part_0490
    gPool3p63_pool63_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0507 : BasePool := (.node gPool3p63_pool63_part_0475
    gPool3p63_pool63_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0508 : BasePool := (.node gPool3p63_pool63_part_0444
    gPool3p63_pool63_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0509 : BasePool := (.node gPool3p63_pool63_part_0381
    gPool3p63_pool63_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p63_pool63_part_0510 : BasePool := (.node gPool3p63_pool63_part_0254
    gPool3p63_pool63_part_0509)

/-- Generated certificate root. -/
noncomputable def pool63 : BasePool := gPool3p63_pool63_part_0510

theorem pool63_ok : poolValid 17 29 dirs17 dirs29 pool63 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
