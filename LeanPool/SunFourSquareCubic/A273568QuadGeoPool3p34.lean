/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p34 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool34` for the quad geo pool3p34 case. -/
noncomputable abbrev gPool3p34_pool34_part_0000 : BasePool := (.leaf ⟨((-5279, -4922, -1610), (1610,
    -3745, 6170), (-4922, 4054, 3745)), 1, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0001 : BasePool := (.leaf ⟨((-3295, -6610, -370), (782,
    -799,
    7310), (-6574, 3218, 1055)), 1, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0002 : BasePool := (.node gPool3p34_pool34_part_0000
    gPool3p34_pool34_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0003 : BasePool := (.leaf ⟨((-5825, -3950, -2270),
    (-3502,
    6239, -1870), (2914, -398, -6785)), 1, 1, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0004 : BasePool := (.leaf ⟨((-3281, 4642, -4730), (1870,
    -4415, -5630), (-6358, -3694, 785)), 1, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0005 : BasePool := (.node gPool3p34_pool34_part_0003
    gPool3p34_pool34_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0006 : BasePool := (.node gPool3p34_pool34_part_0002
    gPool3p34_pool34_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0007 : BasePool := (.leaf ⟨((-6239, -2210,
    3298), (-2, 6145, 4114), (-3970, 3470, -5185)), 1, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0008 : BasePool := (.leaf ⟨((895, -5270, 5110),
    (-5446, 2975, 4022), (-4922, -4250, -3521)), 1, 2, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0009 : BasePool := (.node gPool3p34_pool34_part_0007
    gPool3p34_pool34_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0010 : BasePool := (.leaf ⟨((-4607, 4930,
    -3026), (-5710, -4495, 1370), (-926, 3190, 6607)), 1, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0011 : BasePool := (.leaf ⟨((-5215, -5230, -370),
    (2114, -2575, 6602), (-4798, 4550, 3311)), 1, 2, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0012 : BasePool := (.node gPool3p34_pool34_part_0010
    gPool3p34_pool34_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0013 : BasePool := (.node gPool3p34_pool34_part_0009
    gPool3p34_pool34_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0014 : BasePool := (.node gPool3p34_pool34_part_0006
    gPool3p34_pool34_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0015 : BasePool := (.leaf ⟨((-5567, -3170, 3694), (2270,
    -6655, -2290), (4306, -590, 5983)), 1, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0016 : BasePool := (.leaf ⟨((5615, 2630, -4030), (-4454,
    5185, -2822), (1822, 4570, 5521)), 1, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0017 : BasePool := (.node gPool3p34_pool34_part_0015
    gPool3p34_pool34_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0018 : BasePool := (.leaf ⟨((145, -5510, 4930), (-6998,
    1489, 1870), (-2386, -4702, -5185)), 1, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0019 : BasePool := (.leaf ⟨((2543, 3026, -6250), (4226,
    4607, 3950), (5510, -4930, -145)), 1, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0020 : BasePool := (.node gPool3p34_pool34_part_0018
    gPool3p34_pool34_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0021 : BasePool := (.node gPool3p34_pool34_part_0017
    gPool3p34_pool34_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0022 : BasePool := (.leaf ⟨((-5423, -986, 4930), (-4486,
    4223, -4090), (-2270, -5990, -3695)), 1, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0023 : BasePool := (.leaf ⟨((-3487, -2434, 6050), (-5234,
    5137, -950), (-3890, -4730, -4145)), 1, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0024 : BasePool := (.node gPool3p34_pool34_part_0022
    gPool3p34_pool34_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0025 : BasePool := (.leaf ⟨((-5215, -5230, -370), (5198,
    -5089, -1330), (686, -1198, 7265)), 1, 4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0026 : BasePool := (.leaf ⟨((-2785, 530, 6830), (-6302,
    -3089, -2330), (2686, -6698, 1615)), 1, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0027 : BasePool := (.node gPool3p34_pool34_part_0025
    gPool3p34_pool34_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0028 : BasePool := (.node gPool3p34_pool34_part_0024
    gPool3p34_pool34_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0029 : BasePool := (.node gPool3p34_pool34_part_0021
    gPool3p34_pool34_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0030 : BasePool := (.node gPool3p34_pool34_part_0014
    gPool3p34_pool34_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0031 : BasePool := (.leaf ⟨((-3695, -5990, -2270),
    (-5878,
    2129, 3950), (-2546, 3778,
    -5825)), 1, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0032 : BasePool := (.leaf ⟨((-3311, 4798, -4550), (-370,
    -5215, -5230), (-6602, -2114,
    2575)), 1, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0033 : BasePool := (.node gPool3p34_pool34_part_0031
    gPool3p34_pool34_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0034 : BasePool := (.leaf ⟨((-559, -7138, 1850), (-5630,
    -785, -4730), (4762,
    -1766, -5375)), 1, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0035 : BasePool := (.leaf ⟨((-1393, 1274, -7150), (3926,
    6257, 350), (6110, -3730,
    -1855)), 1, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0036 : BasePool := (.node gPool3p34_pool34_part_0034
    gPool3p34_pool34_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0037 : BasePool := (.node gPool3p34_pool34_part_0033
    gPool3p34_pool34_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0038 : BasePool := (.leaf ⟨((4145, -5410, 2870), (3058,
    4831, 4690),
    (-5306, -1442, 4945)), 1, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0039 : BasePool := (.leaf ⟨((6785, -1198, -2686), (-2270,
    2161, -6698),
    (1870, 6970, 1615)), 1, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0040 : BasePool := (.node gPool3p34_pool34_part_0038
    gPool3p34_pool34_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0041 : BasePool := (.leaf ⟨((4145, -5950, -1450), (5410,
    2737, 4234),
    (-2870, -3434, 5887)), 1, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0042 : BasePool := (.leaf ⟨((-4655, 5746, 22), (1330,
    1105,
    -7190), (-5590,
    -4522, -1729)), 1, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0043 : BasePool := (.node gPool3p34_pool34_part_0041
    gPool3p34_pool34_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0044 : BasePool := (.node gPool3p34_pool34_part_0040
    gPool3p34_pool34_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0045 : BasePool := (.node gPool3p34_pool34_part_0037
    gPool3p34_pool34_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0046 : BasePool := (.leaf ⟨((3425, -4114, 5102), (5230,
    5185, 670), (-3950, 3298, 5311)), 1, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0047 : BasePool := (.leaf ⟨((-2255, 6970, -1010), (4310,
    527,
    -5986), (-5570, -2414, -4223)), 1, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0048 : BasePool := (.node gPool3p34_pool34_part_0046
    gPool3p34_pool34_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0049 : BasePool := (.leaf ⟨((625, 7174, -1682), (5270,
    -1615, -4930), (-5150, -782, -5249)), 1, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0050 : BasePool := (.leaf ⟨((385, -7238, -1466), (470,
    -1441,
    7238), (-7370, -470, 385)), 1, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0051 : BasePool := (.node gPool3p34_pool34_part_0049
    gPool3p34_pool34_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0052 : BasePool := (.node gPool3p34_pool34_part_0048
    gPool3p34_pool34_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0053 : BasePool := (.leaf ⟨((-335, 6034, -4262),
    (-3970, -3745, -4990), (-6230, 2062, 3409)), 1, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0054 : BasePool := (.leaf ⟨((7265, 842, 1094), (-1370,
    5119, 5158), (-170, -5270, 5185)), 1, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0055 : BasePool := (.node gPool3p34_pool34_part_0053
    gPool3p34_pool34_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0056 : BasePool := (.leaf ⟨((-895, -7282, 926), (7310,
    -799, 782), (-670, 1010, 7295)), 1, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0057 : BasePool := (.leaf ⟨((-5455, -3130, 3890), (3590,
    -6463,
    -166), (3470, 1766, 6287)), 1, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0058 : BasePool := (.node gPool3p34_pool34_part_0056
    gPool3p34_pool34_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0059 : BasePool := (.node gPool3p34_pool34_part_0055
    gPool3p34_pool34_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0060 : BasePool := (.node gPool3p34_pool34_part_0052
    gPool3p34_pool34_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0061 : BasePool := (.node gPool3p34_pool34_part_0045
    gPool3p34_pool34_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0062 : BasePool := (.node gPool3p34_pool34_part_0030
    gPool3p34_pool34_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0063 : BasePool := (.leaf ⟨((65, 3470, -6530), (-7058,
    -1919, -1090), (-2206, 6242, 3295)), 2, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0064 : BasePool := (.leaf ⟨((-1679, 7078, -1330), (-6490,
    -895, 3430), (3122, 1946, 6415)), 2, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0065 : BasePool := (.node gPool3p34_pool34_part_0063
    gPool3p34_pool34_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0066 : BasePool := (.leaf ⟨((-4097, 6154, 170), (-1654,
    -1297, 7090), (5930, 3890, 2095)), 2, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0067 : BasePool := (.leaf ⟨((4321, -5522, -2350), (-4930,
    -1615, -5270), (3422, 4646, -4625)), 2, 1, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0068 : BasePool := (.node gPool3p34_pool34_part_0066
    gPool3p34_pool34_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0069 : BasePool := (.node gPool3p34_pool34_part_0065
    gPool3p34_pool34_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0070 : BasePool := (.leaf ⟨((-4801, -5518, 1090), (-5570,
    4465, -1930), (782, -2074, -7055)), 2, 1, 14,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0071 : BasePool := (.leaf ⟨((-2815, -5770, 3670), (-6442,
    3569, 670), (-2294, -2942, -6385)), 2, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0072 : BasePool := (.node gPool3p34_pool34_part_0070
    gPool3p34_pool34_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0073 : BasePool := (.leaf ⟨((545, 6110, -4130), (6238,
    -2591, -3010), (-3934, -3262, -5345)), 2, 1, 15,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0074 : BasePool := (.leaf ⟨((5345, 4970, -1190), (-4886,
    4465, -3298), (-1498, 3170, 6511)), 2, 2, 1,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0075 : BasePool := (.node gPool3p34_pool34_part_0073
    gPool3p34_pool34_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0076 : BasePool := (.node gPool3p34_pool34_part_0072
    gPool3p34_pool34_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0077 : BasePool := (.node gPool3p34_pool34_part_0069
    gPool3p34_pool34_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0078 : BasePool := (.leaf ⟨((4495, 4930, -3190), (-5234,
    5185, 638), (2662, 1870,
    6641)), 2, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0079 : BasePool := (.leaf ⟨((-7135, -1870, -530), (974,
    -5185, 5182), (-1682, 4930, 5249)),
    2, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0080 : BasePool := (.node gPool3p34_pool34_part_0078
    gPool3p34_pool34_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0081 : BasePool := (.leaf ⟨((-3953, -2210, 5846), (-1090,
    7055, 1930), (-6154, 170, -4097)),
    2, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0082 : BasePool := (.leaf ⟨((-719, -170, 7358), (-5258,
    5185, -394), (-5150, -5270, -625)), 2, 2,
    3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0083 : BasePool := (.node gPool3p34_pool34_part_0081
    gPool3p34_pool34_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0084 : BasePool := (.node gPool3p34_pool34_part_0080
    gPool3p34_pool34_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0085 : BasePool := (.leaf ⟨((-3295, 6530, 1090), (2206,
    -65,
    7058), (6242, 3470, -1919)),
    2, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0086 : BasePool := (.leaf ⟨((-6815, -2030, 2030), (1666,
    -7055, -1462), (2338, -890, 6959)), 2, 2,
    7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0087 : BasePool := (.node gPool3p34_pool34_part_0085
    gPool3p34_pool34_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0088 : BasePool := (.leaf ⟨((5215, 4570, 2570), (-4406,
    1855, 5642), (2842, -5510, 4031)), 2, 2,
    7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0089 : BasePool := (.leaf ⟨((-959, -5510, 4838), (-3962,
    4495, 4334), (-6170, -2030, -3535)), 2, 2, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0090 : BasePool := (.node gPool3p34_pool34_part_0088
    gPool3p34_pool34_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0091 : BasePool := (.node gPool3p34_pool34_part_0087
    gPool3p34_pool34_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0092 : BasePool := (.node gPool3p34_pool34_part_0084
    gPool3p34_pool34_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0093 : BasePool := (.node gPool3p34_pool34_part_0077
    gPool3p34_pool34_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0094 : BasePool := (.leaf ⟨((5615, 4130, 2470), (-1646,
    5215, -4978), (-4522,
    3230, 4879)), 2, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0095 : BasePool := (.leaf ⟨((-3247, 5270, -4046), (-1610,
    3745, 6170), (6446, 3590,
    -497)), 2, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0096 : BasePool := (.node gPool3p34_pool34_part_0094
    gPool3p34_pool34_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0097 : BasePool := (.leaf ⟨((-6385, -670, 3670), (3026,
    -5185, 4318), (2182, 5230,
    4751)), 2, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0098 : BasePool := (.leaf ⟨((-4607, 4990, -2926), (-1870,
    2255, 6790), (5474, 4970,
    -143)), 2, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0099 : BasePool := (.node gPool3p34_pool34_part_0097
    gPool3p34_pool34_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0100 : BasePool := (.node gPool3p34_pool34_part_0096
    gPool3p34_pool34_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0101 : BasePool := (.leaf ⟨((-5185, -4570, -2630), (5066,
    -3295, -4262),
    (1462, -4790, 5441)), 2, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0102 : BasePool := (.leaf ⟨((-1265, 5830, 4370), (-7274,
    -1265, -418), (418,
    -4370, 5951)), 2, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0103 : BasePool := (.node gPool3p34_pool34_part_0101
    gPool3p34_pool34_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0104 : BasePool := (.leaf ⟨((-497, -3590, 6446), (6170,
    -3745, -1610), (4046,
    5270, 3247)), 2, 3, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0105 : BasePool := (.leaf ⟨((4751, -5230, 2182), (4318,
    5185, 3026), (-3670, -670,
    6385)), 2, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0106 : BasePool := (.node gPool3p34_pool34_part_0104
    gPool3p34_pool34_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0107 : BasePool := (.node gPool3p34_pool34_part_0103
    gPool3p34_pool34_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0108 : BasePool := (.node gPool3p34_pool34_part_0100
    gPool3p34_pool34_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0109 : BasePool := (.leaf ⟨((-7183, -1450, 994), (1610,
    -7105,
    1270), (706, 1450, 7217)), 2, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0110 : BasePool := (.leaf ⟨((6305, 1430, -3590), (134,
    6785,
    2938),
    (3862, -2570, 5759)), 2, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0111 : BasePool := (.node gPool3p34_pool34_part_0109
    gPool3p34_pool34_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0112 : BasePool := (.leaf ⟨((2465, -4930, 4930), (6386,
    3695, 502),
    (-2798, 4090, 5489)), 2, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0113 : BasePool := (.leaf ⟨((5423, 4250, 2686), (3190,
    145,
    -6670), (-3886,
    6050, -1727)), 2, 3, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0114 : BasePool := (.node gPool3p34_pool34_part_0112
    gPool3p34_pool34_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0115 : BasePool := (.node gPool3p34_pool34_part_0111
    gPool3p34_pool34_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0116 : BasePool := (.leaf ⟨((-3281, -4730, -4642), (6358,
    -785,
    -3694), (1870, -5630, 4415)), 2, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0117 : BasePool := (.leaf ⟨((2975, -5950, -3230), (6082,
    799, 4130),
    (-2974, -4318, 5215)), 2, 4, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0118 : BasePool := (.node gPool3p34_pool34_part_0116
    gPool3p34_pool34_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0119 : BasePool := (.leaf ⟨((-6415, -1330, 3430), (3122,
    1679,
    6490), (-1946, 7078, -895)), 2, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0120 : BasePool := (.leaf ⟨((3745, -1610, 6170), (4922,
    5279, -1610),
    (-4054, 4922, 3745)), 2, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0121 : BasePool := (.node gPool3p34_pool34_part_0119
    gPool3p34_pool34_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0122 : BasePool := (.node gPool3p34_pool34_part_0118
    gPool3p34_pool34_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0123 : BasePool := (.node gPool3p34_pool34_part_0115
    gPool3p34_pool34_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0124 : BasePool := (.node gPool3p34_pool34_part_0108
    gPool3p34_pool34_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0125 : BasePool := (.node gPool3p34_pool34_part_0093
    gPool3p34_pool34_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0126 : BasePool := (.node gPool3p34_pool34_part_0062
    gPool3p34_pool34_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0127 : BasePool := (.leaf ⟨((2767, 6694, 1490), (1094,
    -2017, 7030), (6770, -2410, -1745)), 2, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0128 : BasePool := (.leaf ⟨((-2785, 5930, 3430), (5782,
    49,
    4610), (3674, 4418, -4655)), 2, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0129 : BasePool := (.node gPool3p34_pool34_part_0127
    gPool3p34_pool34_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0130 : BasePool := (.leaf ⟨((3569, -6442, 670), (-5770,
    -2815, 3670), (-2942, -2294, -6385)), 2, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0131 : BasePool := (.leaf ⟨((3103, -6554, -1450), (-5146,
    -1297, -5150), (4310, 3170, -5105)), 2, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0132 : BasePool := (.node gPool3p34_pool34_part_0130
    gPool3p34_pool34_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0133 : BasePool := (.node gPool3p34_pool34_part_0129
    gPool3p34_pool34_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0134 : BasePool := (.leaf ⟨((-5425, -2650, 4270), (5018,
    -3199, 4390), (274, 6118, 4145)), 2, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0135 : BasePool := (.leaf ⟨((-527, 5986, 4310), (-2414,
    -4223, 5570), (6970, -1010, 2255)), 2, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0136 : BasePool := (.node gPool3p34_pool34_part_0134
    gPool3p34_pool34_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0137 : BasePool := (.leaf ⟨((6001, 2182, -3730), (-4250,
    1825, -5770), (-782, 6826, 2735)), 2, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0138 : BasePool := (.leaf ⟨((145, 5542, -4894), (3190,
    4369,
    5042), (6670, -2210, -2305)), 2, 5, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0139 : BasePool := (.node gPool3p34_pool34_part_0137
    gPool3p34_pool34_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0140 : BasePool := (.node gPool3p34_pool34_part_0136
    gPool3p34_pool34_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0141 : BasePool := (.node gPool3p34_pool34_part_0133
    gPool3p34_pool34_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0142 : BasePool := (.leaf ⟨((-1105, -6970, -2210), (-950,
    2353, -6946), (7250, -754, -1247)), 2, 5,
    5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0143 : BasePool := (.leaf ⟨((6655, 2182, -2374), (-3190,
    5249, -4118), (470, 4730, 5665)), 2, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0144 : BasePool := (.node gPool3p34_pool34_part_0142
    gPool3p34_pool34_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0145 : BasePool := (.leaf ⟨((-6895, -2650, -350), (2330,
    -6433, 2806), (-1310, 2506, 6833)), 2, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0146 : BasePool := (.leaf ⟨((7295, 530, 1090), (-1090,
    5777,
    4486), (-530, -4586, 5777)), 2, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0147 : BasePool := (.node gPool3p34_pool34_part_0145
    gPool3p34_pool34_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0148 : BasePool := (.node gPool3p34_pool34_part_0144
    gPool3p34_pool34_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0149 : BasePool := (.leaf ⟨((-4945, 5306, -1442), (-2870,
    -4145, -5410), (-4690, -3058, 4831)), 2, 5, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0150 : BasePool := (.leaf ⟨((-1105, 7310, -170), (3250,
    337,
    -6634), (-6550, -1066, -3263)), 2, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0151 : BasePool := (.node gPool3p34_pool34_part_0149
    gPool3p34_pool34_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0152 : BasePool := (.leaf ⟨((-5185, 974, 5182), (-1870,
    -7135, -530), (4930, -1682, 5249)), 2, 5, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0153 : BasePool := (.leaf ⟨((2815, -6818, -526), (6530,
    2849, -1982), (2030, 290, 7105)), 2, 6, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0154 : BasePool := (.node gPool3p34_pool34_part_0152
    gPool3p34_pool34_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0155 : BasePool := (.node gPool3p34_pool34_part_0151
    gPool3p34_pool34_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0156 : BasePool := (.node gPool3p34_pool34_part_0148
    gPool3p34_pool34_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0157 : BasePool := (.node gPool3p34_pool34_part_0141
    gPool3p34_pool34_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0158 : BasePool := (.leaf ⟨((3775, 6334, -562), (-3730,
    2735, 5770), (5150, -2662,
    4591)), 2, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0159 : BasePool := (.leaf ⟨((-7295, 406, 1142), (70,
    -6815,
    2870), (1210, 2842, 6719)), 2,
    6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0160 : BasePool := (.node gPool3p34_pool34_part_0158
    gPool3p34_pool34_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0161 : BasePool := (.leaf ⟨((5105, -5350, -50), (1930,
    1777,
    6914), (-4990, -4786, 2623)), 2,
    6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0162 : BasePool := (.leaf ⟨((5185, 4318, 3026), (-5230,
    4751, 2182), (-670, -3670, 6385)), 2, 6, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0163 : BasePool := (.node gPool3p34_pool34_part_0161
    gPool3p34_pool34_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0164 : BasePool := (.node gPool3p34_pool34_part_0160
    gPool3p34_pool34_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0165 : BasePool := (.leaf ⟨((6895, 1910, 1870), (1078,
    -6721, 2890), (2446, -2422, -6545)),
    3, 1, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0166 : BasePool := (.leaf ⟨((-5759, -3862, -2570),
    (-3590,
    6305, -1430), (2938, 134, -6785)), 3, 1,
    5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0167 : BasePool := (.node gPool3p34_pool34_part_0165
    gPool3p34_pool34_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0168 : BasePool := (.leaf ⟨((-2735, -3730, 5770), (-782,
    -6001, -4250), (6826, -2182, 1825)), 3,
    1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0169 : BasePool := (.leaf ⟨((-2465, 6230, 3130), (6902,
    1711, 2030), (986, 3598, -6385)), 3, 1, 17,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0170 : BasePool := (.node gPool3p34_pool34_part_0168
    gPool3p34_pool34_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0171 : BasePool := (.node gPool3p34_pool34_part_0167
    gPool3p34_pool34_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0172 : BasePool := (.node gPool3p34_pool34_part_0164
    gPool3p34_pool34_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0173 : BasePool := (.leaf ⟨((-5215, -4130, 3230), (-1646,
    5615, 4522), (-4978, 2470,
    -4879)), 3, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0174 : BasePool := (.leaf ⟨((5249, 4930, 1682), (5182,
    -5185, -974), (530, 1870, -7135)),
    3, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0175 : BasePool := (.node gPool3p34_pool34_part_0173
    gPool3p34_pool34_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0176 : BasePool := (.leaf ⟨((1025, 4270, -5950), (-7294,
    1135, -442), (658, 5930, 4369)),
    3, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0177 : BasePool := (.leaf ⟨((2735, -3470, 5930), (6446,
    3505, -922), (-2378, 5510, 4321)), 3, 2,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0178 : BasePool := (.node gPool3p34_pool34_part_0176
    gPool3p34_pool34_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0179 : BasePool := (.node gPool3p34_pool34_part_0175
    gPool3p34_pool34_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0180 : BasePool := (.leaf ⟨((143, 6790, -2926), (-4970,
    2255, 4990), (5474, 1870, 4607)),
    3, 2, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0181 : BasePool := (.leaf ⟨((-5249, -2410, 4618), (4118,
    2095, 5774), (-3190, 6670, -145)), 3, 2,
    12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0182 : BasePool := (.node gPool3p34_pool34_part_0180
    gPool3p34_pool34_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0183 : BasePool := (.leaf ⟨((4369, -5950, 442), (-658,
    -1025, -7294), (5930, 4270, -1135)), 3,
    2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0184 : BasePool := (.leaf ⟨((-6001, -4250, 782), (2182,
    -1825, 6826), (-3730, 5770, 2735)), 3, 2, 13,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0185 : BasePool := (.node gPool3p34_pool34_part_0183
    gPool3p34_pool34_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0186 : BasePool := (.node gPool3p34_pool34_part_0182
    gPool3p34_pool34_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0187 : BasePool := (.node gPool3p34_pool34_part_0179
    gPool3p34_pool34_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0188 : BasePool := (.node gPool3p34_pool34_part_0172
    gPool3p34_pool34_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0189 : BasePool := (.node gPool3p34_pool34_part_0157
    gPool3p34_pool34_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0190 : BasePool := (.leaf ⟨((-2273, 1310, -6914), (-6610,
    2095,
    2570), (2414, 6970, 527)), 3, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0191 : BasePool := (.leaf ⟨((-4961, -4930, -2402), (-898,
    -2465, 6914),
    (-5410, 4930, 1055)), 3, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0192 : BasePool := (.node gPool3p34_pool34_part_0190
    gPool3p34_pool34_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0193 : BasePool := (.leaf ⟨((2801, -6650, -1618), (-3382,
    175, -6574),
    (5950, 3230, -2975)), 3, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0194 : BasePool := (.leaf ⟨((6463, 3590, 166), (-3130,
    5455,
    3890), (1766,
    -3470, 6287)), 3, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0195 : BasePool := (.node gPool3p34_pool34_part_0193
    gPool3p34_pool34_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0196 : BasePool := (.node gPool3p34_pool34_part_0192
    gPool3p34_pool34_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0197 : BasePool := (.leaf ⟨((-2927, 4790, -4814), (3670,
    -3295,
    -5510), (-5714, -4570, -1073)), 3, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0198 : BasePool := (.leaf ⟨((-2095, -5570, -4390), (-446,
    -4465,
    5878), (-7078, 1930, 929)), 3, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0199 : BasePool := (.node gPool3p34_pool34_part_0197
    gPool3p34_pool34_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0200 : BasePool := (.leaf ⟨((4801, 782, -5570), (-1090,
    -7055,
    -1930), (-5518, 2074, -4465)), 3, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0201 : BasePool := (.leaf ⟨((-6239, -3298, -2210),
    (-3970,
    5185,
    3470), (2, 4114, -6145)), 3, 4, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0202 : BasePool := (.node gPool3p34_pool34_part_0200
    gPool3p34_pool34_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0203 : BasePool := (.node gPool3p34_pool34_part_0199
    gPool3p34_pool34_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0204 : BasePool := (.node gPool3p34_pool34_part_0196
    gPool3p34_pool34_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0205 : BasePool := (.leaf ⟨((-2207, 6326, 3130),
    (-2774, -3793, 5710), (6490, 530, 3505)), 3, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0206 : BasePool := (.leaf ⟨((5537, 4234, -2470), (3034,
    -5887, -3290), (-3850, 1450, -6145)), 3, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0207 : BasePool := (.node gPool3p34_pool34_part_0205
    gPool3p34_pool34_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0208 : BasePool := (.leaf ⟨((49, 4418, -5930), (4610,
    -4655, -3430), (-5782, -3674, -2785)), 3, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0209 : BasePool := (.leaf ⟨((1073, -4814, 5510), (-5714,
    2927, 3670), (-4570, -4790, -3295)), 3, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0210 : BasePool := (.node gPool3p34_pool34_part_0208
    gPool3p34_pool34_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0211 : BasePool := (.node gPool3p34_pool34_part_0207
    gPool3p34_pool34_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0212 : BasePool := (.leaf ⟨((-4495, 5770,
    -1090), (3190, 1247, -6554), (-4930, -4454, -3247)), 3, 5, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0213 : BasePool := (.leaf ⟨((6545, 3142,
    1406), (-1190, -769, 7258), (3230, -6650, -175)), 3, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0214 : BasePool := (.node gPool3p34_pool34_part_0212
    gPool3p34_pool34_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0215 : BasePool := (.leaf ⟨((4495, 2330,
    -5390), (-5510, -673, -4886), (-2030, 6986, 1327)), 3, 6, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0216 : BasePool := (.leaf ⟨((-2095, -1910,
    6830), (-4790, 5633, 106), (-5230, -4394, -2833)), 3, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0217 : BasePool := (.node gPool3p34_pool34_part_0215
    gPool3p34_pool34_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0218 : BasePool := (.node gPool3p34_pool34_part_0214
    gPool3p34_pool34_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0219 : BasePool := (.node gPool3p34_pool34_part_0211
    gPool3p34_pool34_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0220 : BasePool := (.node gPool3p34_pool34_part_0204
    gPool3p34_pool34_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0221 : BasePool := (.leaf ⟨((-4495, 5710, 1370), (-4930,
    -4607, 3026), (3190, 926, 6607)), 3, 6, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0222 : BasePool := (.leaf ⟨((-2465, 4046, -5678), (6670,
    -385, -3170), (-2030, -6178, -3521)), 3, 6, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0223 : BasePool := (.node gPool3p34_pool34_part_0221
    gPool3p34_pool34_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0224 : BasePool := (.leaf ⟨((545, 7090, 2030), (4130,
    1393,
    -5974), (-6110, 1574, -3857)), 3, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0225 : BasePool := (.leaf ⟨((3695, -5990, 2270), (4090,
    4223, 4486), (-4930, -986, 5423)), 3, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0226 : BasePool := (.node gPool3p34_pool34_part_0224
    gPool3p34_pool34_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0227 : BasePool := (.node gPool3p34_pool34_part_0223
    gPool3p34_pool34_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0228 : BasePool := (.leaf ⟨((2975, 5446, 4022), (5270,
    895,
    -5110), (-4250, 4922, -3521)), 3, 6,
    17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0229 : BasePool := (.leaf ⟨((2465, -6914, -898), (4930,
    1055, 5410), (-4930, -2402, 4961)), 3, 6, 18,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0230 : BasePool := (.node gPool3p34_pool34_part_0228
    gPool3p34_pool34_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0231 : BasePool := (.leaf ⟨((-4495, 2030, 5510), (-4930,
    2465, -4930), (-3190, -6670, -145)), 1, 0,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0232 : BasePool := (.leaf ⟨((1105, 5950, -4250), (-4250,
    -2975, -5270), (-5950, 3230, 2975)), 1, 0, 0,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0233 : BasePool := (.node gPool3p34_pool34_part_0231
    gPool3p34_pool34_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0234 : BasePool := (.node gPool3p34_pool34_part_0230
    gPool3p34_pool34_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0235 : BasePool := (.node gPool3p34_pool34_part_0227
    gPool3p34_pool34_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0236 : BasePool := (.leaf ⟨((2465, -4930, 4930), (6970,
    1615, -1870), (170, 5270,
    5185)), 2, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0237 : BasePool := (.leaf ⟨((-867, 0, 7344), (0, 7395,
    0),
    (-7344, 0, -867)), 0, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0238 : BasePool := (.node gPool3p34_pool34_part_0236
    gPool3p34_pool34_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0239 : BasePool := (.leaf ⟨((-4275, 4500, -4020), (-5700,
    -1395, 4500), (1980, 5700, 4275)), 0, 0, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0240 : BasePool := (.leaf ⟨((-6435, -1080, 3480), (-3480,
    3915, -5220), (-1080, -6180, -3915)), 0, 0, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0241 : BasePool := (.node gPool3p34_pool34_part_0239
    gPool3p34_pool34_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0242 : BasePool := (.node gPool3p34_pool34_part_0238
    gPool3p34_pool34_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0243 : BasePool := (.leaf ⟨((-3285, 6480, 1380), (-4080,
    -765, -6120), (-5220, -3480, 3915)),
    0, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0244 : BasePool := (.leaf ⟨((-1055, 5410, -4930), (4090,
    -3695, -4930), (-6070, -3430, -2465)), 2,
    0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0245 : BasePool := (.node gPool3p34_pool34_part_0243
    gPool3p34_pool34_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0246 : BasePool := (.leaf ⟨((-6239, 2210, 3298), (1870,
    7055, -1190), (-3502, -170, -6511)), 3,
    2, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0247 : BasePool := (.leaf ⟨((2465, 170, -6970), (2030,
    7055,
    890), (6670, -2210, 2305)), 1, 0, 2,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0248 : BasePool := (.node gPool3p34_pool34_part_0246
    gPool3p34_pool34_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0249 : BasePool := (.node gPool3p34_pool34_part_0245
    gPool3p34_pool34_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0250 : BasePool := (.node gPool3p34_pool34_part_0242
    gPool3p34_pool34_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0251 : BasePool := (.node gPool3p34_pool34_part_0235
    gPool3p34_pool34_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0252 : BasePool := (.node gPool3p34_pool34_part_0220
    gPool3p34_pool34_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0253 : BasePool := (.node gPool3p34_pool34_part_0189
    gPool3p34_pool34_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0254 : BasePool := (.node gPool3p34_pool34_part_0126
    gPool3p34_pool34_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0255 : BasePool := (.leaf ⟨((145, 4930, -5510),
    (-7030, -1615, -1630), (-2290, 5270, 4655)), 1, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0256 : BasePool := (.leaf ⟨((2095, -170, 7090), (6670,
    -2465, -2030), (2410, 6970, -545)), 1, 0, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0257 : BasePool := (.node gPool3p34_pool34_part_0255
    gPool3p34_pool34_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0258 : BasePool := (.leaf ⟨((175, -6650, 3230), (3230,
    2975, 5950), (-6650, 1270, 2975)), 2, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0259 : BasePool := (.leaf ⟨((335, 2270, 7030), (6230,
    3695,
    -1490), (-3970, 5990, -1745)), 2, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0260 : BasePool := (.node gPool3p34_pool34_part_0258
    gPool3p34_pool34_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0261 : BasePool := (.node gPool3p34_pool34_part_0257
    gPool3p34_pool34_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0262 : BasePool := (.leaf ⟨((-1135, 4730, -5570),
    (4270, -4145, -4390), (-5930, -3890, -2095)), 2, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0263 : BasePool := (.leaf ⟨((-3915, 6180, 1080),
    (-5916, -3213, -3060), (-2088, -2484, 6645)), 0, 1, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0264 : BasePool := (.node gPool3p34_pool34_part_0262
    gPool3p34_pool34_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0265 : BasePool := (.leaf ⟨((-6579, -180,
    3372), (3060, 2805, 6120), (-1428, 6840, -2421)), 0, 3, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0266 : BasePool := (.leaf ⟨((-7245, 396, -1428),
    (1260, 5397, -4896), (780, -5040, -5355)), 0, 6, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0267 : BasePool := (.node gPool3p34_pool34_part_0265
    gPool3p34_pool34_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0268 : BasePool := (.node gPool3p34_pool34_part_0264
    gPool3p34_pool34_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0269 : BasePool := (.node gPool3p34_pool34_part_0261
    gPool3p34_pool34_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0270 : BasePool := (.leaf ⟨((6335, -3430, 1670), (-3230,
    -6545, -1190), (2030, 290, -7105)), 1, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0271 : BasePool := (.leaf ⟨((3745, -290, 6370), (1610,
    -7105, -1270), (6170, 2030, -3535)), 1, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0272 : BasePool := (.node gPool3p34_pool34_part_0270
    gPool3p34_pool34_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0273 : BasePool := (.leaf ⟨((5215, -1670, -4970), (3230,
    6545, 1190), (4130, -3010, 5345)), 1, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0274 : BasePool := (.leaf ⟨((-3905, 4510, -4370), (1610,
    -4255, -5830), (-6070, -4030, 1265)), 1, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0275 : BasePool := (.node gPool3p34_pool34_part_0273
    gPool3p34_pool34_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0276 : BasePool := (.node gPool3p34_pool34_part_0272
    gPool3p34_pool34_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0277 : BasePool := (.leaf ⟨((2589, -2448, -6480), (4752,
    5661, -240), (5040, -4080, 3555)), 0, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0278 : BasePool := (.leaf ⟨((6909, 1512, -2160), (-1512,
    -2691, -6720), (-2160, 6720, -2205)), 0, 1, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0279 : BasePool := (.node gPool3p34_pool34_part_0277
    gPool3p34_pool34_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0280 : BasePool := (.leaf ⟨((-765, -720, 7320), (-7344,
    483,
    -720), (-408, -7344, -765)), 0, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0281 : BasePool := (.leaf ⟨((819, -5100, 5292), (-780,
    -5355, -5040), (7308, 0, -1131)), 0, 2, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0282 : BasePool := (.node gPool3p34_pool34_part_0280
    gPool3p34_pool34_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0283 : BasePool := (.node gPool3p34_pool34_part_0279
    gPool3p34_pool34_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0284 : BasePool := (.node gPool3p34_pool34_part_0276
    gPool3p34_pool34_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0285 : BasePool := (.node gPool3p34_pool34_part_0269
    gPool3p34_pool34_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0286 : BasePool := (.leaf ⟨((5643, -4620, -1224), (2676,
    1485, 6732), (-3960, -5580, 2805)),
    0, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0287 : BasePool := (.leaf ⟨((1035, -4020, 6120), (-5748,
    -4275, -1836), (4536, -4500, -3723)), 0, 3,
    4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0288 : BasePool := (.node gPool3p34_pool34_part_0286
    gPool3p34_pool34_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0289 : BasePool := (.leaf ⟨((-3837, -1584, 6120), (-5040,
    -3555, -4080), (3816, -6288, 765)), 0,
    4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0290 : BasePool := (.leaf ⟨((-3915, -1380, 6120), (-5916,
    3213, -3060), (-2088, -6516, -2805)), 0, 4,
    4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0291 : BasePool := (.node gPool3p34_pool34_part_0289
    gPool3p34_pool34_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0292 : BasePool := (.node gPool3p34_pool34_part_0288
    gPool3p34_pool34_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0293 : BasePool := (.leaf ⟨((-3075, -1800, 6480), (4104,
    -6147, 240), (5328, 3696,
    3555)), 0, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0294 : BasePool := (.leaf ⟨((-1395, 2724, -6732), (-7260,
    -693, 1224), (-180, 6840,
    2805)), 0, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0295 : BasePool := (.node gPool3p34_pool34_part_0293
    gPool3p34_pool34_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0296 : BasePool := (.leaf ⟨((405, 1836, 7152), (-3060,
    -6477, 1836), (6720, -3060,
    405)), 0, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0297 : BasePool := (.leaf ⟨((-765, -408, 7344), (7320,
    -765,
    720), (720, 7344, 483)), 0, 6,
    3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0298 : BasePool := (.node gPool3p34_pool34_part_0296
    gPool3p34_pool34_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0299 : BasePool := (.node gPool3p34_pool34_part_0295
    gPool3p34_pool34_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0300 : BasePool := (.node gPool3p34_pool34_part_0292
    gPool3p34_pool34_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0301 : BasePool := (.leaf ⟨((-5355, -4992, -1044),
    (-4080,
    3285, 5220), (-3060,
    4356, -5133)), 0, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0302 : BasePool := (.leaf ⟨((-5887, -4066, -1870),
    (-4466,
    5137, 2890), (-290, 3430,
    -6545)), 1, 1, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0303 : BasePool := (.node gPool3p34_pool34_part_0301
    gPool3p34_pool34_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0304 : BasePool := (.leaf ⟨((-2737, 3434, -5950), (-4234,
    -5887, -1450), (-5410,
    2870, 4145)), 1, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0305 : BasePool := (.leaf ⟨((5375, 2750, -4270), (-4318,
    -799, -5950), (-2674, 6818,
    1025)), 1, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0306 : BasePool := (.node gPool3p34_pool34_part_0304
    gPool3p34_pool34_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0307 : BasePool := (.node gPool3p34_pool34_part_0303
    gPool3p34_pool34_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0308 : BasePool := (.leaf ⟨((-145, 590, 7370), (-3422,
    6529,
    -590), (-6554,
    -3422, 145)), 1, 1, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0309 : BasePool := (.leaf ⟨((-2575, -6550, 2270), (6778,
    -1871, 2290), (-1454, 2878,
    6655)), 1, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0310 : BasePool := (.node gPool3p34_pool34_part_0308
    gPool3p34_pool34_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0311 : BasePool := (.leaf ⟨((1121, 1778, -7090), (-2030,
    -6815, -2030), (-7022,
    2254, -545)), 1, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0312 : BasePool := (.leaf ⟨((-5185, 5270, 170), (4586,
    4625,
    -3502), (-2602, -2350,
    -6511)), 1, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0313 : BasePool := (.node gPool3p34_pool34_part_0311
    gPool3p34_pool34_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0314 : BasePool := (.node gPool3p34_pool34_part_0310
    gPool3p34_pool34_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0315 : BasePool := (.node gPool3p34_pool34_part_0307
    gPool3p34_pool34_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0316 : BasePool := (.node gPool3p34_pool34_part_0300
    gPool3p34_pool34_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0317 : BasePool := (.node gPool3p34_pool34_part_0285
    gPool3p34_pool34_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0318 : BasePool := (.leaf ⟨((-145, 2630, -6910),
    (-7366, 545, 362), (638, 6890, 2609)), 1, 2, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0319 : BasePool := (.leaf ⟨((-6335, -1670, 3430), (-3802,
    3311, -5410), (-314, -6398, -3695)), 1, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0320 : BasePool := (.node gPool3p34_pool34_part_0318
    gPool3p34_pool34_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0321 : BasePool := (.leaf ⟨((1871, 7022, 1370), (6110,
    -2305, 3470), (3722, 254, -6385)), 1, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0322 : BasePool := (.leaf ⟨((-3745, 5270, 3590), (-1610,
    3247,
    -6446), (-6170, -4046, -497)), 1, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0323 : BasePool := (.node gPool3p34_pool34_part_0321
    gPool3p34_pool34_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0324 : BasePool := (.node gPool3p34_pool34_part_0320
    gPool3p34_pool34_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0325 : BasePool := (.leaf ⟨((5375, 5066, 362),
    (4730, -5185, 2330), (1850, -1462, -7009)), 1, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0326 : BasePool := (.leaf ⟨((-6895, -1870, 1910),
    (-350, -4607, -5774), (2650, -5474, 4207)), 1, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0327 : BasePool := (.node gPool3p34_pool34_part_0325
    gPool3p34_pool34_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0328 : BasePool := (.leaf ⟨((-1855, 6962,
    -1666), (-6910, -2191, -1462), (-1870, 1190, 7055)), 1, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0329 : BasePool := (.leaf ⟨((-2095, 170,
    7090), (-2074, 7055, -782), (-6782, -2210, -1951)), 2, 2, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0330 : BasePool := (.node gPool3p34_pool34_part_0328
    gPool3p34_pool34_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0331 : BasePool := (.node gPool3p34_pool34_part_0327
    gPool3p34_pool34_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0332 : BasePool := (.node gPool3p34_pool34_part_0324
    gPool3p34_pool34_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0333 : BasePool := (.leaf ⟨((-4495, 5270, 2590), (406,
    -2975, 6758), (5858, 4250, 1519)), 2, 2, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0334 : BasePool := (.leaf ⟨((97, -7250, 1454), (7390,
    145,
    230), (-254, 1450, 7247)), 2, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0335 : BasePool := (.node gPool3p34_pool34_part_0333
    gPool3p34_pool34_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0336 : BasePool := (.leaf ⟨((6481, 3430, -958), (-3542,
    6415, -994), (370, 1330, 7265)), 2, 3, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0337 : BasePool := (.leaf ⟨((-1343,
    1450, -7126), (-1190, 7105, 1670), (7174, 1450, -1057)), 2, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0338 : BasePool := (.node gPool3p34_pool34_part_0336
    gPool3p34_pool34_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0339 : BasePool := (.node gPool3p34_pool34_part_0335
    gPool3p34_pool34_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0340 : BasePool := (.leaf ⟨((-4495, -4930, 3190), (-1090,
    -3247, -6554), (5770, -4454, 1247)), 2, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0341 : BasePool := (.leaf ⟨((1057, -1450, 7174), (1670,
    7105, 1190), (-7126, 1450, 1343)), 3, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0342 : BasePool := (.node gPool3p34_pool34_part_0340
    gPool3p34_pool34_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0343 : BasePool := (.leaf ⟨((1343, -1190, -7174), (1450,
    -7105, 1450), (-7126, -1670, -1057)), 3, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0344 : BasePool := (.leaf ⟨((3313, 5630, 3466), (6050,
    -4145, 950), (2666, 2410, -6463)), 3, 3, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0345 : BasePool := (.node gPool3p34_pool34_part_0343
    gPool3p34_pool34_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0346 : BasePool := (.node gPool3p34_pool34_part_0342
    gPool3p34_pool34_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0347 : BasePool := (.node gPool3p34_pool34_part_0339
    gPool3p34_pool34_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0348 : BasePool := (.node gPool3p34_pool34_part_0332
    gPool3p34_pool34_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0349 : BasePool := (.leaf ⟨((1025, 5950, -4270), (658,
    -4369, -5930), (-7294, 442, -1135)),
    3, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0350 : BasePool := (.leaf ⟨((-2273, 2414, 6610), (-6914,
    527, -2570), (-1310, -6970, 2095)), 3, 4,
    2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0351 : BasePool := (.node gPool3p34_pool34_part_0349
    gPool3p34_pool34_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0352 : BasePool := (.leaf ⟨((5185, 4454, -2822), (-2330,
    -1615, -6830), (-4730, 5678, 271)), 3,
    6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0353 : BasePool := (.leaf ⟨((-2815, 5542, -4006), (3670,
    -2431, -5942), (-5770, -4250, -1825)), 3, 6,
    2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0354 : BasePool := (.node gPool3p34_pool34_part_0352
    gPool3p34_pool34_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0355 : BasePool := (.node gPool3p34_pool34_part_0351
    gPool3p34_pool34_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0356 : BasePool := (.leaf ⟨((545, 6970, -2410), (-6890,
    1343, 2326), (2630, 2074, 6593)),
    3, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0357 : BasePool := (.leaf ⟨((-145, 5510, -4930), (-3422,
    4321, 4930), (6554, 2378, 2465)), 1, 4, 1,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0358 : BasePool := (.node gPool3p34_pool34_part_0356
    gPool3p34_pool34_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0359 : BasePool := (.leaf ⟨((-4321, -5510, 2378), (-3422,
    -145, -6554), (4930, -4930, -2465)), 3, 3,
    5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0360 : BasePool := (.leaf ⟨((-1615, 4930, 5270), (6970,
    2465, -170), (-1870, 4930, -5185)), 3, 0, 0,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0361 : BasePool := (.node gPool3p34_pool34_part_0359
    gPool3p34_pool34_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0362 : BasePool := (.node gPool3p34_pool34_part_0358
    gPool3p34_pool34_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0363 : BasePool := (.node gPool3p34_pool34_part_0355
    gPool3p34_pool34_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0364 : BasePool := (.leaf ⟨((-7055, -1190, 1870), (-2074,
    1343, -6970), (782, -7174,
    -1615)), 1, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0365 : BasePool := (.leaf ⟨((175, -3230, -6650), (6650,
    2975, -1270), (3230, -5950,
    2975)), 1, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0366 : BasePool := (.node gPool3p34_pool34_part_0364
    gPool3p34_pool34_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0367 : BasePool := (.leaf ⟨((-2095, 3890, 5930), (4390,
    -4145, 4270), (5570, 4730,
    -1135)), 1, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0368 : BasePool := (.leaf ⟨((7029, -1428, -1800), (2028,
    6579, 2700), (1080, -3060,
    6645)), 0, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0369 : BasePool := (.node gPool3p34_pool34_part_0367
    gPool3p34_pool34_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0370 : BasePool := (.node gPool3p34_pool34_part_0366
    gPool3p34_pool34_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0371 : BasePool := (.leaf ⟨((-2205, 2160, 6720), (7056,
    483,
    2160), (192,
    7056, -2205)), 0, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0372 : BasePool := (.leaf ⟨((1485, -4620, 5580), (-7212,
    -405, 1584), (-684, -5760,
    -4587)), 0, 2, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0373 : BasePool := (.node gPool3p34_pool34_part_0371
    gPool3p34_pool34_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0374 : BasePool := (.leaf ⟨((693, -2724, -6840), (7260,
    1395, 180), (1224, -6732,
    2805)), 0, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0375 : BasePool := (.leaf ⟨((4369, 442, 5950), (3850,
    5425,
    -3230), (-4558, 5006, 2975)),
    1, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0376 : BasePool := (.node gPool3p34_pool34_part_0374
    gPool3p34_pool34_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0377 : BasePool := (.node gPool3p34_pool34_part_0373
    gPool3p34_pool34_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0378 : BasePool := (.node gPool3p34_pool34_part_0370
    gPool3p34_pool34_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0379 : BasePool := (.node gPool3p34_pool34_part_0363
    gPool3p34_pool34_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0380 : BasePool := (.node gPool3p34_pool34_part_0348
    gPool3p34_pool34_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0381 : BasePool := (.node gPool3p34_pool34_part_0317
    gPool3p34_pool34_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0382 : BasePool := (.leaf ⟨((-671, -2378, 6970),
    (-6970, 2465, 170), (-2378, -6554, -2465)), 1, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0383 : BasePool := (.leaf ⟨((2641, -6362, -2690), (1910,
    -2095, 6830), (-6638, -3134, 895)), 1, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0384 : BasePool := (.node gPool3p34_pool34_part_0382
    gPool3p34_pool34_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0385 : BasePool := (.leaf ⟨((2641, -2690, -6362),
    (6638, -895, 3134), (-1910, -6830, 2095)), 1, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0386 : BasePool := (.leaf ⟨((-5185, 170, 5270), (-1094,
    -7265, -842), (5158, -1370, 5119)), 1, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0387 : BasePool := (.node gPool3p34_pool34_part_0385
    gPool3p34_pool34_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0388 : BasePool := (.node gPool3p34_pool34_part_0384
    gPool3p34_pool34_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0389 : BasePool := (.leaf ⟨((895, 670, -7310),
    (-7250, -1073, -986), (-1150, 7286, 527)), 1, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0390 : BasePool := (.leaf ⟨((4465, 2074, 5518), (-1930,
    7055, -1090), (-5570, -782, 4801)), 1, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0391 : BasePool := (.node gPool3p34_pool34_part_0389
    gPool3p34_pool34_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0392 : BasePool := (.leaf ⟨((-2095, -5230, 4790),
    (6830, -2833, -106), (1910, 4394, 5633)), 1, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0393 : BasePool := (.leaf ⟨((7295, -1090, -530), (898,
    2689, 6830), (-814, -6802, 2785)), 2, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0394 : BasePool := (.node gPool3p34_pool34_part_0392
    gPool3p34_pool34_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0395 : BasePool := (.node gPool3p34_pool34_part_0391
    gPool3p34_pool34_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0396 : BasePool := (.node gPool3p34_pool34_part_0388
    gPool3p34_pool34_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0397 : BasePool := (.leaf ⟨((4145, 2870,
    5410), (-5306, 4945, 1442), (-3058, -4690, 4831)), 2, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0398 : BasePool := (.leaf ⟨((-4625, 2350, 5270),
    (3422, -4321, 4930), (4646, 5522, 1615)), 2, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0399 : BasePool := (.node gPool3p34_pool34_part_0397
    gPool3p34_pool34_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0400 : BasePool := (.leaf ⟨((-5105, 50, 5350),
    (-3250, -5903, -3046), (4250, -4454, 4097)), 3, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0401 : BasePool := (.leaf ⟨((-6385, -3670, -670),
    (-3730, 6305, 1010), (70, 1210, -7295)), 1, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0402 : BasePool := (.node gPool3p34_pool34_part_0400
    gPool3p34_pool34_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0403 : BasePool := (.node gPool3p34_pool34_part_0399
    gPool3p34_pool34_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0404 : BasePool := (.leaf ⟨((1265, -5830,
    4370), (-4030, -4255, -4510), (6070, -1610, -3905)), 1, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0405 : BasePool := (.leaf ⟨((-1539, -7152,
    -1080), (2352, -1539, 6840), (-6840, 1080, 2595)), 0, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0406 : BasePool := (.node gPool3p34_pool34_part_0404
    gPool3p34_pool34_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0407 : BasePool := (.leaf ⟨((-765,
    -408, 7344), (-3480, 6525, 0), (-6480, -3456, -867)), 0, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0408 : BasePool := (.leaf ⟨((1395, 5916,
    4212), (1860, -4437, 5616), (7020, 0, -2325)), 0, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0409 : BasePool := (.node gPool3p34_pool34_part_0407
    gPool3p34_pool34_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0410 : BasePool := (.node gPool3p34_pool34_part_0406
    gPool3p34_pool34_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0411 : BasePool := (.node gPool3p34_pool34_part_0403
    gPool3p34_pool34_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0412 : BasePool := (.node gPool3p34_pool34_part_0396
    gPool3p34_pool34_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0413 : BasePool := (.leaf ⟨((-2849, -6530, -1982), (6818,
    -2815, -526), (-290, -2030, 7105)), 1, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0414 : BasePool := (.leaf ⟨((3295, -5066, -4262), (4570,
    5185, -2630), (4790, -1462, 5441)), 1, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0415 : BasePool := (.node gPool3p34_pool34_part_0413
    gPool3p34_pool34_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0416 : BasePool := (.leaf ⟨((-6655, -2290, -2270), (2878,
    -1871, -6550), (1454, -6778, 2575)), 2, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0417 : BasePool := (.leaf ⟨((-799, 5950, -4318), (-6818,
    1025, 2674), (2750, 4270, 5375)), 3, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0418 : BasePool := (.node gPool3p34_pool34_part_0416
    gPool3p34_pool34_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0419 : BasePool := (.node gPool3p34_pool34_part_0415
    gPool3p34_pool34_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0420 : BasePool := (.leaf ⟨((-6239, -3298, -2210),
    (-3502,
    6511, 170), (1870, 1190, -7055)), 3, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0421 : BasePool := (.leaf ⟨((1485, 4620, -5580), (3780,
    4365, 4620), (6180, -3780, -1485)), 0, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0422 : BasePool := (.node gPool3p34_pool34_part_0420
    gPool3p34_pool34_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0423 : BasePool := (.leaf ⟨((-2325, -2700, 6480), (3564,
    5427, 3540), (-6048, 4236, -405)), 0, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0424 : BasePool := (.leaf ⟨((5133, 1044, 5220), (-3060,
    -5355, 4080), (4356, -4992, -3285)), 0, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0425 : BasePool := (.node gPool3p34_pool34_part_0423
    gPool3p34_pool34_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0426 : BasePool := (.node gPool3p34_pool34_part_0422
    gPool3p34_pool34_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0427 : BasePool := (.node gPool3p34_pool34_part_0419
    gPool3p34_pool34_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0428 : BasePool := (.leaf ⟨((5619, 3060, 3708), (4500,
    -5355, -2400), (1692, 4080, -5931)), 0, 3,
    3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0429 : BasePool := (.leaf ⟨((-4495, -2590, 5270), (2030,
    -6913, -1666), (5510, 434, 4913)), 1, 6, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0430 : BasePool := (.node gPool3p34_pool34_part_0428
    gPool3p34_pool34_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0431 : BasePool := (.leaf ⟨((-6239, -2210, -3298), (3298,
    -6305, -2014), (-2210, -3170, 6305)), 2,
    3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0432 : BasePool := (.leaf ⟨((6913, -2590, -434), (2030,
    4495, 5510), (-1666, -5270, 4913)), 3, 3, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0433 : BasePool := (.node gPool3p34_pool34_part_0431
    gPool3p34_pool34_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0434 : BasePool := (.node gPool3p34_pool34_part_0430
    gPool3p34_pool34_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0435 : BasePool := (.leaf ⟨((-6305, -3862, -134), (3590,
    -5759, -2938), (1430, -2570, 6785)),
    3, 6, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0436 : BasePool := (.leaf ⟨((145, -638, -7366), (3190,
    -6641, 638), (-6670, -3190, 145)), 2, 6,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0437 : BasePool := (.node gPool3p34_pool34_part_0435
    gPool3p34_pool34_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0438 : BasePool := (.leaf ⟨((2465, -2030, -6670), (986,
    7105, -1798), (6902, -290, 2639)), 3, 3,
    17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0439 : BasePool := (.leaf ⟨((3555, -4080, -5040), (5040,
    5355, -780), (4080, -3060, 5355)), 0, 0, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0440 : BasePool := (.node gPool3p34_pool34_part_0438
    gPool3p34_pool34_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0441 : BasePool := (.node gPool3p34_pool34_part_0437
    gPool3p34_pool34_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0442 : BasePool := (.node gPool3p34_pool34_part_0434
    gPool3p34_pool34_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0443 : BasePool := (.node gPool3p34_pool34_part_0427
    gPool3p34_pool34_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0444 : BasePool := (.node gPool3p34_pool34_part_0412
    gPool3p34_pool34_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0445 : BasePool := (.leaf ⟨((5185, -4318, -3026), (-4930,
    -2465,
    -4930), (1870, 5474, -4607)), 3, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0446 : BasePool := (.leaf ⟨((895, 3430, 6490), (6830,
    -2785,
    530),
    (2690, 5930, -3505)), 1, 0, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0447 : BasePool := (.node gPool3p34_pool34_part_0445
    gPool3p34_pool34_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0448 : BasePool := (.leaf ⟨((-3695, 5410, -3430), (4090,
    -1055,
    -6070), (-4930, -4930, -2465)), 2, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0449 : BasePool := (.leaf ⟨((6895, 350, 2650), (-2650,
    1855,
    6650),
    (-350, -7150, 1855)), 3, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0450 : BasePool := (.node gPool3p34_pool34_part_0448
    gPool3p34_pool34_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0451 : BasePool := (.node gPool3p34_pool34_part_0447
    gPool3p34_pool34_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0452 : BasePool := (.leaf ⟨((-1035, -4020, -6120),
    (-5964,
    -3123, 3060), (-4248, 5364, -2805)), 0, 4, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0453 : BasePool := (.leaf ⟨((-4561, 1190, -5698), (2198,
    7055,
    -286), (5390, -1870, -4705)), 1, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0454 : BasePool := (.node gPool3p34_pool34_part_0452
    gPool3p34_pool34_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0455 : BasePool := (.leaf ⟨((-5887, 2870, 3434), (-1450,
    4145, -5950), (-4234, -5410, -2737)), 1, 2, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0456 : BasePool := (.leaf ⟨((-3695, -1778, 6154), (-1490,
    -6671, -2822), (6230, -2650, 2975)), 1, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0457 : BasePool := (.node gPool3p34_pool34_part_0455
    gPool3p34_pool34_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0458 : BasePool := (.node gPool3p34_pool34_part_0454
    gPool3p34_pool34_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0459 : BasePool := (.node gPool3p34_pool34_part_0451
    gPool3p34_pool34_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0460 : BasePool := (.leaf ⟨((5615,
    -2470, -4130), (4522, 4879, 3230), (1646, -4978, 5215)), 2, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0461 : BasePool := (.leaf ⟨((-4625, -50,
    -5770), (-5042, 3631, 4010), (2806, 6442, -2305)), 2, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0462 : BasePool := (.node gPool3p34_pool34_part_0460
    gPool3p34_pool34_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0463 : BasePool := (.leaf ⟨((-5185,
    -170, 5270), (4930, 2465, 4930), (-1870, 6970, -1615)), 3, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0464 : BasePool := (.leaf ⟨((-527, -2414,
    6970), (7310, -1105, 170), (986, 6902, 2465)), 1, 4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0465 : BasePool := (.node gPool3p34_pool34_part_0463
    gPool3p34_pool34_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0466 : BasePool := (.node gPool3p34_pool34_part_0462
    gPool3p34_pool34_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0467 : BasePool := (.leaf ⟨((2095,
    6970, -1310), (-6830, 1615, -2330), (-1910, 1870, 6895)), 1, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0468 : BasePool := (.leaf ⟨((-3775, 4250,
    -4730), (3730, -2975, -5650), (-5150, -5270, -625)), 2, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0469 : BasePool := (.node gPool3p34_pool34_part_0467
    gPool3p34_pool34_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0470 : BasePool := (.leaf ⟨((-4275,
    -5748, 1836), (-4020, 1035, -6120), (4500, -4536, -3723)), 0, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0471 : BasePool := (.leaf ⟨((6435, 3432,
    -1224), (-3480, 6525, 0), (1080, 576, 7293)), 0, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0472 : BasePool := (.node gPool3p34_pool34_part_0470
    gPool3p34_pool34_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0473 : BasePool := (.node gPool3p34_pool34_part_0469
    gPool3p34_pool34_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0474 : BasePool := (.node gPool3p34_pool34_part_0466
    gPool3p34_pool34_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0475 : BasePool := (.node gPool3p34_pool34_part_0459
    gPool3p34_pool34_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0476 : BasePool := (.leaf ⟨((-6305, 1210, 3670), (1010,
    7295, -670), (-3730, -70, -6385)), 1, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0477 : BasePool := (.leaf ⟨((3295, 4570, -4790), (370,
    5215,
    5230), (6610, -2570, 2095)), 1, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0478 : BasePool := (.node gPool3p34_pool34_part_0476
    gPool3p34_pool34_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0479 : BasePool := (.leaf ⟨((-2595, -1080, 6840), (-2952,
    -6435, -2136), (6264, -3480, 1827)), 0, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0480 : BasePool := (.leaf ⟨((2589, 6480, 2448), (-5040,
    3555, -4080), (-4752, -240, 5661)), 0, 3, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0481 : BasePool := (.node gPool3p34_pool34_part_0479
    gPool3p34_pool34_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0482 : BasePool := (.node gPool3p34_pool34_part_0478
    gPool3p34_pool34_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0483 : BasePool := (.leaf ⟨((4053, 4896, -3780), (2160,
    -5355, -4620), (-5796, 1428, -4365)), 0, 4, 3,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0484 : BasePool := (.leaf ⟨((2849, 6182, -2890), (6790,
    -2255, 1870), (682, -3374, -6545)), 1, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0485 : BasePool := (.node gPool3p34_pool34_part_0483
    gPool3p34_pool34_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0486 : BasePool := (.leaf ⟨((-847, -7246, -1210), (-7346,
    847, 70), (70, 1210, -7295)), 1, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0487 : BasePool := (.leaf ⟨((-625, -5650, 4730), (7282,
    -1199, -470), (1126, 4618, 5665)), 1, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0488 : BasePool := (.node gPool3p34_pool34_part_0486
    gPool3p34_pool34_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0489 : BasePool := (.node gPool3p34_pool34_part_0485
    gPool3p34_pool34_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0490 : BasePool := (.node gPool3p34_pool34_part_0482
    gPool3p34_pool34_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0491 : BasePool := (.leaf ⟨((-3103, -6670, -754), (-3470,
    2305, -6110), (5746, -2210,
    -4097)), 1, 2, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0492 : BasePool := (.leaf ⟨((4769, 5570, -958), (142,
    1135,
    7306), (5650, -4730, 625)), 1,
    2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0493 : BasePool := (.node gPool3p34_pool34_part_0491
    gPool3p34_pool34_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0494 : BasePool := (.leaf ⟨((5599, -4730, 982), (2182,
    1135,
    -6974), (4310, 5570, 2255)), 1,
    2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0495 : BasePool := (.leaf ⟨((4255, -5630, -2210), (-4510,
    -1153, -5746), (4030, 4654, -4097)), 1, 6,
    1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0496 : BasePool := (.node gPool3p34_pool34_part_0494
    gPool3p34_pool34_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0497 : BasePool := (.node gPool3p34_pool34_part_0493
    gPool3p34_pool34_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0498 : BasePool := (.leaf ⟨((-1, 7310, -1118), (-1118,
    1105,
    7226), (7310, 170, 1105)), 2,
    2, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0499 : BasePool := (.leaf ⟨((3377, -3430, 5614), (6230,
    3695, -1490), (-2114, 5410, 4577)), 2, 3, 8,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0500 : BasePool := (.node gPool3p34_pool34_part_0498
    gPool3p34_pool34_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0501 : BasePool := (.leaf ⟨((2815, -2414, 6398), (6530,
    -1105, -3290), (2030, 6902, 1711)), 2, 5, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0502 : BasePool := (.leaf ⟨((-3295, -6610, 370), (6530,
    -3313, -1034), (1090, -134, 7313)), 2, 5, 11,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0503 : BasePool := (.node gPool3p34_pool34_part_0501
    gPool3p34_pool34_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0504 : BasePool := (.node gPool3p34_pool34_part_0500
    gPool3p34_pool34_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0505 : BasePool := (.node gPool3p34_pool34_part_0497
    gPool3p34_pool34_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0506 : BasePool := (.node gPool3p34_pool34_part_0490
    gPool3p34_pool34_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0507 : BasePool := (.node gPool3p34_pool34_part_0475
    gPool3p34_pool34_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0508 : BasePool := (.node gPool3p34_pool34_part_0444
    gPool3p34_pool34_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0509 : BasePool := (.node gPool3p34_pool34_part_0381
    gPool3p34_pool34_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p34_pool34_part_0510 : BasePool := (.node gPool3p34_pool34_part_0254
    gPool3p34_pool34_part_0509)

/-- Generated certificate root. -/
noncomputable def pool34 : BasePool := gPool3p34_pool34_part_0510

theorem pool34_ok : poolValid 17 29 dirs17 dirs29 pool34 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
