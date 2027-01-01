/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p71 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool71` for the quad geo pool3p71 case. -/
noncomputable abbrev gPool3p71_pool71_part_0000 : BasePool := (.leaf ⟨((799, -4130, 6082), (-4318,
    -5215, -2974), (5950, -3230, -2975)), 1, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0001 : BasePool := (.leaf ⟨((1343, -5110, 5174), (-1190,
    -5345, -4970), (7174, 70, -1793)), 1, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0002 : BasePool := (.node gPool3p71_pool71_part_0000
    gPool3p71_pool71_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0003 : BasePool := (.leaf ⟨((5521, 4570, 1822), (-2822,
    5185, -4454), (-4030, 2630, 5615)), 1, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0004 : BasePool := (.leaf ⟨((-6385, -3730, -70), (1666,
    -2975,
    6562), (-3338, 5650, 3409)), 1, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0005 : BasePool := (.node gPool3p71_pool71_part_0003
    gPool3p71_pool71_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0006 : BasePool := (.node gPool3p71_pool71_part_0002
    gPool3p71_pool71_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0007 : BasePool := (.leaf ⟨((5089, 5230, 1198),
    (5198, -5215, 686), (1330, 370, -7265)), 1, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0008 : BasePool := (.leaf ⟨((-2161, 6698, 2270), (6970,
    1615, 1870), (1198, 2686, -6785)), 1, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0009 : BasePool := (.node gPool3p71_pool71_part_0007
    gPool3p71_pool71_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0010 : BasePool := (.leaf ⟨((-4369, 5042, -3190), (2210,
    -2305, -6670), (-5542, -4894, -145)), 1, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0011 : BasePool := (.leaf ⟨((-527, 5986, -4310), (-2414,
    -4223, -5570), (-6970, 1010, 2255)), 1, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0012 : BasePool := (.node gPool3p71_pool71_part_0010
    gPool3p71_pool71_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0013 : BasePool := (.node gPool3p71_pool71_part_0009
    gPool3p71_pool71_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0014 : BasePool := (.node gPool3p71_pool71_part_0006
    gPool3p71_pool71_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0015 : BasePool := (.leaf ⟨((-1615,
    -1630, -7030), (-782, 7201, -1490), (7174, 418, -1745)), 1, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0016 : BasePool := (.leaf ⟨((-2095, 6782,
    -2074), (-7090, -1951, 782), (170, 2210, 7055)), 1, 5, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0017 : BasePool := (.node gPool3p71_pool71_part_0015
    gPool3p71_pool71_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0018 : BasePool := (.leaf ⟨((7105, 1450,
    1450), (-1270, 7217, -994), (-1610, 706, 7183)), 1, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0019 : BasePool := (.leaf ⟨((6655, -470, 3190),
    (1430, -6127, -3886), (2890, 4114, -5423)), 1, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0020 : BasePool := (.node gPool3p71_pool71_part_0018
    gPool3p71_pool71_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0021 : BasePool := (.node gPool3p71_pool71_part_0017
    gPool3p71_pool71_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0022 : BasePool := (.leaf ⟨((-5105,
    -3170, -4310), (-5150, 1297, 5146), (-1450, 6554, -3103)), 1, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0023 : BasePool := (.leaf ⟨((1105,
    -7310, 170), (1118, -1, -7310), (7226, 1118, 1105)), 2, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0024 : BasePool := (.node gPool3p71_pool71_part_0022
    gPool3p71_pool71_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0025 : BasePool := (.leaf ⟨((-5983,
    590, 4306), (-2290, -6655, -2270), (3694, -3170, 5567)), 2, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0026 : BasePool := (.leaf ⟨((-5999, -2030,
    3818), (4318, -2465, 5474), (-230, 6670, 3185)), 2, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0027 : BasePool := (.node gPool3p71_pool71_part_0025
    gPool3p71_pool71_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0028 : BasePool := (.node gPool3p71_pool71_part_0024
    gPool3p71_pool71_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0029 : BasePool := (.node gPool3p71_pool71_part_0021
    gPool3p71_pool71_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0030 : BasePool := (.node gPool3p71_pool71_part_0014
    gPool3p71_pool71_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0031 : BasePool := (.leaf ⟨((-2465, -2030, -6670), (4046,
    5345, -3122), (5678, -4690, -671)), 2, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0032 : BasePool := (.leaf ⟨((-5279, -1610, 4922), (4922,
    -3745, 4054), (1610, 6170, 3745)), 2, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0033 : BasePool := (.node gPool3p71_pool71_part_0031
    gPool3p71_pool71_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0034 : BasePool := (.leaf ⟨((-5423, 3190, -3886), (-2890,
    -6655, -1430), (-4114, 470, 6127)), 2, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0035 : BasePool := (.leaf ⟨((7055, 2030, -890), (1666,
    -6815, -2338), (-1462, 2030, -6959)), 2, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0036 : BasePool := (.node gPool3p71_pool71_part_0034
    gPool3p71_pool71_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0037 : BasePool := (.node gPool3p71_pool71_part_0033
    gPool3p71_pool71_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0038 : BasePool := (.leaf ⟨((3281, -6490, 1342), (6358,
    3505, 1406), (-1870, 530, 7135)), 2, 3, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0039 : BasePool := (.leaf ⟨((6511, -502, -3470), (170,
    -7265, 1370), (-3502, -1286, -6385)), 3, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0040 : BasePool := (.node gPool3p71_pool71_part_0038
    gPool3p71_pool71_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0041 : BasePool := (.leaf ⟨((1615, -1870, 6970), (2686,
    6785, 1198), (-6698, 2270, 2161)), 3, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0042 : BasePool := (.leaf ⟨((-3679, -3878, -5110), (4550,
    2575, -5230), (4522, -5746, 1105)), 3, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0043 : BasePool := (.node gPool3p71_pool71_part_0041
    gPool3p71_pool71_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0044 : BasePool := (.node gPool3p71_pool71_part_0040
    gPool3p71_pool71_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0045 : BasePool := (.node gPool3p71_pool71_part_0037
    gPool3p71_pool71_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0046 : BasePool := (.leaf ⟨((-6127, 3886, 1430), (4114,
    5423, 2890), (470, 3190, -6655)), 3,
    4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0047 : BasePool := (.leaf ⟨((-145, -590, 7370), (3422,
    6529,
    590), (-6554, 3422, 145)), 3, 4, 16,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0048 : BasePool := (.node gPool3p71_pool71_part_0046
    gPool3p71_pool71_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0049 : BasePool := (.leaf ⟨((-7055, -2074, -782), (170,
    2095, -7090), (2210, -6782, -1951)), 3, 5,
    18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0050 : BasePool := (.leaf ⟨((1297, 3170, 6554), (-5150,
    5105, -1450), (-5146, -4310, 3103)), 4, 3, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0051 : BasePool := (.node gPool3p71_pool71_part_0049
    gPool3p71_pool71_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0052 : BasePool := (.node gPool3p71_pool71_part_0048
    gPool3p71_pool71_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0053 : BasePool := (.leaf ⟨((-1855, 4570, -5510), (-4406,
    -5215, -2842), (-5642, 2570,
    4031)), 4, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0054 : BasePool := (.leaf ⟨((5185, -4930, -1870), (2078,
    4321, -5630), (4846, 3422, 4415)),
    4, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0055 : BasePool := (.node gPool3p71_pool71_part_0053
    gPool3p71_pool71_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0056 : BasePool := (.leaf ⟨((1025, -4270, 5950), (3850,
    5425, 3230), (-6230, 2650, 2975)),
    2, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0057 : BasePool := (.leaf ⟨((1025, 4270, -5950), (-3850,
    5425, 3230), (6230, 2650, 2975)), 3, 0, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0058 : BasePool := (.node gPool3p71_pool71_part_0056
    gPool3p71_pool71_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0059 : BasePool := (.node gPool3p71_pool71_part_0055
    gPool3p71_pool71_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0060 : BasePool := (.node gPool3p71_pool71_part_0052
    gPool3p71_pool71_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0061 : BasePool := (.node gPool3p71_pool71_part_0045
    gPool3p71_pool71_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0062 : BasePool := (.node gPool3p71_pool71_part_0030
    gPool3p71_pool71_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0063 : BasePool := (.leaf ⟨((-1855, -7150, -350), (-1870,
    833,
    -7106), (6910, -1694, -2017)), 2, 5, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0064 : BasePool := (.leaf ⟨((-4577, 2114, -5410), (5614,
    3377,
    -3430), (1490, -6230, -3695)), 4, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0065 : BasePool := (.node gPool3p71_pool71_part_0063
    gPool3p71_pool71_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0066 : BasePool := (.leaf ⟨((-4031, 2030, 5858), (1742,
    -6335, 3394), (5950, 3230, 2975)), 4, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0067 : BasePool := (.leaf ⟨((-4159, 3562, -4970), (-3430,
    -6335,
    -1670), (-5062, 1366, 5215)), 4, 4, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0068 : BasePool := (.node gPool3p71_pool71_part_0066
    gPool3p71_pool71_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0069 : BasePool := (.node gPool3p71_pool71_part_0065
    gPool3p71_pool71_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0070 : BasePool := (.leaf ⟨((-1855, -7126, 682),
    (-5930, 1135, -4270), (4010, -1618, -5999)), 2, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0071 : BasePool := (.leaf ⟨((527, 986, 7310), (-5014,
    5423, -370), (-5410, -4930, 1055)), 1, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0072 : BasePool := (.node gPool3p71_pool71_part_0070
    gPool3p71_pool71_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0073 : BasePool := (.leaf ⟨((1729, 4522, 5590), (-7190,
    1105, 1330), (-22, -5746, 4655)), 1, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0074 : BasePool := (.leaf ⟨((-1519, 6758, -2590), (-4250,
    -2975,
    -5270), (-5858, 406, 4495)), 1, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0075 : BasePool := (.node gPool3p71_pool71_part_0073
    gPool3p71_pool71_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0076 : BasePool := (.node gPool3p71_pool71_part_0072
    gPool3p71_pool71_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0077 : BasePool := (.node gPool3p71_pool71_part_0069
    gPool3p71_pool71_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0078 : BasePool := (.leaf ⟨((833, 7106,
    -1870), (1694, -2017, -6910), (-7150, 350, -1855)), 1, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0079 : BasePool := (.leaf ⟨((-2927, 6286,
    -2570), (-6686, -2177, 2290), (1190, 3230, 6545)), 1, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0080 : BasePool := (.node gPool3p71_pool71_part_0078
    gPool3p71_pool71_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0081 : BasePool := (.leaf ⟨((1727,
    2686, -6670), (-3886, -5423, -3190), (-6050, 4250, 145)), 3, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0082 : BasePool := (.leaf ⟨((6991, -2350,
    -538), (62, 1825, -7166), (2410, 6770, 1745)), 4, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0083 : BasePool := (.node gPool3p71_pool71_part_0081
    gPool3p71_pool71_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0084 : BasePool := (.node gPool3p71_pool71_part_0080
    gPool3p71_pool71_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0085 : BasePool := (.leaf ⟨((7327,
    -614, 790), (-986, -5423, 4930), (170, -4990, -5455)), 1, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0086 : BasePool := (.leaf ⟨((-3841, 2438,
    -5830), (-5830, 1265, 4370), (2438, 6866, 1265)), 1, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0087 : BasePool := (.node gPool3p71_pool71_part_0085
    gPool3p71_pool71_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0088 : BasePool := (.leaf ⟨((3247, 4930,
    4454), (-6050, 145, 4250), (2746, -5510, 4097)), 2, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0089 : BasePool := (.leaf ⟨((-6239, 3950, -398),
    (-3502, -5825, -2914), (-1870, -2270, 6785)), 3, 3, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0090 : BasePool := (.node gPool3p71_pool71_part_0088
    gPool3p71_pool71_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0091 : BasePool := (.node gPool3p71_pool71_part_0087
    gPool3p71_pool71_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0092 : BasePool := (.node gPool3p71_pool71_part_0084
    gPool3p71_pool71_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0093 : BasePool := (.node gPool3p71_pool71_part_0077
    gPool3p71_pool71_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0094 : BasePool := (.leaf ⟨((4945, -5110, -2030), (518,
    3151, -6670), (5474, 4318, 2465)), 3, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0095 : BasePool := (.leaf ⟨((-2689, 6802, -1090), (6830,
    2785, 530), (898, -814, -7295)), 3, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0096 : BasePool := (.node gPool3p71_pool71_part_0094
    gPool3p71_pool71_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0097 : BasePool := (.leaf ⟨((1135, -442, 7294), (5930,
    4369,
    -658), (-4270, 5950, 1025)), 3, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0098 : BasePool := (.leaf ⟨((383,
    2606, 6910), (-1406, -6767, 2630), (7250, -1450, 145)), 2, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0099 : BasePool := (.node gPool3p71_pool71_part_0097
    gPool3p71_pool71_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0100 : BasePool := (.node gPool3p71_pool71_part_0096
    gPool3p71_pool71_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0101 : BasePool := (.leaf ⟨((2691, -1512, 6720), (1512,
    -6909, -2160), (6720, 2160, -2205)), 0, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0102 : BasePool := (.leaf ⟨((-3617, 1594, 6250), (-5606,
    2767, -3950), (-3190, -6670, -145)), 1, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0103 : BasePool := (.node gPool3p71_pool71_part_0101
    gPool3p71_pool71_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0104 : BasePool := (.leaf ⟨((-6511, -1498, 3170), (1190,
    5345, 4970), (-3298, 4886, -4465)), 1, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0105 : BasePool := (.leaf ⟨((-5423, 3190, 3886), (-4250,
    145, -6050), (-2686, -6670, 1727)), 1, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0106 : BasePool := (.node gPool3p71_pool71_part_0104
    gPool3p71_pool71_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0107 : BasePool := (.node gPool3p71_pool71_part_0103
    gPool3p71_pool71_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0108 : BasePool := (.node gPool3p71_pool71_part_0100
    gPool3p71_pool71_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0109 : BasePool := (.leaf ⟨((5375, 2750, -4270), (-1358,
    6769, 2650), (4894, -1142, 5425)),
    1, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0110 : BasePool := (.leaf ⟨((-2767, 5606, 3950), (-1594,
    3617, -6250), (-6670, -3190, -145)), 1, 4,
    13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0111 : BasePool := (.node gPool3p71_pool71_part_0109
    gPool3p71_pool71_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0112 : BasePool := (.leaf ⟨((2609, 638, 6890), (-6910,
    -145,
    2630), (362, -7366, 545)), 1, 4,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0113 : BasePool := (.leaf ⟨((2975, -6230, -2650), (-6154,
    -3695, 1778), (-2822, 1490, -6671)), 3, 2, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0114 : BasePool := (.node gPool3p71_pool71_part_0112
    gPool3p71_pool71_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0115 : BasePool := (.node gPool3p71_pool71_part_0111
    gPool3p71_pool71_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0116 : BasePool := (.leaf ⟨((-4097, -6154, 170), (1654,
    -1297, -7090), (5930, -3890, 2095)),
    4, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0117 : BasePool := (.leaf ⟨((-3617, 5606, 3190), (-1594,
    2767, -6670), (-6250, -3950, -145)), 3, 4,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0118 : BasePool := (.node gPool3p71_pool71_part_0116
    gPool3p71_pool71_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0119 : BasePool := (.leaf ⟨((-1265, -4030, 6070), (6994,
    1055, 2158), (-2042, 6110, 3631)), 3, 3,
    7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0120 : BasePool := (.leaf ⟨((1583, 4690, -5494), (-4690,
    4945, 2870), (5494, 2870, 4033)), 3, 3, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0121 : BasePool := (.node gPool3p71_pool71_part_0119
    gPool3p71_pool71_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0122 : BasePool := (.node gPool3p71_pool71_part_0118
    gPool3p71_pool71_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0123 : BasePool := (.node gPool3p71_pool71_part_0115
    gPool3p71_pool71_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0124 : BasePool := (.node gPool3p71_pool71_part_0108
    gPool3p71_pool71_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0125 : BasePool := (.node gPool3p71_pool71_part_0093
    gPool3p71_pool71_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0126 : BasePool := (.node gPool3p71_pool71_part_0062
    gPool3p71_pool71_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0127 : BasePool := (.leaf ⟨((-3695, 3430, 5410), (-314,
    -6335, 3802), (6398, 1670, 3311)), 1, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0128 : BasePool := (.leaf ⟨((-1941, 2988, 6480), (4212,
    -4941,
    3540), (5760, 4620, -405)), 0, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0129 : BasePool := (.node gPool3p71_pool71_part_0127
    gPool3p71_pool71_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0130 : BasePool := (.leaf ⟨((209, 2462, -6970), (-4370,
    5665,
    1870), (5962, 4066, 1615)), 1, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0131 : BasePool := (.leaf ⟨((-6161, -698, 4030), (4090,
    -1055, 6070),
    (2, 7286, 1265)), 1, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0132 : BasePool := (.node gPool3p71_pool71_part_0130
    gPool3p71_pool71_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0133 : BasePool := (.node gPool3p71_pool71_part_0129
    gPool3p71_pool71_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0134 : BasePool := (.leaf ⟨((-2177, -6686, 2290), (6286,
    -2927,
    -2570), (3230, 1190, 6545)), 1, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0135 : BasePool := (.leaf ⟨((-5999, 4270, 682), (-1618,
    -1135, -7126),
    (-4010, -5930, 1855)), 1, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0136 : BasePool := (.node gPool3p71_pool71_part_0134
    gPool3p71_pool71_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0137 : BasePool := (.leaf ⟨((-3295, -1090, 6530), (-6242,
    -1919,
    -3470), (2206, -7058, -65)), 1, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0138 : BasePool := (.leaf ⟨((-2975, -2822, 6154), (6650,
    -2479, 2078),
    (1270, 6370, 3535)), 1, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0139 : BasePool := (.node gPool3p71_pool71_part_0137
    gPool3p71_pool71_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0140 : BasePool := (.node gPool3p71_pool71_part_0136
    gPool3p71_pool71_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0141 : BasePool := (.node gPool3p71_pool71_part_0133
    gPool3p71_pool71_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0142 : BasePool := (.leaf ⟨((2255, 4970, -4990),
    (-6790, 143, -2926), (-1870, 5474, 4607)), 1, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0143 : BasePool := (.leaf ⟨((5105, -5122, -1546), (4990,
    5329, -1178), (1930, -230, 7135)), 1, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0144 : BasePool := (.node gPool3p71_pool71_part_0142
    gPool3p71_pool71_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0145 : BasePool := (.leaf ⟨((-2353, -754, 6970),
    (-6946, 1247, -2210), (-950, -7250, -1105)), 2, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0146 : BasePool := (.leaf ⟨((6433, -3410, -1294),
    (3230, 6545, -1190), (1694, 470, 7183)), 2, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0147 : BasePool := (.node gPool3p71_pool71_part_0145
    gPool3p71_pool71_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0148 : BasePool := (.node gPool3p71_pool71_part_0144
    gPool3p71_pool71_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0149 : BasePool := (.leaf ⟨((7105, -1190,
    1670), (1798, 6511, -3010), (-986, 3298, 6545)), 2, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0150 : BasePool := (.leaf ⟨((-6287, 166, 3890),
    (1766, -6463, 3130), (3470, 3590, 5455)), 2, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0151 : BasePool := (.node gPool3p71_pool71_part_0149
    gPool3p71_pool71_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0152 : BasePool := (.leaf ⟨((-145, -2290, 7030),
    (-638, 7009, 2270), (-7366, -562, -335)), 2, 4, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0153 : BasePool := (.leaf ⟨((6785, 398, 2914), (1870,
    -6239, -3502), (2270, 3950, -5825)), 2, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0154 : BasePool := (.node gPool3p71_pool71_part_0152
    gPool3p71_pool71_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0155 : BasePool := (.node gPool3p71_pool71_part_0151
    gPool3p71_pool71_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0156 : BasePool := (.node gPool3p71_pool71_part_0148
    gPool3p71_pool71_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0157 : BasePool := (.node gPool3p71_pool71_part_0141
    gPool3p71_pool71_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0158 : BasePool := (.leaf ⟨((1615, 7174, 782), (7030,
    -1745,
    1490), (1630, 418, -7201)), 2, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0159 : BasePool := (.leaf ⟨((-6895,
    2330, -1310), (-2650, -6433, 2506), (-350, 2806, 6833)), 2, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0160 : BasePool := (.node gPool3p71_pool71_part_0158
    gPool3p71_pool71_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0161 : BasePool := (.leaf ⟨((7295,
    -1078, -554), (-1190, -5729, -4522), (230, 4550, -5825)), 2, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0162 : BasePool := (.leaf ⟨((-1105,
    -5746, 4522), (-5230, -2575, -4550), (5110, -3878, -3679)), 2, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0163 : BasePool := (.node gPool3p71_pool71_part_0161
    gPool3p71_pool71_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0164 : BasePool := (.node gPool3p71_pool71_part_0160
    gPool3p71_pool71_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0165 : BasePool := (.leaf ⟨((6785, -2938, -134), (2570,
    5759, 3862), (-1430, -3590, 6305)), 2, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0166 : BasePool := (.leaf ⟨((-7055, 1090, -1930), (2210,
    3953, -5846), (170, -6154, -4097)), 2, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0167 : BasePool := (.node gPool3p71_pool71_part_0165
    gPool3p71_pool71_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0168 : BasePool := (.leaf ⟨((3695, 6230, -1490), (-3430,
    3377, 5614), (5410, -2114, 4577)), 2, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0169 : BasePool := (.leaf ⟨((-6671, -3178, -290), (3130,
    -6385, -2030), (622, -1954, 7105)), 3, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0170 : BasePool := (.node gPool3p71_pool71_part_0168
    gPool3p71_pool71_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0171 : BasePool := (.node gPool3p71_pool71_part_0167
    gPool3p71_pool71_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0172 : BasePool := (.node gPool3p71_pool71_part_0164
    gPool3p71_pool71_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0173 : BasePool := (.leaf ⟨((-769, -6242, 3890), (4930,
    2465, 4930), (-5458, 3106, 3905)), 3, 1, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0174 : BasePool := (.leaf ⟨((3103, 5570, -3746), (-6670,
    2095, -2410), (-754, 4390, 5903)), 3, 2, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0175 : BasePool := (.node gPool3p71_pool71_part_0173
    gPool3p71_pool71_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0176 : BasePool := (.leaf ⟨((1105, 170, -7310), (-4954,
    5455, -622), (5378, 4990, 929)), 3, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0177 : BasePool := (.leaf ⟨((3311, 5410, -3802), (-6398,
    3695, -314), (1670, 3430, 6335)), 3, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0178 : BasePool := (.node gPool3p71_pool71_part_0176
    gPool3p71_pool71_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0179 : BasePool := (.node gPool3p71_pool71_part_0175
    gPool3p71_pool71_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0180 : BasePool := (.leaf ⟨((-5809, 2290, 3962), (238,
    6545,
    -3434), (-4570, -2570, -5215)), 3, 3,
    14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0181 : BasePool := (.leaf ⟨((-145, 7030, -2290), (-7366,
    -335, -562), (-638, 2270, 7009)), 3, 3, 14,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0182 : BasePool := (.node gPool3p71_pool71_part_0180
    gPool3p71_pool71_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0183 : BasePool := (.leaf ⟨((5375, 4762, 1766), (1850,
    559,
    -7138), (-4730, 5630, -785)), 3, 5, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0184 : BasePool := (.leaf ⟨((7105, -1450, 1450), (1190,
    -1343, -7174), (1670, 7126, -1057)), 3, 5, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0185 : BasePool := (.node gPool3p71_pool71_part_0183
    gPool3p71_pool71_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0186 : BasePool := (.node gPool3p71_pool71_part_0182
    gPool3p71_pool71_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0187 : BasePool := (.node gPool3p71_pool71_part_0179
    gPool3p71_pool71_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0188 : BasePool := (.node gPool3p71_pool71_part_0172
    gPool3p71_pool71_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0189 : BasePool := (.node gPool3p71_pool71_part_0157
    gPool3p71_pool71_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0190 : BasePool := (.leaf ⟨((6385, 3722, -254), (1370,
    -1871, 7022),
    (3470, -6110, -2305)), 3, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0191 : BasePool := (.leaf ⟨((-545, 6110, -4130), (-2030,
    3857, 5974), (7090,
    1574, 1393)), 3, 6, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0192 : BasePool := (.node gPool3p71_pool71_part_0190
    gPool3p71_pool71_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0193 : BasePool := (.leaf ⟨((65, -6158, 4094), (6530,
    1969,
    2858), (-3470,
    3590, 5455)), 3, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0194 : BasePool := (.leaf ⟨((-5185, -4586, -2602),
    (-5270,
    4625, 2350), (170, 3502,
    -6511)), 3, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0195 : BasePool := (.node gPool3p71_pool71_part_0193
    gPool3p71_pool71_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0196 : BasePool := (.node gPool3p71_pool71_part_0192
    gPool3p71_pool71_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0197 : BasePool := (.leaf ⟨((4417, 5306, -2650), (106,
    3233,
    6650),
    (5930, -4010, 1855)), 4, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0198 : BasePool := (.leaf ⟨((-3425, -5230, 3950), (4114,
    -5185, -3298),
    (5102, 670, 5311)), 4, 2, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0199 : BasePool := (.node gPool3p71_pool71_part_0197
    gPool3p71_pool71_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0200 : BasePool := (.leaf ⟨((4321, 5630, 2078), (-3422,
    4415, -4846),
    (-4930, 1870, 5185)), 4, 2, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0201 : BasePool := (.leaf ⟨((3983, 6070, -1406), (6230,
    -3905, 790), (-94,
    -1610, -7217)), 4, 2, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0202 : BasePool := (.node gPool3p71_pool71_part_0200
    gPool3p71_pool71_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0203 : BasePool := (.node gPool3p71_pool71_part_0199
    gPool3p71_pool71_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0204 : BasePool := (.node gPool3p71_pool71_part_0196
    gPool3p71_pool71_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0205 : BasePool := (.leaf ⟨((881, 2842, -6770), (-70,
    -6815, -2870), (-7342, 406, -785)), 4, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0206 : BasePool := (.leaf ⟨((6305, 3298, 2014), (-2210,
    6239,
    -3298), (-3170, 2210, 6305)), 4, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0207 : BasePool := (.node gPool3p71_pool71_part_0205
    gPool3p71_pool71_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0208 : BasePool := (.leaf ⟨((7055, 1462, 1666), (-890,
    6959,
    -2338), (-2030, 2030, 6815)), 4, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0209 : BasePool := (.leaf ⟨((3905, 4930, -3890), (4370,
    -5423,
    -2486), (-4510, -986, -5777)), 4, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0210 : BasePool := (.node gPool3p71_pool71_part_0208
    gPool3p71_pool71_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0211 : BasePool := (.node gPool3p71_pool71_part_0207
    gPool3p71_pool71_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0212 : BasePool := (.leaf ⟨((-5105, -5350, 50),
    (-4250, 4097, 4454), (-3250, 3046, -5903)), 4, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0213 : BasePool := (.leaf ⟨((3285, 4356, -4992),
    (-5220, 5133, 1044), (4080, 3060, 5355)), 0, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0214 : BasePool := (.node gPool3p71_pool71_part_0212
    gPool3p71_pool71_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0215 : BasePool := (.leaf ⟨((-1679, -4790,
    -5378), (6022, 2095, -3746), (3950, -5230, 3425)), 1, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0216 : BasePool := (.leaf ⟨((545, 4454, -5878),
    (-6970, -1615, -1870), (-2410, 5678, 4079)), 1, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0217 : BasePool := (.node gPool3p71_pool71_part_0215
    gPool3p71_pool71_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0218 : BasePool := (.node gPool3p71_pool71_part_0214
    gPool3p71_pool71_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0219 : BasePool := (.node gPool3p71_pool71_part_0211
    gPool3p71_pool71_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0220 : BasePool := (.node gPool3p71_pool71_part_0204
    gPool3p71_pool71_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0221 : BasePool := (.leaf ⟨((1055, -2470, 6890), (2470,
    6673, 2014), (-6890, 2014, 1777)), 1, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0222 : BasePool := (.leaf ⟨((2015, 1286, 6998), (6970,
    1105,
    -2210), (-1430, 7198, -911)), 1, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0223 : BasePool := (.node gPool3p71_pool71_part_0221
    gPool3p71_pool71_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0224 : BasePool := (.leaf ⟨((-2095, 3134, 6362), (6830,
    -895, 2690), (1910, 6638, -2641)), 1, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0225 : BasePool := (.leaf ⟨((6305,
    2210, -3170), (-1010, -4913, -5434), (-3730, 5066, -3887)), 2, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0226 : BasePool := (.node gPool3p71_pool71_part_0224
    gPool3p71_pool71_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0227 : BasePool := (.node gPool3p71_pool71_part_0223
    gPool3p71_pool71_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0228 : BasePool := (.leaf ⟨((6145, -1150, 3950), (-3470,
    -5263, 3866), (2210, -5066, -4913)), 4, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0229 : BasePool := (.leaf ⟨((-2095, 5930, 3890), (-170,
    -4097, 6154), (7090, 1654, 1297)), 1, 5, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0230 : BasePool := (.node gPool3p71_pool71_part_0228
    gPool3p71_pool71_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0231 : BasePool := (.leaf ⟨((1055, -4030, 6110), (-6994,
    1265, 2042), (-2158, -6070, -3631)), 1, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0232 : BasePool := (.leaf ⟨((1855, 4010, 5930), (6650,
    -3233, 106), (2650, 5306, -4417)), 4, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0233 : BasePool := (.node gPool3p71_pool71_part_0231
    gPool3p71_pool71_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0234 : BasePool := (.node gPool3p71_pool71_part_0230
    gPool3p71_pool71_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0235 : BasePool := (.node gPool3p71_pool71_part_0227
    gPool3p71_pool71_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0236 : BasePool := (.leaf ⟨((5185, 1462, -5066), (2630,
    5441, 4262), (4570, -4790, 3295)),
    1, 6, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0237 : BasePool := (.leaf ⟨((1583, -5494, 4690), (5494,
    4033, 2870), (-4690, 2870, 4945)), 2, 4,
    16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0238 : BasePool := (.node gPool3p71_pool71_part_0236
    gPool3p71_pool71_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0239 : BasePool := (.leaf ⟨((-4655, 22, -5746), (5590,
    1729,
    -4522), (1330, -7190, -1105)), 2,
    6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0240 : BasePool := (.leaf ⟨((4145, -782, -6074), (3890,
    6001, 1882), (4730, -4250, 3775)), 4, 6, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0241 : BasePool := (.node gPool3p71_pool71_part_0239
    gPool3p71_pool71_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0242 : BasePool := (.node gPool3p71_pool71_part_0238
    gPool3p71_pool71_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0243 : BasePool := (.leaf ⟨((-7183, 1694, -470), (1294,
    6433, 3410), (1190, 3230, -6545)),
    2, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0244 : BasePool := (.leaf ⟨((-1217, 50, -7294), (-2030,
    -7105, 290), (-7006, 2050, 1183)), 4, 3, 5,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0245 : BasePool := (.node gPool3p71_pool71_part_0243
    gPool3p71_pool71_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0246 : BasePool := (.leaf ⟨((5235, 4068, 3276), (-5220,
    3915, 3480), (180, -4776, 5643)), 0, 6, 6,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0247 : BasePool := (.leaf ⟨((5345, -4690, -2030), (-3010,
    -5263, 4234), (-4130, -2234, -5713)), 2, 6, 10,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0248 : BasePool := (.node gPool3p71_pool71_part_0246
    gPool3p71_pool71_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0249 : BasePool := (.node gPool3p71_pool71_part_0245
    gPool3p71_pool71_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0250 : BasePool := (.node gPool3p71_pool71_part_0242
    gPool3p71_pool71_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0251 : BasePool := (.node gPool3p71_pool71_part_0235
    gPool3p71_pool71_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0252 : BasePool := (.node gPool3p71_pool71_part_0220
    gPool3p71_pool71_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0253 : BasePool := (.node gPool3p71_pool71_part_0189
    gPool3p71_pool71_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0254 : BasePool := (.node gPool3p71_pool71_part_0126
    gPool3p71_pool71_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0255 : BasePool := (.leaf ⟨((6145, -3290, 2470),
    (1450, 5887, 4234), (-3850, -3034, 5537)), 1, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0256 : BasePool := (.leaf ⟨((-5311, -3298, 3950), (670,
    5185, 5230), (-5102, 4114, -3425)), 1, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0257 : BasePool := (.node gPool3p71_pool71_part_0255
    gPool3p71_pool71_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0258 : BasePool := (.leaf ⟨((-3247, 5270, 4046),
    (-1610, 3745, -6170), (-6446, -3590, -497)), 1, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0259 : BasePool := (.leaf ⟨((-5567, 4306, -2270),
    (-3694, -5983, -2290), (-3170, -590, 6655)), 1, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0260 : BasePool := (.node gPool3p71_pool71_part_0258
    gPool3p71_pool71_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0261 : BasePool := (.node gPool3p71_pool71_part_0257
    gPool3p71_pool71_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0262 : BasePool := (.leaf ⟨((-3089,
    -6698, 530), (2330, -1615, -6830), (6302, -2686, 2785)), 2, 4, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0263 : BasePool := (.leaf ⟨((4561, 4102,
    4130), (3290, -6145, 2470), (4802, 314, -5615)), 2, 4, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0264 : BasePool := (.node gPool3p71_pool71_part_0262
    gPool3p71_pool71_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0265 : BasePool := (.leaf ⟨((2465, 4118,
    5626), (6970, -1601, -1882), (170, 5930, -4415)), 2, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0266 : BasePool := (.leaf ⟨((2575, 1454, -6778),
    (2270, 6655, 2290), (6550, -2878, 1871)), 4, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0267 : BasePool := (.node gPool3p71_pool71_part_0265
    gPool3p71_pool71_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0268 : BasePool := (.node gPool3p71_pool71_part_0264
    gPool3p71_pool71_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0269 : BasePool := (.node gPool3p71_pool71_part_0261
    gPool3p71_pool71_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0270 : BasePool := (.leaf ⟨((1745, -7174, -418), (7030,
    1615, 1630), (-1490, -782, 7201)), 1, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0271 : BasePool := (.leaf ⟨((6769,
    -1142, 2750), (-2650, -5425, 4270), (1358, -4894, -5375)), 2, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0272 : BasePool := (.node gPool3p71_pool71_part_0270
    gPool3p71_pool71_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0273 : BasePool := (.leaf ⟨((-2465, 6902, 986), (2030,
    1711,
    -6902), (-6670, -2030, -2465)), 4, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0274 : BasePool := (.leaf ⟨((-2273, 6610, -2414), (1310,
    -2095, -6970), (-6914, -2570, -527)), 1, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0275 : BasePool := (.node gPool3p71_pool71_part_0273
    gPool3p71_pool71_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0276 : BasePool := (.node gPool3p71_pool71_part_0272
    gPool3p71_pool71_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0277 : BasePool := (.leaf ⟨((-3745, -6370, 290), (-2414,
    1105, -6902), (5902, -3590, -2639)), 1, 2, 13,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0278 : BasePool := (.leaf ⟨((-4063, -1330, -6034), (5950,
    1105, -4250), (1666, -7190, 463)), 1, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0279 : BasePool := (.node gPool3p71_pool71_part_0277
    gPool3p71_pool71_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0280 : BasePool := (.leaf ⟨((1825, 5770, -4250), (4006,
    2815, 5542), (5942, -3670, -2431)), 1, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0281 : BasePool := (.leaf ⟨((2543, -6250, 3026), (5510,
    -145, -4930), (4226, 3950, 4607)), 1, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0282 : BasePool := (.node gPool3p71_pool71_part_0280
    gPool3p71_pool71_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0283 : BasePool := (.node gPool3p71_pool71_part_0279
    gPool3p71_pool71_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0284 : BasePool := (.node gPool3p71_pool71_part_0276
    gPool3p71_pool71_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0285 : BasePool := (.node gPool3p71_pool71_part_0269
    gPool3p71_pool71_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0286 : BasePool := (.leaf ⟨((401, 5990, -4318), (6518,
    1745,
    3026), (3470, -3970,
    -5185)), 1, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0287 : BasePool := (.leaf ⟨((-3311, -4550, 4798), (-6602,
    2575, -2114), (-370, -5230,
    -5215)), 1, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0288 : BasePool := (.node gPool3p71_pool71_part_0286
    gPool3p71_pool71_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0289 : BasePool := (.leaf ⟨((3313, -6530, -1034), (6610,
    3295, 370), (134, -1090,
    7313)), 1, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0290 : BasePool := (.leaf ⟨((-4097, -5510, 2746), (4250,
    -145, 6050), (-4454, 4930,
    3247)), 1, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0291 : BasePool := (.node gPool3p71_pool71_part_0289
    gPool3p71_pool71_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0292 : BasePool := (.node gPool3p71_pool71_part_0288
    gPool3p71_pool71_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0293 : BasePool := (.leaf ⟨((-3535, -1270, -6370), (3718,
    5551, -3170),
    (5326, -4718, -2015)), 1, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0294 : BasePool := (.leaf ⟨((2015, -6370, 3170), (-3038,
    2209, 6370),
    (-6434, -3038, -2015)), 1, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0295 : BasePool := (.node gPool3p71_pool71_part_0293
    gPool3p71_pool71_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0296 : BasePool := (.leaf ⟨((-1105, 7226, 1118), (-170,
    1105,
    -7310), (-7310, -1118, 1)), 1, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0297 : BasePool := (.leaf ⟨((-1105, -3250, -6550),
    (-7310,
    337, 1066),
    (-170, 6634, -3263)), 1, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0298 : BasePool := (.node gPool3p71_pool71_part_0296
    gPool3p71_pool71_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0299 : BasePool := (.node gPool3p71_pool71_part_0295
    gPool3p71_pool71_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0300 : BasePool := (.node gPool3p71_pool71_part_0292
    gPool3p71_pool71_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0301 : BasePool := (.leaf ⟨((6545, 3374, -682),
    (-1870, 2255, -6790), (-2890, 6182, 2849)), 1, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0302 : BasePool := (.leaf ⟨((-4223, -5150, -3214),
    (-2050, 4895, -5150), (5714, -2050, -4223)), 2, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0303 : BasePool := (.node gPool3p71_pool71_part_0301
    gPool3p71_pool71_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0304 : BasePool := (.leaf ⟨((6545, 3230,
    -1190), (-1826, 5425, 4682), (2918, -3850, 5599)), 2, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0305 : BasePool := (.leaf ⟨((4847, -5110,
    2254), (3850, 895, -6250), (4046, 5270, 3247)), 2, 3, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0306 : BasePool := (.node gPool3p71_pool71_part_0304
    gPool3p71_pool71_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0307 : BasePool := (.node gPool3p71_pool71_part_0303
    gPool3p71_pool71_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0308 : BasePool := (.leaf ⟨((2015,
    -6370, -3170), (-5326, -3535, 3718), (-4718, 1270, -5551)), 2, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0309 : BasePool := (.leaf ⟨((-625,
    4730, 5650), (-1126, -5665, 4618), (7282, -470, 1199)), 2, 3, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0310 : BasePool := (.node gPool3p71_pool71_part_0308
    gPool3p71_pool71_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0311 : BasePool := (.leaf ⟨((-2095, 1310, 6970), (4318,
    6001, 170), (-5626, 4118, -2465)), 2, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0312 : BasePool := (.leaf ⟨((-4465, -3298, -4886),
    (-3170,
    6511, -1498), (4970, 1190, -5345)), 2, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0313 : BasePool := (.node gPool3p71_pool71_part_0311
    gPool3p71_pool71_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0314 : BasePool := (.node gPool3p71_pool71_part_0310
    gPool3p71_pool71_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0315 : BasePool := (.node gPool3p71_pool71_part_0307
    gPool3p71_pool71_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0316 : BasePool := (.node gPool3p71_pool71_part_0300
    gPool3p71_pool71_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0317 : BasePool := (.node gPool3p71_pool71_part_0285
    gPool3p71_pool71_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0318 : BasePool := (.leaf ⟨((-1615, 5678, -4454), (-6830,
    271, 2822), (2330, 4730,
    5185)), 2, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0319 : BasePool := (.leaf ⟨((-4655, -4418, 3674), (-4610,
    49, -5782), (3430, -5930,
    -2785)), 2, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0320 : BasePool := (.node gPool3p71_pool71_part_0318
    gPool3p71_pool71_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0321 : BasePool := (.leaf ⟨((785, -7138, -1766), (5630,
    -559, 4762), (-4730,
    -1850, 5375)), 2, 6, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0322 : BasePool := (.leaf ⟨((-145, 5774, 4618), (-6670,
    -2095, 2410), (3190, -4118,
    5249)), 2, 6, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0323 : BasePool := (.node gPool3p71_pool71_part_0321
    gPool3p71_pool71_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0324 : BasePool := (.node gPool3p71_pool71_part_0320
    gPool3p71_pool71_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0325 : BasePool := (.leaf ⟨((1055, 7190, -1370), (-4090,
    1727, 5914),
    (6070, -86, 4223)), 2, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0326 : BasePool := (.leaf ⟨((-2305, 4010, 5770), (-890,
    5857, -4426), (-6970,
    -2074, -1343)), 2, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0327 : BasePool := (.node gPool3p71_pool71_part_0325
    gPool3p71_pool71_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0328 : BasePool := (.leaf ⟨((-2095, 3746, 6022), (-5230,
    3425, -3950),
    (-4790, -5378, 1679)), 2, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0329 : BasePool := (.leaf ⟨((2465, -3106, -6242), (-4930,
    3905, -3890),
    (4930, 5458, -769)), 2, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0330 : BasePool := (.node gPool3p71_pool71_part_0328
    gPool3p71_pool71_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0331 : BasePool := (.node gPool3p71_pool71_part_0327
    gPool3p71_pool71_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0332 : BasePool := (.node gPool3p71_pool71_part_0324
    gPool3p71_pool71_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0333 : BasePool := (.leaf ⟨((-6785, -1870, -2270),
    (-2686, 1615, 6698), (-1198, 6970, -2161)), 3, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0334 : BasePool := (.leaf ⟨((7265, 1330, -370), (-994,
    6415, 3542), (958, -3430, 6481)), 3, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0335 : BasePool := (.node gPool3p71_pool71_part_0333
    gPool3p71_pool71_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0336 : BasePool := (.leaf ⟨((7105, 2030, -290), (-1954,
    6385, -3178), (-622, 3130, 6671)), 3, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0337 : BasePool := (.leaf ⟨((-4321, -3422, -4930),
    (-5630,
    4415,
    1870), (2078, 4846, -5185)), 3, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0338 : BasePool := (.node gPool3p71_pool71_part_0336
    gPool3p71_pool71_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0339 : BasePool := (.node gPool3p71_pool71_part_0335
    gPool3p71_pool71_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0340 : BasePool := (.leaf ⟨((3247, 4454, 4930),
    (-2746, -4097, 5510), (6050, -4250, -145)), 3, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0341 : BasePool := (.leaf ⟨((-2689, -6698, 1610),
    (-6650, 2975, 1270), (-1798, -986, -7105)), 3, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0342 : BasePool := (.node gPool3p71_pool71_part_0340
    gPool3p71_pool71_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0343 : BasePool := (.leaf ⟨((-175, -6650,
    3230), (-7258, 769, 1190), (-1406, -3142, -6545)), 3, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0344 : BasePool := (.leaf ⟨((3905, -5822, 2354),
    (-4510, -671, 5822), (-4370, -4510, -3905)), 3, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0345 : BasePool := (.node gPool3p71_pool71_part_0343
    gPool3p71_pool71_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0346 : BasePool := (.node gPool3p71_pool71_part_0342
    gPool3p71_pool71_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0347 : BasePool := (.node gPool3p71_pool71_part_0339
    gPool3p71_pool71_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0348 : BasePool := (.node gPool3p71_pool71_part_0332
    gPool3p71_pool71_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0349 : BasePool := (.leaf ⟨((6655, 2834, -1538), (-3170,
    5105, -4310), (-590, 4538, 5809)), 3, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0350 : BasePool := (.leaf ⟨((-4895, -2050, -5150),
    (-5150,
    4223, 3214), (2050, 5714, -4223)), 3, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0351 : BasePool := (.node gPool3p71_pool71_part_0349
    gPool3p71_pool71_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0352 : BasePool := (.leaf ⟨((-145, 7366, 638), (-2630,
    545,
    -6890), (-6910, -362, 2609)), 3, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0353 : BasePool := (.leaf ⟨((-2735, -6334, 2662), (3730,
    -3775, -5150), (5770, -562, 4591)), 3, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0354 : BasePool := (.node gPool3p71_pool71_part_0352
    gPool3p71_pool71_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0355 : BasePool := (.node gPool3p71_pool71_part_0351
    gPool3p71_pool71_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0356 : BasePool := (.leaf ⟨((-3505, 6490, 530), (-3130,
    -2207, 6326), (5710, 2774, 3793)), 3, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0357 : BasePool := (.leaf ⟨((401, -5990, 4318), (-6518,
    1745, 3026), (-3470, -3970, -5185)), 4, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0358 : BasePool := (.node gPool3p71_pool71_part_0356
    gPool3p71_pool71_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0359 : BasePool := (.leaf ⟨((1073, -7250, -986), (7310,
    1105, -170), (314, -950, 7327)), 4, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0360 : BasePool := (.leaf ⟨((175, 3230, 6650), (6574,
    2975,
    -1618), (-3382, 5950, -2801)), 4, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0361 : BasePool := (.node gPool3p71_pool71_part_0359
    gPool3p71_pool71_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0362 : BasePool := (.node gPool3p71_pool71_part_0358
    gPool3p71_pool71_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0363 : BasePool := (.node gPool3p71_pool71_part_0355
    gPool3p71_pool71_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0364 : BasePool := (.leaf ⟨((-6463, -2210, -2834), (3250,
    -1105, -6550), (1534, -6970,
    1937)), 4, 2, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0365 : BasePool := (.leaf ⟨((-3103, -4310, 5146), (-1450,
    -5105, -5150), (6554, -3170,
    1297)), 4, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0366 : BasePool := (.node gPool3p71_pool71_part_0364
    gPool3p71_pool71_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0367 : BasePool := (.leaf ⟨((-6847, -2690, 754), (-1150,
    895, -7250), (2546,
    -6830, -1247)), 4, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0368 : BasePool := (.leaf ⟨((-2353, 6970, 754), (950,
    1105,
    -7250), (-6946, -2210,
    -1247)), 4, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0369 : BasePool := (.node gPool3p71_pool71_part_0367
    gPool3p71_pool71_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0370 : BasePool := (.node gPool3p71_pool71_part_0366
    gPool3p71_pool71_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0371 : BasePool := (.leaf ⟨((769, 6650, -3142), (7258,
    -175,
    1406), (1190,
    -3230, -6545)), 4, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0372 : BasePool := (.leaf ⟨((3793, 6326, 530), (2774,
    -2207,
    6490), (5710, -3130,
    -3505)), 4, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0373 : BasePool := (.node gPool3p71_pool71_part_0371
    gPool3p71_pool71_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0374 : BasePool := (.leaf ⟨((4255, 2210, 5630), (-4030,
    -4097, 4654), (4510,
    -5746, -1153)), 4, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0375 : BasePool := (.leaf ⟨((145, -7030, -2290), (1450,
    2273, -6886), (7250, -314,
    1423)), 4, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0376 : BasePool := (.node gPool3p71_pool71_part_0374
    gPool3p71_pool71_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0377 : BasePool := (.node gPool3p71_pool71_part_0373
    gPool3p71_pool71_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0378 : BasePool := (.node gPool3p71_pool71_part_0370
    gPool3p71_pool71_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0379 : BasePool := (.node gPool3p71_pool71_part_0363
    gPool3p71_pool71_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0380 : BasePool := (.node gPool3p71_pool71_part_0348
    gPool3p71_pool71_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0381 : BasePool := (.node gPool3p71_pool71_part_0317
    gPool3p71_pool71_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0382 : BasePool := (.leaf ⟨((-175, 7258,
    -1406), (6650, 769, 3142), (3230, -1190, -6545)), 4, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0383 : BasePool := (.leaf ⟨((2255, -3374,
    -6182), (1870, 6545, -2890), (6790, -682, 2849)), 4, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0384 : BasePool := (.node gPool3p71_pool71_part_0382
    gPool3p71_pool71_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0385 : BasePool := (.leaf ⟨((785, 3694,
    6358), (-5630, 4415, -1870), (-4730, -4642, 3281)), 4, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0386 : BasePool := (.leaf ⟨((-5105, 4310,
    3170), (1450, -3103, 6554), (5150, 5146, 1297)), 4, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0387 : BasePool := (.node gPool3p71_pool71_part_0385
    gPool3p71_pool71_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0388 : BasePool := (.node gPool3p71_pool71_part_0384
    gPool3p71_pool71_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0389 : BasePool := (.leaf ⟨((-3695, -3430, -5410),
    (-6230,
    3377, 2114), (1490, 5614, -4577)), 4, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0390 : BasePool := (.leaf ⟨((-5345, -3010, 4130), (-4690,
    5263, -2234), (-2030, -4234, -5713)), 4, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0391 : BasePool := (.node gPool3p71_pool71_part_0389
    gPool3p71_pool71_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0392 : BasePool := (.leaf ⟨((1615, -7174, 782), (5270,
    625,
    -5150), (4930, 1682, 5249)), 4, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0393 : BasePool := (.leaf ⟨((145, 4930, 5510), (-7030,
    -1615, 1630), (2290, -5270, 4655)), 2, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0394 : BasePool := (.node gPool3p71_pool71_part_0392
    gPool3p71_pool71_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0395 : BasePool := (.node gPool3p71_pool71_part_0391
    gPool3p71_pool71_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0396 : BasePool := (.node gPool3p71_pool71_part_0388
    gPool3p71_pool71_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0397 : BasePool := (.leaf ⟨((1105, -170, 7310), (7226,
    -1105, -1118), (1118, 7310, 1)), 2, 3, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0398 : BasePool := (.leaf ⟨((6815, -70, -2870), (-406,
    7295,
    -1142), (2842, 1210, 6719)), 2, 3, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0399 : BasePool := (.node gPool3p71_pool71_part_0397
    gPool3p71_pool71_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0400 : BasePool := (.leaf ⟨((-2273, 314, 7030), (6886,
    -1423, 2290), (1450, 7250, 145)), 3, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0401 : BasePool := (.leaf ⟨((1583, -4690, 5494), (4690,
    4945, 2870), (-5494, 2870, 4033)), 2, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0402 : BasePool := (.node gPool3p71_pool71_part_0400
    gPool3p71_pool71_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0403 : BasePool := (.node gPool3p71_pool71_part_0399
    gPool3p71_pool71_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0404 : BasePool := (.leaf ⟨((3103, -5570, 3746), (6670,
    2095, -2410), (754, 4390, 5903)), 2, 3, 5,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0405 : BasePool := (.leaf ⟨((5105, -2834, 4538), (3170,
    6655, 590), (-4310, 1538, 5809)), 3, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0406 : BasePool := (.node gPool3p71_pool71_part_0404
    gPool3p71_pool71_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0407 : BasePool := (.leaf ⟨((-895, -6830, -2690), (-3134,
    -2095, 6362), (-6638, 1910, -2641)), 4, 3, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0408 : BasePool := (.leaf ⟨((-2805, -3960, -5580),
    (-6120,
    4149, 132), (3060, 4668, -4851)), 0, 5, 17,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0409 : BasePool := (.node gPool3p71_pool71_part_0407
    gPool3p71_pool71_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0410 : BasePool := (.node gPool3p71_pool71_part_0406
    gPool3p71_pool71_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0411 : BasePool := (.node gPool3p71_pool71_part_0403
    gPool3p71_pool71_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0412 : BasePool := (.node gPool3p71_pool71_part_0396
    gPool3p71_pool71_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0413 : BasePool := (.leaf ⟨((-2095, 6830, -1910), (-3134,
    895, 6638), (6362,
    2690, 2641)), 2, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0414 : BasePool := (.leaf ⟨((-4975, 4730, -2750), (-2134,
    1745, 6862), (5038, 5410,
    191)), 2, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0415 : BasePool := (.node gPool3p71_pool71_part_0413
    gPool3p71_pool71_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0416 : BasePool := (.leaf ⟨((-3103, -5746, -3470), (-754,
    4097, -6110), (6670,
    -2210, -2305)), 2, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0417 : BasePool := (.leaf ⟨((3281, -6358, 1870), (-6490,
    -3505, -530), (1342,
    -1406, -7135)), 2, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0418 : BasePool := (.node gPool3p71_pool71_part_0416
    gPool3p71_pool71_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0419 : BasePool := (.node gPool3p71_pool71_part_0415
    gPool3p71_pool71_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0420 : BasePool := (.leaf ⟨((-5665, 4618, -1126), (-470,
    1199,
    7282), (4730, 5650, -625)), 3, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0421 : BasePool := (.leaf ⟨((5105, 3250, 4250), (-50,
    5903,
    -4454),
    (-5350, 3046, 4097)), 3, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0422 : BasePool := (.node gPool3p71_pool71_part_0420
    gPool3p71_pool71_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0423 : BasePool := (.leaf ⟨((-6305, 3170, 2210), (-2014,
    -6305,
    3298), (3298, 2210, 6239)), 4, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0424 : BasePool := (.leaf ⟨((-5425, -5006, -442), (3230,
    -2975, -5950),
    (3850, -4558, 4369)), 3, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0425 : BasePool := (.node gPool3p71_pool71_part_0423
    gPool3p71_pool71_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0426 : BasePool := (.node gPool3p71_pool71_part_0422
    gPool3p71_pool71_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0427 : BasePool := (.node gPool3p71_pool71_part_0419
    gPool3p71_pool71_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0428 : BasePool := (.leaf ⟨((-2975, -5950, -3230),
    (-1666, 4063, -5950), (6562, -1666, -2975)), 3, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0429 : BasePool := (.leaf ⟨((-6305, 3730, 1010),
    (-1234, -3775, 6238), (3662, 5150, 3841)), 2, 2, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0430 : BasePool := (.node gPool3p71_pool71_part_0428
    gPool3p71_pool71_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0431 : BasePool := (.leaf ⟨((-5345, 4046, 3122),
    (-2030, 2465, -6670), (-4690, -5678, -671)), 4, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0432 : BasePool := (.leaf ⟨((6545, 3430, -290), (2890,
    -5137, 4466), (1870, -4066, -5887)), 4, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0433 : BasePool := (.node gPool3p71_pool71_part_0431
    gPool3p71_pool71_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0434 : BasePool := (.node gPool3p71_pool71_part_0430
    gPool3p71_pool71_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0435 : BasePool := (.leaf ⟨((-7105, 1450,
    1450), (-290, -5887, 4466), (2030, 4234, 5713)), 4, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0436 : BasePool := (.leaf ⟨((-5105, 5350, -50),
    (4250, 4097, 4454), (3250, 3046, -5903)), 1, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0437 : BasePool := (.node gPool3p71_pool71_part_0435
    gPool3p71_pool71_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0438 : BasePool := (.leaf ⟨((6655, -2270, -2290),
    (3170, 5567, 3694), (590, -4306, 5983)), 2, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0439 : BasePool := (.leaf ⟨((-5215, 4978, 1646), (3230,
    4879, -4522), (-4130, -2470, -5615)), 3, 6, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0440 : BasePool := (.node gPool3p71_pool71_part_0438
    gPool3p71_pool71_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0441 : BasePool := (.node gPool3p71_pool71_part_0437
    gPool3p71_pool71_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0442 : BasePool := (.node gPool3p71_pool71_part_0434
    gPool3p71_pool71_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0443 : BasePool := (.node gPool3p71_pool71_part_0427
    gPool3p71_pool71_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0444 : BasePool := (.node gPool3p71_pool71_part_0412
    gPool3p71_pool71_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0445 : BasePool := (.leaf ⟨((385, 1466, -7238), (7370,
    385,
    470), (470, -7238, -1441)), 3, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0446 : BasePool := (.leaf ⟨((1615, 5270, -4930), (7174,
    -625, 1682), (782, -5150, -5249)), 4, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0447 : BasePool := (.node gPool3p71_pool71_part_0445
    gPool3p71_pool71_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0448 : BasePool := (.leaf ⟨((-4945, -518, -5474), (5110,
    -3151, -4318), (-2030, -6670, 2465)), 4, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0449 : BasePool := (.leaf ⟨((1855, -6766, -2338), (3730,
    2975, -5650), (6110, 238, 4159)), 4, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0450 : BasePool := (.node gPool3p71_pool71_part_0448
    gPool3p71_pool71_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0451 : BasePool := (.node gPool3p71_pool71_part_0447
    gPool3p71_pool71_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0452 : BasePool := (.leaf ⟨((-1855, 682, 7126), (4010,
    -5999, 1618), (5930, 4270, 1135)), 4, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0453 : BasePool := (.leaf ⟨((-2975, -2974, -6082),
    (-3230,
    -5215, 4130), (-5950, 4318, 799)), 4, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0454 : BasePool := (.node gPool3p71_pool71_part_0452
    gPool3p71_pool71_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0455 : BasePool := (.leaf ⟨((-2465, -4046, 5678), (-2030,
    -5345, -4690), (6670, -3122, 671)), 2, 6, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0456 : BasePool := (.leaf ⟨((4255, -5630, 2210), (5930,
    4415, -170), (-1190, 1870, 7055)), 2, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0457 : BasePool := (.node gPool3p71_pool71_part_0455
    gPool3p71_pool71_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0458 : BasePool := (.node gPool3p71_pool71_part_0454
    gPool3p71_pool71_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0459 : BasePool := (.node gPool3p71_pool71_part_0451
    gPool3p71_pool71_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0460 : BasePool := (.leaf ⟨((-3953, 2210, 5846), (1090,
    7055, -1930), (-6154, -170, -4097)), 4, 2,
    3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0461 : BasePool := (.leaf ⟨((-4255, -2210, 5630), (-5458,
    4369, -2410), (-2606, -5542, -4145)), 3, 4, 2,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0462 : BasePool := (.node gPool3p71_pool71_part_0460
    gPool3p71_pool71_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0463 : BasePool := (.leaf ⟨((1539, 2352, -6840), (-7152,
    1539, -1080), (1080, 6840, 2595)), 0, 1, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0464 : BasePool := (.leaf ⟨((1995, -6660, -2520), (-4284,
    -3213, 5100), (-5688, 84, -4725)), 0, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0465 : BasePool := (.node gPool3p71_pool71_part_0463
    gPool3p71_pool71_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0466 : BasePool := (.node gPool3p71_pool71_part_0462
    gPool3p71_pool71_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0467 : BasePool := (.leaf ⟨((7327, 790, 614), (-170,
    5455,
    -4990), (-986, 4930, 5423)), 2, 3, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0468 : BasePool := (.leaf ⟨((5105, 4310, -3170), (-4538,
    5809, 590), (2834, 1538, 6655)), 2, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0469 : BasePool := (.node gPool3p71_pool71_part_0467
    gPool3p71_pool71_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0470 : BasePool := (.leaf ⟨((-4159, -2338, 5650), (-6110,
    1855, -3730), (-238, -6766, -2975)), 2, 4, 15,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0471 : BasePool := (.leaf ⟨((65, 6158, -4094), (-6530,
    1969,
    2858), (3470, 3590, 5455)), 2, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0472 : BasePool := (.node gPool3p71_pool71_part_0470
    gPool3p71_pool71_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0473 : BasePool := (.node gPool3p71_pool71_part_0469
    gPool3p71_pool71_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0474 : BasePool := (.node gPool3p71_pool71_part_0466
    gPool3p71_pool71_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0475 : BasePool := (.node gPool3p71_pool71_part_0459
    gPool3p71_pool71_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0476 : BasePool := (.leaf ⟨((-4255, -5458, -2606), (2210,
    -4369, 5542), (-5630, 2410,
    4145)), 2, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0477 : BasePool := (.leaf ⟨((-1247, 6554, 3190), (4454,
    3247, -4930), (-5770, 1090,
    -4495)), 3, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0478 : BasePool := (.node gPool3p71_pool71_part_0476
    gPool3p71_pool71_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0479 : BasePool := (.leaf ⟨((1105, -6970, -2210), (6694,
    65,
    3142), (-2942, -2470,
    6319)), 3, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0480 : BasePool := (.leaf ⟨((3137, 6370, 2066), (-4990,
    3745, -3970), (-4466, 290, 5887)),
    3, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0481 : BasePool := (.node gPool3p71_pool71_part_0479
    gPool3p71_pool71_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0482 : BasePool := (.node gPool3p71_pool71_part_0478
    gPool3p71_pool71_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0483 : BasePool := (.leaf ⟨((1825, 62, -7166), (-2350,
    6991,
    -538), (6770, 2410,
    1745)), 3, 6, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0484 : BasePool := (.leaf ⟨((5345, 4690, 2030), (3010,
    -5263, 4234), (4130, -2234,
    -5713)), 3, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0485 : BasePool := (.node gPool3p71_pool71_part_0483
    gPool3p71_pool71_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0486 : BasePool := (.leaf ⟨((-5185, -3674, 3782), (-170,
    -5185, -5270), (5270,
    -3782, 3551)), 3, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0487 : BasePool := (.leaf ⟨((-271, -5678, -4730), (-6830,
    -1615, 2330), (-2822,
    4454, -5185)), 4, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0488 : BasePool := (.node gPool3p71_pool71_part_0486
    gPool3p71_pool71_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0489 : BasePool := (.node gPool3p71_pool71_part_0485
    gPool3p71_pool71_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0490 : BasePool := (.node gPool3p71_pool71_part_0482
    gPool3p71_pool71_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0491 : BasePool := (.leaf ⟨((3905, 790, -6230), (-6278,
    671,
    -3850), (154, 7322, 1025)), 4, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0492 : BasePool := (.leaf ⟨((-6607, -926, 3190), (3026,
    -4607, 4930),
    (1370, 5710, 4495)), 4, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0493 : BasePool := (.node gPool3p71_pool71_part_0491
    gPool3p71_pool71_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0494 : BasePool := (.leaf ⟨((-1393, 7150, -1274), (-6110,
    -1855,
    -3730), (-3926, 350, 6257)), 4, 2, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0495 : BasePool := (.leaf ⟨((1729, 7190, -22), (4522,
    -1105,
    -5746),
    (-5590, 1330, -4655)), 4, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0496 : BasePool := (.node gPool3p71_pool71_part_0494
    gPool3p71_pool71_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0497 : BasePool := (.node gPool3p71_pool71_part_0493
    gPool3p71_pool71_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0498 : BasePool := (.leaf ⟨((-2639, 4970, -4798), (1798,
    -4465, -5614), (-6670, -3170, 385)), 4, 3, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0499 : BasePool := (.leaf ⟨((-5903, -3046, -3250), (4454,
    -4097, -4250), (-50, -5350, 5105)), 4, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0500 : BasePool := (.node gPool3p71_pool71_part_0498
    gPool3p71_pool71_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0501 : BasePool := (.leaf ⟨((4367, 5794, -1430),
    (-4706, 4433, 3590), (3670, -1210, 6305)), 4, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0502 : BasePool := (.leaf ⟨((-4223, 6070, 86), (-1370,
    -1055, 7190), (5914, 4090, 1727)), 2, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0503 : BasePool := (.node gPool3p71_pool71_part_0501
    gPool3p71_pool71_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0504 : BasePool := (.node gPool3p71_pool71_part_0500
    gPool3p71_pool71_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0505 : BasePool := (.node gPool3p71_pool71_part_0497
    gPool3p71_pool71_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0506 : BasePool := (.node gPool3p71_pool71_part_0490
    gPool3p71_pool71_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0507 : BasePool := (.node gPool3p71_pool71_part_0475
    gPool3p71_pool71_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0508 : BasePool := (.node gPool3p71_pool71_part_0444
    gPool3p71_pool71_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0509 : BasePool := (.node gPool3p71_pool71_part_0381
    gPool3p71_pool71_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71_part_0510 : BasePool := (.node gPool3p71_pool71_part_0254
    gPool3p71_pool71_part_0509)

/-- Generated certificate root. -/
noncomputable def pool71 : BasePool := gPool3p71_pool71_part_0510

theorem pool71_ok : poolValid 17 29 dirs17 dirs29 pool71 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
