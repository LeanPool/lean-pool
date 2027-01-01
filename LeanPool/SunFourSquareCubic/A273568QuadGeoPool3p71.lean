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
noncomputable abbrev gPool3p71_pool71Part0000 : BasePool := (.leaf ⟨((799, -4130, 6082), (-4318,
    -5215, -2974), (5950, -3230, -2975)), 1, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0001 : BasePool := (.leaf ⟨((1343, -5110, 5174), (-1190,
    -5345, -4970), (7174, 70, -1793)), 1, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0002 : BasePool := (.node gPool3p71_pool71Part0000
    gPool3p71_pool71Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0003 : BasePool := (.leaf ⟨((5521, 4570, 1822), (-2822,
    5185, -4454), (-4030, 2630, 5615)), 1, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0004 : BasePool := (.leaf ⟨((-6385, -3730, -70), (1666,
    -2975,
    6562), (-3338, 5650, 3409)), 1, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0005 : BasePool := (.node gPool3p71_pool71Part0003
    gPool3p71_pool71Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0006 : BasePool := (.node gPool3p71_pool71Part0002
    gPool3p71_pool71Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0007 : BasePool := (.leaf ⟨((5089, 5230, 1198),
    (5198, -5215, 686), (1330, 370, -7265)), 1, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0008 : BasePool := (.leaf ⟨((-2161, 6698, 2270), (6970,
    1615, 1870), (1198, 2686, -6785)), 1, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0009 : BasePool := (.node gPool3p71_pool71Part0007
    gPool3p71_pool71Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0010 : BasePool := (.leaf ⟨((-4369, 5042, -3190), (2210,
    -2305, -6670), (-5542, -4894, -145)), 1, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0011 : BasePool := (.leaf ⟨((-527, 5986, -4310), (-2414,
    -4223, -5570), (-6970, 1010, 2255)), 1, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0012 : BasePool := (.node gPool3p71_pool71Part0010
    gPool3p71_pool71Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0013 : BasePool := (.node gPool3p71_pool71Part0009
    gPool3p71_pool71Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0014 : BasePool := (.node gPool3p71_pool71Part0006
    gPool3p71_pool71Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0015 : BasePool := (.leaf ⟨((-1615,
    -1630, -7030), (-782, 7201, -1490), (7174, 418, -1745)), 1, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0016 : BasePool := (.leaf ⟨((-2095, 6782,
    -2074), (-7090, -1951, 782), (170, 2210, 7055)), 1, 5, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0017 : BasePool := (.node gPool3p71_pool71Part0015
    gPool3p71_pool71Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0018 : BasePool := (.leaf ⟨((7105, 1450,
    1450), (-1270, 7217, -994), (-1610, 706, 7183)), 1, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0019 : BasePool := (.leaf ⟨((6655, -470, 3190),
    (1430, -6127, -3886), (2890, 4114, -5423)), 1, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0020 : BasePool := (.node gPool3p71_pool71Part0018
    gPool3p71_pool71Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0021 : BasePool := (.node gPool3p71_pool71Part0017
    gPool3p71_pool71Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0022 : BasePool := (.leaf ⟨((-5105,
    -3170, -4310), (-5150, 1297, 5146), (-1450, 6554, -3103)), 1, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0023 : BasePool := (.leaf ⟨((1105,
    -7310, 170), (1118, -1, -7310), (7226, 1118, 1105)), 2, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0024 : BasePool := (.node gPool3p71_pool71Part0022
    gPool3p71_pool71Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0025 : BasePool := (.leaf ⟨((-5983,
    590, 4306), (-2290, -6655, -2270), (3694, -3170, 5567)), 2, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0026 : BasePool := (.leaf ⟨((-5999, -2030,
    3818), (4318, -2465, 5474), (-230, 6670, 3185)), 2, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0027 : BasePool := (.node gPool3p71_pool71Part0025
    gPool3p71_pool71Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0028 : BasePool := (.node gPool3p71_pool71Part0024
    gPool3p71_pool71Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0029 : BasePool := (.node gPool3p71_pool71Part0021
    gPool3p71_pool71Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0030 : BasePool := (.node gPool3p71_pool71Part0014
    gPool3p71_pool71Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0031 : BasePool := (.leaf ⟨((-2465, -2030, -6670), (4046,
    5345, -3122), (5678, -4690, -671)), 2, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0032 : BasePool := (.leaf ⟨((-5279, -1610, 4922), (4922,
    -3745, 4054), (1610, 6170, 3745)), 2, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0033 : BasePool := (.node gPool3p71_pool71Part0031
    gPool3p71_pool71Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0034 : BasePool := (.leaf ⟨((-5423, 3190, -3886), (-2890,
    -6655, -1430), (-4114, 470, 6127)), 2, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0035 : BasePool := (.leaf ⟨((7055, 2030, -890), (1666,
    -6815, -2338), (-1462, 2030, -6959)), 2, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0036 : BasePool := (.node gPool3p71_pool71Part0034
    gPool3p71_pool71Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0037 : BasePool := (.node gPool3p71_pool71Part0033
    gPool3p71_pool71Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0038 : BasePool := (.leaf ⟨((3281, -6490, 1342), (6358,
    3505, 1406), (-1870, 530, 7135)), 2, 3, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0039 : BasePool := (.leaf ⟨((6511, -502, -3470), (170,
    -7265, 1370), (-3502, -1286, -6385)), 3, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0040 : BasePool := (.node gPool3p71_pool71Part0038
    gPool3p71_pool71Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0041 : BasePool := (.leaf ⟨((1615, -1870, 6970), (2686,
    6785, 1198), (-6698, 2270, 2161)), 3, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0042 : BasePool := (.leaf ⟨((-3679, -3878, -5110), (4550,
    2575, -5230), (4522, -5746, 1105)), 3, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0043 : BasePool := (.node gPool3p71_pool71Part0041
    gPool3p71_pool71Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0044 : BasePool := (.node gPool3p71_pool71Part0040
    gPool3p71_pool71Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0045 : BasePool := (.node gPool3p71_pool71Part0037
    gPool3p71_pool71Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0046 : BasePool := (.leaf ⟨((-6127, 3886, 1430), (4114,
    5423, 2890), (470, 3190, -6655)), 3,
    4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0047 : BasePool := (.leaf ⟨((-145, -590, 7370), (3422,
    6529,
    590), (-6554, 3422, 145)), 3, 4, 16,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0048 : BasePool := (.node gPool3p71_pool71Part0046
    gPool3p71_pool71Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0049 : BasePool := (.leaf ⟨((-7055, -2074, -782), (170,
    2095, -7090), (2210, -6782, -1951)), 3, 5,
    18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0050 : BasePool := (.leaf ⟨((1297, 3170, 6554), (-5150,
    5105, -1450), (-5146, -4310, 3103)), 4, 3, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0051 : BasePool := (.node gPool3p71_pool71Part0049
    gPool3p71_pool71Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0052 : BasePool := (.node gPool3p71_pool71Part0048
    gPool3p71_pool71Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0053 : BasePool := (.leaf ⟨((-1855, 4570, -5510), (-4406,
    -5215, -2842), (-5642, 2570,
    4031)), 4, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0054 : BasePool := (.leaf ⟨((5185, -4930, -1870), (2078,
    4321, -5630), (4846, 3422, 4415)),
    4, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0055 : BasePool := (.node gPool3p71_pool71Part0053
    gPool3p71_pool71Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0056 : BasePool := (.leaf ⟨((1025, -4270, 5950), (3850,
    5425, 3230), (-6230, 2650, 2975)),
    2, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0057 : BasePool := (.leaf ⟨((1025, 4270, -5950), (-3850,
    5425, 3230), (6230, 2650, 2975)), 3, 0, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0058 : BasePool := (.node gPool3p71_pool71Part0056
    gPool3p71_pool71Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0059 : BasePool := (.node gPool3p71_pool71Part0055
    gPool3p71_pool71Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0060 : BasePool := (.node gPool3p71_pool71Part0052
    gPool3p71_pool71Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0061 : BasePool := (.node gPool3p71_pool71Part0045
    gPool3p71_pool71Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0062 : BasePool := (.node gPool3p71_pool71Part0030
    gPool3p71_pool71Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0063 : BasePool := (.leaf ⟨((-1855, -7150, -350), (-1870,
    833,
    -7106), (6910, -1694, -2017)), 2, 5, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0064 : BasePool := (.leaf ⟨((-4577, 2114, -5410), (5614,
    3377,
    -3430), (1490, -6230, -3695)), 4, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0065 : BasePool := (.node gPool3p71_pool71Part0063
    gPool3p71_pool71Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0066 : BasePool := (.leaf ⟨((-4031, 2030, 5858), (1742,
    -6335, 3394), (5950, 3230, 2975)), 4, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0067 : BasePool := (.leaf ⟨((-4159, 3562, -4970), (-3430,
    -6335,
    -1670), (-5062, 1366, 5215)), 4, 4, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0068 : BasePool := (.node gPool3p71_pool71Part0066
    gPool3p71_pool71Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0069 : BasePool := (.node gPool3p71_pool71Part0065
    gPool3p71_pool71Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0070 : BasePool := (.leaf ⟨((-1855, -7126, 682),
    (-5930, 1135, -4270), (4010, -1618, -5999)), 2, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0071 : BasePool := (.leaf ⟨((527, 986, 7310), (-5014,
    5423, -370), (-5410, -4930, 1055)), 1, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0072 : BasePool := (.node gPool3p71_pool71Part0070
    gPool3p71_pool71Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0073 : BasePool := (.leaf ⟨((1729, 4522, 5590), (-7190,
    1105, 1330), (-22, -5746, 4655)), 1, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0074 : BasePool := (.leaf ⟨((-1519, 6758, -2590), (-4250,
    -2975,
    -5270), (-5858, 406, 4495)), 1, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0075 : BasePool := (.node gPool3p71_pool71Part0073
    gPool3p71_pool71Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0076 : BasePool := (.node gPool3p71_pool71Part0072
    gPool3p71_pool71Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0077 : BasePool := (.node gPool3p71_pool71Part0069
    gPool3p71_pool71Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0078 : BasePool := (.leaf ⟨((833, 7106,
    -1870), (1694, -2017, -6910), (-7150, 350, -1855)), 1, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0079 : BasePool := (.leaf ⟨((-2927, 6286,
    -2570), (-6686, -2177, 2290), (1190, 3230, 6545)), 1, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0080 : BasePool := (.node gPool3p71_pool71Part0078
    gPool3p71_pool71Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0081 : BasePool := (.leaf ⟨((1727,
    2686, -6670), (-3886, -5423, -3190), (-6050, 4250, 145)), 3, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0082 : BasePool := (.leaf ⟨((6991, -2350,
    -538), (62, 1825, -7166), (2410, 6770, 1745)), 4, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0083 : BasePool := (.node gPool3p71_pool71Part0081
    gPool3p71_pool71Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0084 : BasePool := (.node gPool3p71_pool71Part0080
    gPool3p71_pool71Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0085 : BasePool := (.leaf ⟨((7327,
    -614, 790), (-986, -5423, 4930), (170, -4990, -5455)), 1, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0086 : BasePool := (.leaf ⟨((-3841, 2438,
    -5830), (-5830, 1265, 4370), (2438, 6866, 1265)), 1, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0087 : BasePool := (.node gPool3p71_pool71Part0085
    gPool3p71_pool71Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0088 : BasePool := (.leaf ⟨((3247, 4930,
    4454), (-6050, 145, 4250), (2746, -5510, 4097)), 2, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0089 : BasePool := (.leaf ⟨((-6239, 3950, -398),
    (-3502, -5825, -2914), (-1870, -2270, 6785)), 3, 3, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0090 : BasePool := (.node gPool3p71_pool71Part0088
    gPool3p71_pool71Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0091 : BasePool := (.node gPool3p71_pool71Part0087
    gPool3p71_pool71Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0092 : BasePool := (.node gPool3p71_pool71Part0084
    gPool3p71_pool71Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0093 : BasePool := (.node gPool3p71_pool71Part0077
    gPool3p71_pool71Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0094 : BasePool := (.leaf ⟨((4945, -5110, -2030), (518,
    3151, -6670), (5474, 4318, 2465)), 3, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0095 : BasePool := (.leaf ⟨((-2689, 6802, -1090), (6830,
    2785, 530), (898, -814, -7295)), 3, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0096 : BasePool := (.node gPool3p71_pool71Part0094
    gPool3p71_pool71Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0097 : BasePool := (.leaf ⟨((1135, -442, 7294), (5930,
    4369,
    -658), (-4270, 5950, 1025)), 3, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0098 : BasePool := (.leaf ⟨((383,
    2606, 6910), (-1406, -6767, 2630), (7250, -1450, 145)), 2, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0099 : BasePool := (.node gPool3p71_pool71Part0097
    gPool3p71_pool71Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0100 : BasePool := (.node gPool3p71_pool71Part0096
    gPool3p71_pool71Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0101 : BasePool := (.leaf ⟨((2691, -1512, 6720), (1512,
    -6909, -2160), (6720, 2160, -2205)), 0, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0102 : BasePool := (.leaf ⟨((-3617, 1594, 6250), (-5606,
    2767, -3950), (-3190, -6670, -145)), 1, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0103 : BasePool := (.node gPool3p71_pool71Part0101
    gPool3p71_pool71Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0104 : BasePool := (.leaf ⟨((-6511, -1498, 3170), (1190,
    5345, 4970), (-3298, 4886, -4465)), 1, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0105 : BasePool := (.leaf ⟨((-5423, 3190, 3886), (-4250,
    145, -6050), (-2686, -6670, 1727)), 1, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0106 : BasePool := (.node gPool3p71_pool71Part0104
    gPool3p71_pool71Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0107 : BasePool := (.node gPool3p71_pool71Part0103
    gPool3p71_pool71Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0108 : BasePool := (.node gPool3p71_pool71Part0100
    gPool3p71_pool71Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0109 : BasePool := (.leaf ⟨((5375, 2750, -4270), (-1358,
    6769, 2650), (4894, -1142, 5425)),
    1, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0110 : BasePool := (.leaf ⟨((-2767, 5606, 3950), (-1594,
    3617, -6250), (-6670, -3190, -145)), 1, 4,
    13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0111 : BasePool := (.node gPool3p71_pool71Part0109
    gPool3p71_pool71Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0112 : BasePool := (.leaf ⟨((2609, 638, 6890), (-6910,
    -145,
    2630), (362, -7366, 545)), 1, 4,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0113 : BasePool := (.leaf ⟨((2975, -6230, -2650), (-6154,
    -3695, 1778), (-2822, 1490, -6671)), 3, 2, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0114 : BasePool := (.node gPool3p71_pool71Part0112
    gPool3p71_pool71Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0115 : BasePool := (.node gPool3p71_pool71Part0111
    gPool3p71_pool71Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0116 : BasePool := (.leaf ⟨((-4097, -6154, 170), (1654,
    -1297, -7090), (5930, -3890, 2095)),
    4, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0117 : BasePool := (.leaf ⟨((-3617, 5606, 3190), (-1594,
    2767, -6670), (-6250, -3950, -145)), 3, 4,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0118 : BasePool := (.node gPool3p71_pool71Part0116
    gPool3p71_pool71Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0119 : BasePool := (.leaf ⟨((-1265, -4030, 6070), (6994,
    1055, 2158), (-2042, 6110, 3631)), 3, 3,
    7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0120 : BasePool := (.leaf ⟨((1583, 4690, -5494), (-4690,
    4945, 2870), (5494, 2870, 4033)), 3, 3, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0121 : BasePool := (.node gPool3p71_pool71Part0119
    gPool3p71_pool71Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0122 : BasePool := (.node gPool3p71_pool71Part0118
    gPool3p71_pool71Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0123 : BasePool := (.node gPool3p71_pool71Part0115
    gPool3p71_pool71Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0124 : BasePool := (.node gPool3p71_pool71Part0108
    gPool3p71_pool71Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0125 : BasePool := (.node gPool3p71_pool71Part0093
    gPool3p71_pool71Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0126 : BasePool := (.node gPool3p71_pool71Part0062
    gPool3p71_pool71Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0127 : BasePool := (.leaf ⟨((-3695, 3430, 5410), (-314,
    -6335, 3802), (6398, 1670, 3311)), 1, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0128 : BasePool := (.leaf ⟨((-1941, 2988, 6480), (4212,
    -4941,
    3540), (5760, 4620, -405)), 0, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0129 : BasePool := (.node gPool3p71_pool71Part0127
    gPool3p71_pool71Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0130 : BasePool := (.leaf ⟨((209, 2462, -6970), (-4370,
    5665,
    1870), (5962, 4066, 1615)), 1, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0131 : BasePool := (.leaf ⟨((-6161, -698, 4030), (4090,
    -1055, 6070),
    (2, 7286, 1265)), 1, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0132 : BasePool := (.node gPool3p71_pool71Part0130
    gPool3p71_pool71Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0133 : BasePool := (.node gPool3p71_pool71Part0129
    gPool3p71_pool71Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0134 : BasePool := (.leaf ⟨((-2177, -6686, 2290), (6286,
    -2927,
    -2570), (3230, 1190, 6545)), 1, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0135 : BasePool := (.leaf ⟨((-5999, 4270, 682), (-1618,
    -1135, -7126),
    (-4010, -5930, 1855)), 1, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0136 : BasePool := (.node gPool3p71_pool71Part0134
    gPool3p71_pool71Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0137 : BasePool := (.leaf ⟨((-3295, -1090, 6530), (-6242,
    -1919,
    -3470), (2206, -7058, -65)), 1, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0138 : BasePool := (.leaf ⟨((-2975, -2822, 6154), (6650,
    -2479, 2078),
    (1270, 6370, 3535)), 1, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0139 : BasePool := (.node gPool3p71_pool71Part0137
    gPool3p71_pool71Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0140 : BasePool := (.node gPool3p71_pool71Part0136
    gPool3p71_pool71Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0141 : BasePool := (.node gPool3p71_pool71Part0133
    gPool3p71_pool71Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0142 : BasePool := (.leaf ⟨((2255, 4970, -4990),
    (-6790, 143, -2926), (-1870, 5474, 4607)), 1, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0143 : BasePool := (.leaf ⟨((5105, -5122, -1546), (4990,
    5329, -1178), (1930, -230, 7135)), 1, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0144 : BasePool := (.node gPool3p71_pool71Part0142
    gPool3p71_pool71Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0145 : BasePool := (.leaf ⟨((-2353, -754, 6970),
    (-6946, 1247, -2210), (-950, -7250, -1105)), 2, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0146 : BasePool := (.leaf ⟨((6433, -3410, -1294),
    (3230, 6545, -1190), (1694, 470, 7183)), 2, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0147 : BasePool := (.node gPool3p71_pool71Part0145
    gPool3p71_pool71Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0148 : BasePool := (.node gPool3p71_pool71Part0144
    gPool3p71_pool71Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0149 : BasePool := (.leaf ⟨((7105, -1190,
    1670), (1798, 6511, -3010), (-986, 3298, 6545)), 2, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0150 : BasePool := (.leaf ⟨((-6287, 166, 3890),
    (1766, -6463, 3130), (3470, 3590, 5455)), 2, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0151 : BasePool := (.node gPool3p71_pool71Part0149
    gPool3p71_pool71Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0152 : BasePool := (.leaf ⟨((-145, -2290, 7030),
    (-638, 7009, 2270), (-7366, -562, -335)), 2, 4, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0153 : BasePool := (.leaf ⟨((6785, 398, 2914), (1870,
    -6239, -3502), (2270, 3950, -5825)), 2, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0154 : BasePool := (.node gPool3p71_pool71Part0152
    gPool3p71_pool71Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0155 : BasePool := (.node gPool3p71_pool71Part0151
    gPool3p71_pool71Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0156 : BasePool := (.node gPool3p71_pool71Part0148
    gPool3p71_pool71Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0157 : BasePool := (.node gPool3p71_pool71Part0141
    gPool3p71_pool71Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0158 : BasePool := (.leaf ⟨((1615, 7174, 782), (7030,
    -1745,
    1490), (1630, 418, -7201)), 2, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0159 : BasePool := (.leaf ⟨((-6895,
    2330, -1310), (-2650, -6433, 2506), (-350, 2806, 6833)), 2, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0160 : BasePool := (.node gPool3p71_pool71Part0158
    gPool3p71_pool71Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0161 : BasePool := (.leaf ⟨((7295,
    -1078, -554), (-1190, -5729, -4522), (230, 4550, -5825)), 2, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0162 : BasePool := (.leaf ⟨((-1105,
    -5746, 4522), (-5230, -2575, -4550), (5110, -3878, -3679)), 2, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0163 : BasePool := (.node gPool3p71_pool71Part0161
    gPool3p71_pool71Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0164 : BasePool := (.node gPool3p71_pool71Part0160
    gPool3p71_pool71Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0165 : BasePool := (.leaf ⟨((6785, -2938, -134), (2570,
    5759, 3862), (-1430, -3590, 6305)), 2, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0166 : BasePool := (.leaf ⟨((-7055, 1090, -1930), (2210,
    3953, -5846), (170, -6154, -4097)), 2, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0167 : BasePool := (.node gPool3p71_pool71Part0165
    gPool3p71_pool71Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0168 : BasePool := (.leaf ⟨((3695, 6230, -1490), (-3430,
    3377, 5614), (5410, -2114, 4577)), 2, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0169 : BasePool := (.leaf ⟨((-6671, -3178, -290), (3130,
    -6385, -2030), (622, -1954, 7105)), 3, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0170 : BasePool := (.node gPool3p71_pool71Part0168
    gPool3p71_pool71Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0171 : BasePool := (.node gPool3p71_pool71Part0167
    gPool3p71_pool71Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0172 : BasePool := (.node gPool3p71_pool71Part0164
    gPool3p71_pool71Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0173 : BasePool := (.leaf ⟨((-769, -6242, 3890), (4930,
    2465, 4930), (-5458, 3106, 3905)), 3, 1, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0174 : BasePool := (.leaf ⟨((3103, 5570, -3746), (-6670,
    2095, -2410), (-754, 4390, 5903)), 3, 2, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0175 : BasePool := (.node gPool3p71_pool71Part0173
    gPool3p71_pool71Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0176 : BasePool := (.leaf ⟨((1105, 170, -7310), (-4954,
    5455, -622), (5378, 4990, 929)), 3, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0177 : BasePool := (.leaf ⟨((3311, 5410, -3802), (-6398,
    3695, -314), (1670, 3430, 6335)), 3, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0178 : BasePool := (.node gPool3p71_pool71Part0176
    gPool3p71_pool71Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0179 : BasePool := (.node gPool3p71_pool71Part0175
    gPool3p71_pool71Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0180 : BasePool := (.leaf ⟨((-5809, 2290, 3962), (238,
    6545,
    -3434), (-4570, -2570, -5215)), 3, 3,
    14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0181 : BasePool := (.leaf ⟨((-145, 7030, -2290), (-7366,
    -335, -562), (-638, 2270, 7009)), 3, 3, 14,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0182 : BasePool := (.node gPool3p71_pool71Part0180
    gPool3p71_pool71Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0183 : BasePool := (.leaf ⟨((5375, 4762, 1766), (1850,
    559,
    -7138), (-4730, 5630, -785)), 3, 5, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0184 : BasePool := (.leaf ⟨((7105, -1450, 1450), (1190,
    -1343, -7174), (1670, 7126, -1057)), 3, 5, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0185 : BasePool := (.node gPool3p71_pool71Part0183
    gPool3p71_pool71Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0186 : BasePool := (.node gPool3p71_pool71Part0182
    gPool3p71_pool71Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0187 : BasePool := (.node gPool3p71_pool71Part0179
    gPool3p71_pool71Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0188 : BasePool := (.node gPool3p71_pool71Part0172
    gPool3p71_pool71Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0189 : BasePool := (.node gPool3p71_pool71Part0157
    gPool3p71_pool71Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0190 : BasePool := (.leaf ⟨((6385, 3722, -254), (1370,
    -1871, 7022),
    (3470, -6110, -2305)), 3, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0191 : BasePool := (.leaf ⟨((-545, 6110, -4130), (-2030,
    3857, 5974), (7090,
    1574, 1393)), 3, 6, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0192 : BasePool := (.node gPool3p71_pool71Part0190
    gPool3p71_pool71Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0193 : BasePool := (.leaf ⟨((65, -6158, 4094), (6530,
    1969,
    2858), (-3470,
    3590, 5455)), 3, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0194 : BasePool := (.leaf ⟨((-5185, -4586, -2602),
    (-5270,
    4625, 2350), (170, 3502,
    -6511)), 3, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0195 : BasePool := (.node gPool3p71_pool71Part0193
    gPool3p71_pool71Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0196 : BasePool := (.node gPool3p71_pool71Part0192
    gPool3p71_pool71Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0197 : BasePool := (.leaf ⟨((4417, 5306, -2650), (106,
    3233,
    6650),
    (5930, -4010, 1855)), 4, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0198 : BasePool := (.leaf ⟨((-3425, -5230, 3950), (4114,
    -5185, -3298),
    (5102, 670, 5311)), 4, 2, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0199 : BasePool := (.node gPool3p71_pool71Part0197
    gPool3p71_pool71Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0200 : BasePool := (.leaf ⟨((4321, 5630, 2078), (-3422,
    4415, -4846),
    (-4930, 1870, 5185)), 4, 2, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0201 : BasePool := (.leaf ⟨((3983, 6070, -1406), (6230,
    -3905, 790), (-94,
    -1610, -7217)), 4, 2, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0202 : BasePool := (.node gPool3p71_pool71Part0200
    gPool3p71_pool71Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0203 : BasePool := (.node gPool3p71_pool71Part0199
    gPool3p71_pool71Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0204 : BasePool := (.node gPool3p71_pool71Part0196
    gPool3p71_pool71Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0205 : BasePool := (.leaf ⟨((881, 2842, -6770), (-70,
    -6815, -2870), (-7342, 406, -785)), 4, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0206 : BasePool := (.leaf ⟨((6305, 3298, 2014), (-2210,
    6239,
    -3298), (-3170, 2210, 6305)), 4, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0207 : BasePool := (.node gPool3p71_pool71Part0205
    gPool3p71_pool71Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0208 : BasePool := (.leaf ⟨((7055, 1462, 1666), (-890,
    6959,
    -2338), (-2030, 2030, 6815)), 4, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0209 : BasePool := (.leaf ⟨((3905, 4930, -3890), (4370,
    -5423,
    -2486), (-4510, -986, -5777)), 4, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0210 : BasePool := (.node gPool3p71_pool71Part0208
    gPool3p71_pool71Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0211 : BasePool := (.node gPool3p71_pool71Part0207
    gPool3p71_pool71Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0212 : BasePool := (.leaf ⟨((-5105, -5350, 50),
    (-4250, 4097, 4454), (-3250, 3046, -5903)), 4, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0213 : BasePool := (.leaf ⟨((3285, 4356, -4992),
    (-5220, 5133, 1044), (4080, 3060, 5355)), 0, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0214 : BasePool := (.node gPool3p71_pool71Part0212
    gPool3p71_pool71Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0215 : BasePool := (.leaf ⟨((-1679, -4790,
    -5378), (6022, 2095, -3746), (3950, -5230, 3425)), 1, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0216 : BasePool := (.leaf ⟨((545, 4454, -5878),
    (-6970, -1615, -1870), (-2410, 5678, 4079)), 1, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0217 : BasePool := (.node gPool3p71_pool71Part0215
    gPool3p71_pool71Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0218 : BasePool := (.node gPool3p71_pool71Part0214
    gPool3p71_pool71Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0219 : BasePool := (.node gPool3p71_pool71Part0211
    gPool3p71_pool71Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0220 : BasePool := (.node gPool3p71_pool71Part0204
    gPool3p71_pool71Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0221 : BasePool := (.leaf ⟨((1055, -2470, 6890), (2470,
    6673, 2014), (-6890, 2014, 1777)), 1, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0222 : BasePool := (.leaf ⟨((2015, 1286, 6998), (6970,
    1105,
    -2210), (-1430, 7198, -911)), 1, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0223 : BasePool := (.node gPool3p71_pool71Part0221
    gPool3p71_pool71Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0224 : BasePool := (.leaf ⟨((-2095, 3134, 6362), (6830,
    -895, 2690), (1910, 6638, -2641)), 1, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0225 : BasePool := (.leaf ⟨((6305,
    2210, -3170), (-1010, -4913, -5434), (-3730, 5066, -3887)), 2, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0226 : BasePool := (.node gPool3p71_pool71Part0224
    gPool3p71_pool71Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0227 : BasePool := (.node gPool3p71_pool71Part0223
    gPool3p71_pool71Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0228 : BasePool := (.leaf ⟨((6145, -1150, 3950), (-3470,
    -5263, 3866), (2210, -5066, -4913)), 4, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0229 : BasePool := (.leaf ⟨((-2095, 5930, 3890), (-170,
    -4097, 6154), (7090, 1654, 1297)), 1, 5, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0230 : BasePool := (.node gPool3p71_pool71Part0228
    gPool3p71_pool71Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0231 : BasePool := (.leaf ⟨((1055, -4030, 6110), (-6994,
    1265, 2042), (-2158, -6070, -3631)), 1, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0232 : BasePool := (.leaf ⟨((1855, 4010, 5930), (6650,
    -3233, 106), (2650, 5306, -4417)), 4, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0233 : BasePool := (.node gPool3p71_pool71Part0231
    gPool3p71_pool71Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0234 : BasePool := (.node gPool3p71_pool71Part0230
    gPool3p71_pool71Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0235 : BasePool := (.node gPool3p71_pool71Part0227
    gPool3p71_pool71Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0236 : BasePool := (.leaf ⟨((5185, 1462, -5066), (2630,
    5441, 4262), (4570, -4790, 3295)),
    1, 6, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0237 : BasePool := (.leaf ⟨((1583, -5494, 4690), (5494,
    4033, 2870), (-4690, 2870, 4945)), 2, 4,
    16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0238 : BasePool := (.node gPool3p71_pool71Part0236
    gPool3p71_pool71Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0239 : BasePool := (.leaf ⟨((-4655, 22, -5746), (5590,
    1729,
    -4522), (1330, -7190, -1105)), 2,
    6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0240 : BasePool := (.leaf ⟨((4145, -782, -6074), (3890,
    6001, 1882), (4730, -4250, 3775)), 4, 6, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0241 : BasePool := (.node gPool3p71_pool71Part0239
    gPool3p71_pool71Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0242 : BasePool := (.node gPool3p71_pool71Part0238
    gPool3p71_pool71Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0243 : BasePool := (.leaf ⟨((-7183, 1694, -470), (1294,
    6433, 3410), (1190, 3230, -6545)),
    2, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0244 : BasePool := (.leaf ⟨((-1217, 50, -7294), (-2030,
    -7105, 290), (-7006, 2050, 1183)), 4, 3, 5,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0245 : BasePool := (.node gPool3p71_pool71Part0243
    gPool3p71_pool71Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0246 : BasePool := (.leaf ⟨((5235, 4068, 3276), (-5220,
    3915, 3480), (180, -4776, 5643)), 0, 6, 6,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0247 : BasePool := (.leaf ⟨((5345, -4690, -2030), (-3010,
    -5263, 4234), (-4130, -2234, -5713)), 2, 6, 10,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0248 : BasePool := (.node gPool3p71_pool71Part0246
    gPool3p71_pool71Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0249 : BasePool := (.node gPool3p71_pool71Part0245
    gPool3p71_pool71Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0250 : BasePool := (.node gPool3p71_pool71Part0242
    gPool3p71_pool71Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0251 : BasePool := (.node gPool3p71_pool71Part0235
    gPool3p71_pool71Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0252 : BasePool := (.node gPool3p71_pool71Part0220
    gPool3p71_pool71Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0253 : BasePool := (.node gPool3p71_pool71Part0189
    gPool3p71_pool71Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0254 : BasePool := (.node gPool3p71_pool71Part0126
    gPool3p71_pool71Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0255 : BasePool := (.leaf ⟨((6145, -3290, 2470),
    (1450, 5887, 4234), (-3850, -3034, 5537)), 1, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0256 : BasePool := (.leaf ⟨((-5311, -3298, 3950), (670,
    5185, 5230), (-5102, 4114, -3425)), 1, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0257 : BasePool := (.node gPool3p71_pool71Part0255
    gPool3p71_pool71Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0258 : BasePool := (.leaf ⟨((-3247, 5270, 4046),
    (-1610, 3745, -6170), (-6446, -3590, -497)), 1, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0259 : BasePool := (.leaf ⟨((-5567, 4306, -2270),
    (-3694, -5983, -2290), (-3170, -590, 6655)), 1, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0260 : BasePool := (.node gPool3p71_pool71Part0258
    gPool3p71_pool71Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0261 : BasePool := (.node gPool3p71_pool71Part0257
    gPool3p71_pool71Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0262 : BasePool := (.leaf ⟨((-3089,
    -6698, 530), (2330, -1615, -6830), (6302, -2686, 2785)), 2, 4, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0263 : BasePool := (.leaf ⟨((4561, 4102,
    4130), (3290, -6145, 2470), (4802, 314, -5615)), 2, 4, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0264 : BasePool := (.node gPool3p71_pool71Part0262
    gPool3p71_pool71Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0265 : BasePool := (.leaf ⟨((2465, 4118,
    5626), (6970, -1601, -1882), (170, 5930, -4415)), 2, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0266 : BasePool := (.leaf ⟨((2575, 1454, -6778),
    (2270, 6655, 2290), (6550, -2878, 1871)), 4, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0267 : BasePool := (.node gPool3p71_pool71Part0265
    gPool3p71_pool71Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0268 : BasePool := (.node gPool3p71_pool71Part0264
    gPool3p71_pool71Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0269 : BasePool := (.node gPool3p71_pool71Part0261
    gPool3p71_pool71Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0270 : BasePool := (.leaf ⟨((1745, -7174, -418), (7030,
    1615, 1630), (-1490, -782, 7201)), 1, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0271 : BasePool := (.leaf ⟨((6769,
    -1142, 2750), (-2650, -5425, 4270), (1358, -4894, -5375)), 2, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0272 : BasePool := (.node gPool3p71_pool71Part0270
    gPool3p71_pool71Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0273 : BasePool := (.leaf ⟨((-2465, 6902, 986), (2030,
    1711,
    -6902), (-6670, -2030, -2465)), 4, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0274 : BasePool := (.leaf ⟨((-2273, 6610, -2414), (1310,
    -2095, -6970), (-6914, -2570, -527)), 1, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0275 : BasePool := (.node gPool3p71_pool71Part0273
    gPool3p71_pool71Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0276 : BasePool := (.node gPool3p71_pool71Part0272
    gPool3p71_pool71Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0277 : BasePool := (.leaf ⟨((-3745, -6370, 290), (-2414,
    1105, -6902), (5902, -3590, -2639)), 1, 2, 13,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0278 : BasePool := (.leaf ⟨((-4063, -1330, -6034), (5950,
    1105, -4250), (1666, -7190, 463)), 1, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0279 : BasePool := (.node gPool3p71_pool71Part0277
    gPool3p71_pool71Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0280 : BasePool := (.leaf ⟨((1825, 5770, -4250), (4006,
    2815, 5542), (5942, -3670, -2431)), 1, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0281 : BasePool := (.leaf ⟨((2543, -6250, 3026), (5510,
    -145, -4930), (4226, 3950, 4607)), 1, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0282 : BasePool := (.node gPool3p71_pool71Part0280
    gPool3p71_pool71Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0283 : BasePool := (.node gPool3p71_pool71Part0279
    gPool3p71_pool71Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0284 : BasePool := (.node gPool3p71_pool71Part0276
    gPool3p71_pool71Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0285 : BasePool := (.node gPool3p71_pool71Part0269
    gPool3p71_pool71Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0286 : BasePool := (.leaf ⟨((401, 5990, -4318), (6518,
    1745,
    3026), (3470, -3970,
    -5185)), 1, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0287 : BasePool := (.leaf ⟨((-3311, -4550, 4798), (-6602,
    2575, -2114), (-370, -5230,
    -5215)), 1, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0288 : BasePool := (.node gPool3p71_pool71Part0286
    gPool3p71_pool71Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0289 : BasePool := (.leaf ⟨((3313, -6530, -1034), (6610,
    3295, 370), (134, -1090,
    7313)), 1, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0290 : BasePool := (.leaf ⟨((-4097, -5510, 2746), (4250,
    -145, 6050), (-4454, 4930,
    3247)), 1, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0291 : BasePool := (.node gPool3p71_pool71Part0289
    gPool3p71_pool71Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0292 : BasePool := (.node gPool3p71_pool71Part0288
    gPool3p71_pool71Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0293 : BasePool := (.leaf ⟨((-3535, -1270, -6370), (3718,
    5551, -3170),
    (5326, -4718, -2015)), 1, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0294 : BasePool := (.leaf ⟨((2015, -6370, 3170), (-3038,
    2209, 6370),
    (-6434, -3038, -2015)), 1, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0295 : BasePool := (.node gPool3p71_pool71Part0293
    gPool3p71_pool71Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0296 : BasePool := (.leaf ⟨((-1105, 7226, 1118), (-170,
    1105,
    -7310), (-7310, -1118, 1)), 1, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0297 : BasePool := (.leaf ⟨((-1105, -3250, -6550),
    (-7310,
    337, 1066),
    (-170, 6634, -3263)), 1, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0298 : BasePool := (.node gPool3p71_pool71Part0296
    gPool3p71_pool71Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0299 : BasePool := (.node gPool3p71_pool71Part0295
    gPool3p71_pool71Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0300 : BasePool := (.node gPool3p71_pool71Part0292
    gPool3p71_pool71Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0301 : BasePool := (.leaf ⟨((6545, 3374, -682),
    (-1870, 2255, -6790), (-2890, 6182, 2849)), 1, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0302 : BasePool := (.leaf ⟨((-4223, -5150, -3214),
    (-2050, 4895, -5150), (5714, -2050, -4223)), 2, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0303 : BasePool := (.node gPool3p71_pool71Part0301
    gPool3p71_pool71Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0304 : BasePool := (.leaf ⟨((6545, 3230,
    -1190), (-1826, 5425, 4682), (2918, -3850, 5599)), 2, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0305 : BasePool := (.leaf ⟨((4847, -5110,
    2254), (3850, 895, -6250), (4046, 5270, 3247)), 2, 3, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0306 : BasePool := (.node gPool3p71_pool71Part0304
    gPool3p71_pool71Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0307 : BasePool := (.node gPool3p71_pool71Part0303
    gPool3p71_pool71Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0308 : BasePool := (.leaf ⟨((2015,
    -6370, -3170), (-5326, -3535, 3718), (-4718, 1270, -5551)), 2, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0309 : BasePool := (.leaf ⟨((-625,
    4730, 5650), (-1126, -5665, 4618), (7282, -470, 1199)), 2, 3, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0310 : BasePool := (.node gPool3p71_pool71Part0308
    gPool3p71_pool71Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0311 : BasePool := (.leaf ⟨((-2095, 1310, 6970), (4318,
    6001, 170), (-5626, 4118, -2465)), 2, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0312 : BasePool := (.leaf ⟨((-4465, -3298, -4886),
    (-3170,
    6511, -1498), (4970, 1190, -5345)), 2, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0313 : BasePool := (.node gPool3p71_pool71Part0311
    gPool3p71_pool71Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0314 : BasePool := (.node gPool3p71_pool71Part0310
    gPool3p71_pool71Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0315 : BasePool := (.node gPool3p71_pool71Part0307
    gPool3p71_pool71Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0316 : BasePool := (.node gPool3p71_pool71Part0300
    gPool3p71_pool71Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0317 : BasePool := (.node gPool3p71_pool71Part0285
    gPool3p71_pool71Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0318 : BasePool := (.leaf ⟨((-1615, 5678, -4454), (-6830,
    271, 2822), (2330, 4730,
    5185)), 2, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0319 : BasePool := (.leaf ⟨((-4655, -4418, 3674), (-4610,
    49, -5782), (3430, -5930,
    -2785)), 2, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0320 : BasePool := (.node gPool3p71_pool71Part0318
    gPool3p71_pool71Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0321 : BasePool := (.leaf ⟨((785, -7138, -1766), (5630,
    -559, 4762), (-4730,
    -1850, 5375)), 2, 6, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0322 : BasePool := (.leaf ⟨((-145, 5774, 4618), (-6670,
    -2095, 2410), (3190, -4118,
    5249)), 2, 6, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0323 : BasePool := (.node gPool3p71_pool71Part0321
    gPool3p71_pool71Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0324 : BasePool := (.node gPool3p71_pool71Part0320
    gPool3p71_pool71Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0325 : BasePool := (.leaf ⟨((1055, 7190, -1370), (-4090,
    1727, 5914),
    (6070, -86, 4223)), 2, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0326 : BasePool := (.leaf ⟨((-2305, 4010, 5770), (-890,
    5857, -4426), (-6970,
    -2074, -1343)), 2, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0327 : BasePool := (.node gPool3p71_pool71Part0325
    gPool3p71_pool71Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0328 : BasePool := (.leaf ⟨((-2095, 3746, 6022), (-5230,
    3425, -3950),
    (-4790, -5378, 1679)), 2, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0329 : BasePool := (.leaf ⟨((2465, -3106, -6242), (-4930,
    3905, -3890),
    (4930, 5458, -769)), 2, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0330 : BasePool := (.node gPool3p71_pool71Part0328
    gPool3p71_pool71Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0331 : BasePool := (.node gPool3p71_pool71Part0327
    gPool3p71_pool71Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0332 : BasePool := (.node gPool3p71_pool71Part0324
    gPool3p71_pool71Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0333 : BasePool := (.leaf ⟨((-6785, -1870, -2270),
    (-2686, 1615, 6698), (-1198, 6970, -2161)), 3, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0334 : BasePool := (.leaf ⟨((7265, 1330, -370), (-994,
    6415, 3542), (958, -3430, 6481)), 3, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0335 : BasePool := (.node gPool3p71_pool71Part0333
    gPool3p71_pool71Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0336 : BasePool := (.leaf ⟨((7105, 2030, -290), (-1954,
    6385, -3178), (-622, 3130, 6671)), 3, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0337 : BasePool := (.leaf ⟨((-4321, -3422, -4930),
    (-5630,
    4415,
    1870), (2078, 4846, -5185)), 3, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0338 : BasePool := (.node gPool3p71_pool71Part0336
    gPool3p71_pool71Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0339 : BasePool := (.node gPool3p71_pool71Part0335
    gPool3p71_pool71Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0340 : BasePool := (.leaf ⟨((3247, 4454, 4930),
    (-2746, -4097, 5510), (6050, -4250, -145)), 3, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0341 : BasePool := (.leaf ⟨((-2689, -6698, 1610),
    (-6650, 2975, 1270), (-1798, -986, -7105)), 3, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0342 : BasePool := (.node gPool3p71_pool71Part0340
    gPool3p71_pool71Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0343 : BasePool := (.leaf ⟨((-175, -6650,
    3230), (-7258, 769, 1190), (-1406, -3142, -6545)), 3, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0344 : BasePool := (.leaf ⟨((3905, -5822, 2354),
    (-4510, -671, 5822), (-4370, -4510, -3905)), 3, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0345 : BasePool := (.node gPool3p71_pool71Part0343
    gPool3p71_pool71Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0346 : BasePool := (.node gPool3p71_pool71Part0342
    gPool3p71_pool71Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0347 : BasePool := (.node gPool3p71_pool71Part0339
    gPool3p71_pool71Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0348 : BasePool := (.node gPool3p71_pool71Part0332
    gPool3p71_pool71Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0349 : BasePool := (.leaf ⟨((6655, 2834, -1538), (-3170,
    5105, -4310), (-590, 4538, 5809)), 3, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0350 : BasePool := (.leaf ⟨((-4895, -2050, -5150),
    (-5150,
    4223, 3214), (2050, 5714, -4223)), 3, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0351 : BasePool := (.node gPool3p71_pool71Part0349
    gPool3p71_pool71Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0352 : BasePool := (.leaf ⟨((-145, 7366, 638), (-2630,
    545,
    -6890), (-6910, -362, 2609)), 3, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0353 : BasePool := (.leaf ⟨((-2735, -6334, 2662), (3730,
    -3775, -5150), (5770, -562, 4591)), 3, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0354 : BasePool := (.node gPool3p71_pool71Part0352
    gPool3p71_pool71Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0355 : BasePool := (.node gPool3p71_pool71Part0351
    gPool3p71_pool71Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0356 : BasePool := (.leaf ⟨((-3505, 6490, 530), (-3130,
    -2207, 6326), (5710, 2774, 3793)), 3, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0357 : BasePool := (.leaf ⟨((401, -5990, 4318), (-6518,
    1745, 3026), (-3470, -3970, -5185)), 4, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0358 : BasePool := (.node gPool3p71_pool71Part0356
    gPool3p71_pool71Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0359 : BasePool := (.leaf ⟨((1073, -7250, -986), (7310,
    1105, -170), (314, -950, 7327)), 4, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0360 : BasePool := (.leaf ⟨((175, 3230, 6650), (6574,
    2975,
    -1618), (-3382, 5950, -2801)), 4, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0361 : BasePool := (.node gPool3p71_pool71Part0359
    gPool3p71_pool71Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0362 : BasePool := (.node gPool3p71_pool71Part0358
    gPool3p71_pool71Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0363 : BasePool := (.node gPool3p71_pool71Part0355
    gPool3p71_pool71Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0364 : BasePool := (.leaf ⟨((-6463, -2210, -2834), (3250,
    -1105, -6550), (1534, -6970,
    1937)), 4, 2, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0365 : BasePool := (.leaf ⟨((-3103, -4310, 5146), (-1450,
    -5105, -5150), (6554, -3170,
    1297)), 4, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0366 : BasePool := (.node gPool3p71_pool71Part0364
    gPool3p71_pool71Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0367 : BasePool := (.leaf ⟨((-6847, -2690, 754), (-1150,
    895, -7250), (2546,
    -6830, -1247)), 4, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0368 : BasePool := (.leaf ⟨((-2353, 6970, 754), (950,
    1105,
    -7250), (-6946, -2210,
    -1247)), 4, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0369 : BasePool := (.node gPool3p71_pool71Part0367
    gPool3p71_pool71Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0370 : BasePool := (.node gPool3p71_pool71Part0366
    gPool3p71_pool71Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0371 : BasePool := (.leaf ⟨((769, 6650, -3142), (7258,
    -175,
    1406), (1190,
    -3230, -6545)), 4, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0372 : BasePool := (.leaf ⟨((3793, 6326, 530), (2774,
    -2207,
    6490), (5710, -3130,
    -3505)), 4, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0373 : BasePool := (.node gPool3p71_pool71Part0371
    gPool3p71_pool71Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0374 : BasePool := (.leaf ⟨((4255, 2210, 5630), (-4030,
    -4097, 4654), (4510,
    -5746, -1153)), 4, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0375 : BasePool := (.leaf ⟨((145, -7030, -2290), (1450,
    2273, -6886), (7250, -314,
    1423)), 4, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0376 : BasePool := (.node gPool3p71_pool71Part0374
    gPool3p71_pool71Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0377 : BasePool := (.node gPool3p71_pool71Part0373
    gPool3p71_pool71Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0378 : BasePool := (.node gPool3p71_pool71Part0370
    gPool3p71_pool71Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0379 : BasePool := (.node gPool3p71_pool71Part0363
    gPool3p71_pool71Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0380 : BasePool := (.node gPool3p71_pool71Part0348
    gPool3p71_pool71Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0381 : BasePool := (.node gPool3p71_pool71Part0317
    gPool3p71_pool71Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0382 : BasePool := (.leaf ⟨((-175, 7258,
    -1406), (6650, 769, 3142), (3230, -1190, -6545)), 4, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0383 : BasePool := (.leaf ⟨((2255, -3374,
    -6182), (1870, 6545, -2890), (6790, -682, 2849)), 4, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0384 : BasePool := (.node gPool3p71_pool71Part0382
    gPool3p71_pool71Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0385 : BasePool := (.leaf ⟨((785, 3694,
    6358), (-5630, 4415, -1870), (-4730, -4642, 3281)), 4, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0386 : BasePool := (.leaf ⟨((-5105, 4310,
    3170), (1450, -3103, 6554), (5150, 5146, 1297)), 4, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0387 : BasePool := (.node gPool3p71_pool71Part0385
    gPool3p71_pool71Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0388 : BasePool := (.node gPool3p71_pool71Part0384
    gPool3p71_pool71Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0389 : BasePool := (.leaf ⟨((-3695, -3430, -5410),
    (-6230,
    3377, 2114), (1490, 5614, -4577)), 4, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0390 : BasePool := (.leaf ⟨((-5345, -3010, 4130), (-4690,
    5263, -2234), (-2030, -4234, -5713)), 4, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0391 : BasePool := (.node gPool3p71_pool71Part0389
    gPool3p71_pool71Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0392 : BasePool := (.leaf ⟨((1615, -7174, 782), (5270,
    625,
    -5150), (4930, 1682, 5249)), 4, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0393 : BasePool := (.leaf ⟨((145, 4930, 5510), (-7030,
    -1615, 1630), (2290, -5270, 4655)), 2, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0394 : BasePool := (.node gPool3p71_pool71Part0392
    gPool3p71_pool71Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0395 : BasePool := (.node gPool3p71_pool71Part0391
    gPool3p71_pool71Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0396 : BasePool := (.node gPool3p71_pool71Part0388
    gPool3p71_pool71Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0397 : BasePool := (.leaf ⟨((1105, -170, 7310), (7226,
    -1105, -1118), (1118, 7310, 1)), 2, 3, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0398 : BasePool := (.leaf ⟨((6815, -70, -2870), (-406,
    7295,
    -1142), (2842, 1210, 6719)), 2, 3, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0399 : BasePool := (.node gPool3p71_pool71Part0397
    gPool3p71_pool71Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0400 : BasePool := (.leaf ⟨((-2273, 314, 7030), (6886,
    -1423, 2290), (1450, 7250, 145)), 3, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0401 : BasePool := (.leaf ⟨((1583, -4690, 5494), (4690,
    4945, 2870), (-5494, 2870, 4033)), 2, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0402 : BasePool := (.node gPool3p71_pool71Part0400
    gPool3p71_pool71Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0403 : BasePool := (.node gPool3p71_pool71Part0399
    gPool3p71_pool71Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0404 : BasePool := (.leaf ⟨((3103, -5570, 3746), (6670,
    2095, -2410), (754, 4390, 5903)), 2, 3, 5,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0405 : BasePool := (.leaf ⟨((5105, -2834, 4538), (3170,
    6655, 590), (-4310, 1538, 5809)), 3, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0406 : BasePool := (.node gPool3p71_pool71Part0404
    gPool3p71_pool71Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0407 : BasePool := (.leaf ⟨((-895, -6830, -2690), (-3134,
    -2095, 6362), (-6638, 1910, -2641)), 4, 3, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0408 : BasePool := (.leaf ⟨((-2805, -3960, -5580),
    (-6120,
    4149, 132), (3060, 4668, -4851)), 0, 5, 17,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0409 : BasePool := (.node gPool3p71_pool71Part0407
    gPool3p71_pool71Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0410 : BasePool := (.node gPool3p71_pool71Part0406
    gPool3p71_pool71Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0411 : BasePool := (.node gPool3p71_pool71Part0403
    gPool3p71_pool71Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0412 : BasePool := (.node gPool3p71_pool71Part0396
    gPool3p71_pool71Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0413 : BasePool := (.leaf ⟨((-2095, 6830, -1910), (-3134,
    895, 6638), (6362,
    2690, 2641)), 2, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0414 : BasePool := (.leaf ⟨((-4975, 4730, -2750), (-2134,
    1745, 6862), (5038, 5410,
    191)), 2, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0415 : BasePool := (.node gPool3p71_pool71Part0413
    gPool3p71_pool71Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0416 : BasePool := (.leaf ⟨((-3103, -5746, -3470), (-754,
    4097, -6110), (6670,
    -2210, -2305)), 2, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0417 : BasePool := (.leaf ⟨((3281, -6358, 1870), (-6490,
    -3505, -530), (1342,
    -1406, -7135)), 2, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0418 : BasePool := (.node gPool3p71_pool71Part0416
    gPool3p71_pool71Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0419 : BasePool := (.node gPool3p71_pool71Part0415
    gPool3p71_pool71Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0420 : BasePool := (.leaf ⟨((-5665, 4618, -1126), (-470,
    1199,
    7282), (4730, 5650, -625)), 3, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0421 : BasePool := (.leaf ⟨((5105, 3250, 4250), (-50,
    5903,
    -4454),
    (-5350, 3046, 4097)), 3, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0422 : BasePool := (.node gPool3p71_pool71Part0420
    gPool3p71_pool71Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0423 : BasePool := (.leaf ⟨((-6305, 3170, 2210), (-2014,
    -6305,
    3298), (3298, 2210, 6239)), 4, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0424 : BasePool := (.leaf ⟨((-5425, -5006, -442), (3230,
    -2975, -5950),
    (3850, -4558, 4369)), 3, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0425 : BasePool := (.node gPool3p71_pool71Part0423
    gPool3p71_pool71Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0426 : BasePool := (.node gPool3p71_pool71Part0422
    gPool3p71_pool71Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0427 : BasePool := (.node gPool3p71_pool71Part0419
    gPool3p71_pool71Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0428 : BasePool := (.leaf ⟨((-2975, -5950, -3230),
    (-1666, 4063, -5950), (6562, -1666, -2975)), 3, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0429 : BasePool := (.leaf ⟨((-6305, 3730, 1010),
    (-1234, -3775, 6238), (3662, 5150, 3841)), 2, 2, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0430 : BasePool := (.node gPool3p71_pool71Part0428
    gPool3p71_pool71Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0431 : BasePool := (.leaf ⟨((-5345, 4046, 3122),
    (-2030, 2465, -6670), (-4690, -5678, -671)), 4, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0432 : BasePool := (.leaf ⟨((6545, 3430, -290), (2890,
    -5137, 4466), (1870, -4066, -5887)), 4, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0433 : BasePool := (.node gPool3p71_pool71Part0431
    gPool3p71_pool71Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0434 : BasePool := (.node gPool3p71_pool71Part0430
    gPool3p71_pool71Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0435 : BasePool := (.leaf ⟨((-7105, 1450,
    1450), (-290, -5887, 4466), (2030, 4234, 5713)), 4, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0436 : BasePool := (.leaf ⟨((-5105, 5350, -50),
    (4250, 4097, 4454), (3250, 3046, -5903)), 1, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0437 : BasePool := (.node gPool3p71_pool71Part0435
    gPool3p71_pool71Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0438 : BasePool := (.leaf ⟨((6655, -2270, -2290),
    (3170, 5567, 3694), (590, -4306, 5983)), 2, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0439 : BasePool := (.leaf ⟨((-5215, 4978, 1646), (3230,
    4879, -4522), (-4130, -2470, -5615)), 3, 6, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0440 : BasePool := (.node gPool3p71_pool71Part0438
    gPool3p71_pool71Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0441 : BasePool := (.node gPool3p71_pool71Part0437
    gPool3p71_pool71Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0442 : BasePool := (.node gPool3p71_pool71Part0434
    gPool3p71_pool71Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0443 : BasePool := (.node gPool3p71_pool71Part0427
    gPool3p71_pool71Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0444 : BasePool := (.node gPool3p71_pool71Part0412
    gPool3p71_pool71Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0445 : BasePool := (.leaf ⟨((385, 1466, -7238), (7370,
    385,
    470), (470, -7238, -1441)), 3, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0446 : BasePool := (.leaf ⟨((1615, 5270, -4930), (7174,
    -625, 1682), (782, -5150, -5249)), 4, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0447 : BasePool := (.node gPool3p71_pool71Part0445
    gPool3p71_pool71Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0448 : BasePool := (.leaf ⟨((-4945, -518, -5474), (5110,
    -3151, -4318), (-2030, -6670, 2465)), 4, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0449 : BasePool := (.leaf ⟨((1855, -6766, -2338), (3730,
    2975, -5650), (6110, 238, 4159)), 4, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0450 : BasePool := (.node gPool3p71_pool71Part0448
    gPool3p71_pool71Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0451 : BasePool := (.node gPool3p71_pool71Part0447
    gPool3p71_pool71Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0452 : BasePool := (.leaf ⟨((-1855, 682, 7126), (4010,
    -5999, 1618), (5930, 4270, 1135)), 4, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0453 : BasePool := (.leaf ⟨((-2975, -2974, -6082),
    (-3230,
    -5215, 4130), (-5950, 4318, 799)), 4, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0454 : BasePool := (.node gPool3p71_pool71Part0452
    gPool3p71_pool71Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0455 : BasePool := (.leaf ⟨((-2465, -4046, 5678), (-2030,
    -5345, -4690), (6670, -3122, 671)), 2, 6, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0456 : BasePool := (.leaf ⟨((4255, -5630, 2210), (5930,
    4415, -170), (-1190, 1870, 7055)), 2, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0457 : BasePool := (.node gPool3p71_pool71Part0455
    gPool3p71_pool71Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0458 : BasePool := (.node gPool3p71_pool71Part0454
    gPool3p71_pool71Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0459 : BasePool := (.node gPool3p71_pool71Part0451
    gPool3p71_pool71Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0460 : BasePool := (.leaf ⟨((-3953, 2210, 5846), (1090,
    7055, -1930), (-6154, -170, -4097)), 4, 2,
    3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0461 : BasePool := (.leaf ⟨((-4255, -2210, 5630), (-5458,
    4369, -2410), (-2606, -5542, -4145)), 3, 4, 2,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0462 : BasePool := (.node gPool3p71_pool71Part0460
    gPool3p71_pool71Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0463 : BasePool := (.leaf ⟨((1539, 2352, -6840), (-7152,
    1539, -1080), (1080, 6840, 2595)), 0, 1, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0464 : BasePool := (.leaf ⟨((1995, -6660, -2520), (-4284,
    -3213, 5100), (-5688, 84, -4725)), 0, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0465 : BasePool := (.node gPool3p71_pool71Part0463
    gPool3p71_pool71Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0466 : BasePool := (.node gPool3p71_pool71Part0462
    gPool3p71_pool71Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0467 : BasePool := (.leaf ⟨((7327, 790, 614), (-170,
    5455,
    -4990), (-986, 4930, 5423)), 2, 3, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0468 : BasePool := (.leaf ⟨((5105, 4310, -3170), (-4538,
    5809, 590), (2834, 1538, 6655)), 2, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0469 : BasePool := (.node gPool3p71_pool71Part0467
    gPool3p71_pool71Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0470 : BasePool := (.leaf ⟨((-4159, -2338, 5650), (-6110,
    1855, -3730), (-238, -6766, -2975)), 2, 4, 15,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0471 : BasePool := (.leaf ⟨((65, 6158, -4094), (-6530,
    1969,
    2858), (3470, 3590, 5455)), 2, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0472 : BasePool := (.node gPool3p71_pool71Part0470
    gPool3p71_pool71Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0473 : BasePool := (.node gPool3p71_pool71Part0469
    gPool3p71_pool71Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0474 : BasePool := (.node gPool3p71_pool71Part0466
    gPool3p71_pool71Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0475 : BasePool := (.node gPool3p71_pool71Part0459
    gPool3p71_pool71Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0476 : BasePool := (.leaf ⟨((-4255, -5458, -2606), (2210,
    -4369, 5542), (-5630, 2410,
    4145)), 2, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0477 : BasePool := (.leaf ⟨((-1247, 6554, 3190), (4454,
    3247, -4930), (-5770, 1090,
    -4495)), 3, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0478 : BasePool := (.node gPool3p71_pool71Part0476
    gPool3p71_pool71Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0479 : BasePool := (.leaf ⟨((1105, -6970, -2210), (6694,
    65,
    3142), (-2942, -2470,
    6319)), 3, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0480 : BasePool := (.leaf ⟨((3137, 6370, 2066), (-4990,
    3745, -3970), (-4466, 290, 5887)),
    3, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0481 : BasePool := (.node gPool3p71_pool71Part0479
    gPool3p71_pool71Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0482 : BasePool := (.node gPool3p71_pool71Part0478
    gPool3p71_pool71Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0483 : BasePool := (.leaf ⟨((1825, 62, -7166), (-2350,
    6991,
    -538), (6770, 2410,
    1745)), 3, 6, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0484 : BasePool := (.leaf ⟨((5345, 4690, 2030), (3010,
    -5263, 4234), (4130, -2234,
    -5713)), 3, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0485 : BasePool := (.node gPool3p71_pool71Part0483
    gPool3p71_pool71Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0486 : BasePool := (.leaf ⟨((-5185, -3674, 3782), (-170,
    -5185, -5270), (5270,
    -3782, 3551)), 3, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0487 : BasePool := (.leaf ⟨((-271, -5678, -4730), (-6830,
    -1615, 2330), (-2822,
    4454, -5185)), 4, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0488 : BasePool := (.node gPool3p71_pool71Part0486
    gPool3p71_pool71Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0489 : BasePool := (.node gPool3p71_pool71Part0485
    gPool3p71_pool71Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0490 : BasePool := (.node gPool3p71_pool71Part0482
    gPool3p71_pool71Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0491 : BasePool := (.leaf ⟨((3905, 790, -6230), (-6278,
    671,
    -3850), (154, 7322, 1025)), 4, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0492 : BasePool := (.leaf ⟨((-6607, -926, 3190), (3026,
    -4607, 4930),
    (1370, 5710, 4495)), 4, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0493 : BasePool := (.node gPool3p71_pool71Part0491
    gPool3p71_pool71Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0494 : BasePool := (.leaf ⟨((-1393, 7150, -1274), (-6110,
    -1855,
    -3730), (-3926, 350, 6257)), 4, 2, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0495 : BasePool := (.leaf ⟨((1729, 7190, -22), (4522,
    -1105,
    -5746),
    (-5590, 1330, -4655)), 4, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0496 : BasePool := (.node gPool3p71_pool71Part0494
    gPool3p71_pool71Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0497 : BasePool := (.node gPool3p71_pool71Part0493
    gPool3p71_pool71Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0498 : BasePool := (.leaf ⟨((-2639, 4970, -4798), (1798,
    -4465, -5614), (-6670, -3170, 385)), 4, 3, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0499 : BasePool := (.leaf ⟨((-5903, -3046, -3250), (4454,
    -4097, -4250), (-50, -5350, 5105)), 4, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0500 : BasePool := (.node gPool3p71_pool71Part0498
    gPool3p71_pool71Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0501 : BasePool := (.leaf ⟨((4367, 5794, -1430),
    (-4706, 4433, 3590), (3670, -1210, 6305)), 4, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0502 : BasePool := (.leaf ⟨((-4223, 6070, 86), (-1370,
    -1055, 7190), (5914, 4090, 1727)), 2, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0503 : BasePool := (.node gPool3p71_pool71Part0501
    gPool3p71_pool71Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0504 : BasePool := (.node gPool3p71_pool71Part0500
    gPool3p71_pool71Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0505 : BasePool := (.node gPool3p71_pool71Part0497
    gPool3p71_pool71Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0506 : BasePool := (.node gPool3p71_pool71Part0490
    gPool3p71_pool71Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0507 : BasePool := (.node gPool3p71_pool71Part0475
    gPool3p71_pool71Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0508 : BasePool := (.node gPool3p71_pool71Part0444
    gPool3p71_pool71Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0509 : BasePool := (.node gPool3p71_pool71Part0381
    gPool3p71_pool71Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p71_pool71Part0510 : BasePool := (.node gPool3p71_pool71Part0254
    gPool3p71_pool71Part0509)

/-- Generated certificate root. -/
noncomputable def pool71 : BasePool := gPool3p71_pool71Part0510

theorem pool71_ok : poolValid 17 29 dirs17 dirs29 pool71 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
