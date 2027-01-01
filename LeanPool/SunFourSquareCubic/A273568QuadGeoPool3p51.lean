/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p51 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool51` for the quad geo pool3p51 case. -/
noncomputable abbrev gPool3p51_pool51Part0000 : BasePool := (.leaf ⟨((-5599, 4310, -2182), (982,
    -2255, -6974), (-4730, -5570, 1135)), 1, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0001 : BasePool := (.leaf ⟨((6959, 2030, -1462), (-2338,
    6815, -1666), (890, 2030, 7055)), 1, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0002 : BasePool := (.node gPool3p51_pool51Part0000
    gPool3p51_pool51Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0003 : BasePool := (.leaf ⟨((7105, -1670, -1190), (986,
    6545, -3298), (1798, 3010, 6511)), 1, 3, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0004 : BasePool := (.leaf ⟨((3263, -5110, -4234), (-5110,
    -4945,
    2030), (-4234, 2030, -5713)), 1, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0005 : BasePool := (.node gPool3p51_pool51Part0003
    gPool3p51_pool51Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0006 : BasePool := (.node gPool3p51_pool51Part0002
    gPool3p51_pool51Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0007 : BasePool := (.leaf ⟨((-6785, -1430, -2570),
    (134, 6305, -3862), (2938, -3590, -5759)), 1, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0008 : BasePool := (.leaf ⟨((7217, -1450, -706),
    (-1270, -7105, 1610), (-994, -1450, -7183)), 1, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0009 : BasePool := (.node gPool3p51_pool51Part0007
    gPool3p51_pool51Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0010 : BasePool := (.leaf ⟨((6959, -1462,
    2030), (890, 7055, 2030), (-2338, -1666, 6815)), 1, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0011 : BasePool := (.leaf ⟨((7105, -1190, -1670),
    (1798, 6511, 3010), (986, -3298, 6545)), 1, 4, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0012 : BasePool := (.node gPool3p51_pool51Part0010
    gPool3p51_pool51Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0013 : BasePool := (.node gPool3p51_pool51Part0009
    gPool3p51_pool51Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0014 : BasePool := (.node gPool3p51_pool51Part0006
    gPool3p51_pool51Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0015 : BasePool := (.leaf ⟨((4031,
    1742, -5950), (2030, 6335, 3230), (5858, -3394, 2975)), 1, 4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0016 : BasePool := (.leaf ⟨((-1265, 6070,
    4030), (2042, -3631, 6110), (6994, 2158, -1055)), 1, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0017 : BasePool := (.node gPool3p51_pool51Part0015
    gPool3p51_pool51Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0018 : BasePool := (.leaf ⟨((3263, -4234,
    -5110), (-4234, -5713, 2030), (-5110, 2030, -4945)), 1, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0019 : BasePool := (.leaf ⟨((7217, -706,
    -1450), (-994, -7183, -1450), (-1270, 1610, -7105)), 1, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0020 : BasePool := (.node gPool3p51_pool51Part0018
    gPool3p51_pool51Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0021 : BasePool := (.node gPool3p51_pool51Part0017
    gPool3p51_pool51Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0022 : BasePool := (.leaf ⟨((-2255, 6790, 1870), (-4970,
    -143, -5474), (-4990, -2926, 4607)), 1, 5, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0023 : BasePool := (.leaf ⟨((65, 6158, 4094), (-6530,
    1969,
    -2858), (-3470, -3590, 5455)), 1, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0024 : BasePool := (.node gPool3p51_pool51Part0022
    gPool3p51_pool51Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0025 : BasePool := (.leaf ⟨((6785, -694, 2858), (2570,
    -2095, -6610), (1430, 7058, -1681)), 1, 5, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0026 : BasePool := (.leaf ⟨((6335, -3802, 314), (1670,
    3311,
    6398), (-3430, -5410, 3695)), 1, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0027 : BasePool := (.node gPool3p51_pool51Part0025
    gPool3p51_pool51Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0028 : BasePool := (.node gPool3p51_pool51Part0024
    gPool3p51_pool51Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0029 : BasePool := (.node gPool3p51_pool51Part0021
    gPool3p51_pool51Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0030 : BasePool := (.node gPool3p51_pool51Part0014
    gPool3p51_pool51Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0031 : BasePool := (.leaf ⟨((-7265, 958, 994), (370,
    6481,
    -3542), (-1330, -3430, -6415)),
    1, 5, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0032 : BasePool := (.leaf ⟨((7265, 1286, -502), (-1370,
    6385, -3470), (-170, 3502, 6511)), 1, 5,
    14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0033 : BasePool := (.node gPool3p51_pool51Part0031
    gPool3p51_pool51Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0034 : BasePool := (.leaf ⟨((-335, -2402, -6986), (-3970,
    -5839, 2198), (-6230, 3850, -1025)),
    1, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0035 : BasePool := (.leaf ⟨((5185, 4318, -3026), (-5230,
    4751, -2182), (670, 3670, 6385)), 1, 5,
    16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0036 : BasePool := (.node gPool3p51_pool51Part0034
    gPool3p51_pool51Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0037 : BasePool := (.node gPool3p51_pool51Part0033
    gPool3p51_pool51Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0038 : BasePool := (.leaf ⟨((6335, 314, -3802), (-3430,
    3695, -5410), (1670, 6398,
    3311)), 1, 6, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0039 : BasePool := (.leaf ⟨((-7265, 994, 958), (-1330,
    -6415, -3430), (370, -3542, 6481)),
    1, 6, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0040 : BasePool := (.node gPool3p51_pool51Part0038
    gPool3p51_pool51Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0041 : BasePool := (.leaf ⟨((65, 4094, 6158), (-3470,
    5455,
    -3590), (-6530, -2858, 1969)),
    1, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0042 : BasePool := (.leaf ⟨((6785, 2858, -694), (1430,
    -1681, 7058), (2570, -6610, -2095)), 1, 6,
    11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0043 : BasePool := (.node gPool3p51_pool51Part0041
    gPool3p51_pool51Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0044 : BasePool := (.node gPool3p51_pool51Part0040
    gPool3p51_pool51Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0045 : BasePool := (.node gPool3p51_pool51Part0037
    gPool3p51_pool51Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0046 : BasePool := (.leaf ⟨((-3535, -2806, 5858), (-6170,
    3535, -2030), (-2030,
    -5858, -4031)), 1, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0047 : BasePool := (.leaf ⟨((-335, -6986, -2402), (-6230,
    -1025, 3850), (-3970,
    2198, -5839)), 1, 6, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0048 : BasePool := (.node gPool3p51_pool51Part0046
    gPool3p51_pool51Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0049 : BasePool := (.leaf ⟨((4769, 2042, -5270), (-5510,
    145, -4930),
    (-1258, 7106, 1615)), 2, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0050 : BasePool := (.leaf ⟨((-1073, -314, 7310), (986,
    -7327, -170), (7250,
    950, 1105)), 2, 1, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0051 : BasePool := (.node gPool3p51_pool51Part0049
    gPool3p51_pool51Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0052 : BasePool := (.node gPool3p51_pool51Part0048
    gPool3p51_pool51Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0053 : BasePool := (.leaf ⟨((3073, -5786, -3430), (-2486,
    2527,
    -6490), (6250, 3850, -895)), 2, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0054 : BasePool := (.leaf ⟨((-5425, -2650, 4270), (-1142,
    6769, 2750),
    (-4894, 1358, -5375)), 2, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0055 : BasePool := (.node gPool3p51_pool51Part0053
    gPool3p51_pool51Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0056 : BasePool := (.leaf ⟨((3841, -3662, 5150), (-1010,
    -6305,
    -3730), (6238, 1234, -3775)), 2, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0057 : BasePool := (.leaf ⟨((1615, 1870, -6970), (-6862,
    2609, -890),
    (2234, 6662, 2305)), 2, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0058 : BasePool := (.node gPool3p51_pool51Part0056
    gPool3p51_pool51Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0059 : BasePool := (.node gPool3p51_pool51Part0055
    gPool3p51_pool51Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0060 : BasePool := (.node gPool3p51_pool51Part0052
    gPool3p51_pool51Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0061 : BasePool := (.node gPool3p51_pool51Part0045
    gPool3p51_pool51Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0062 : BasePool := (.node gPool3p51_pool51Part0030
    gPool3p51_pool51Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0063 : BasePool := (.leaf ⟨((4415,
    -1870, -5630), (-4846, -5185, -2078), (-3422, 4930, -4321)), 2, 2, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0064 : BasePool := (.leaf ⟨((-4607,
    1870, 5474), (4990, -2255, 4970), (2926, 6790, 143)), 2, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0065 : BasePool := (.node gPool3p51_pool51Part0063
    gPool3p51_pool51Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0066 : BasePool := (.leaf ⟨((-4655,
    3430, 4610), (3674, -2785, 5782), (4418, 5930, 49)), 2, 2, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0067 : BasePool := (.leaf ⟨((-5951, -4370,
    -418), (-418, 1265, -7274), (4370, -5830, -1265)), 2, 2, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0068 : BasePool := (.node gPool3p51_pool51Part0066
    gPool3p51_pool51Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0069 : BasePool := (.node gPool3p51_pool51Part0065
    gPool3p51_pool51Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0070 : BasePool := (.leaf ⟨((-7201, -1090, 1282), (1682,
    -4495, 5626), (-50, 5770, 4625)), 2, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0071 : BasePool := (.leaf ⟨((209,
    -6970, -2462), (-5962, -1615, 4066), (-4370, 1870, -5665)), 2, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0072 : BasePool := (.node gPool3p51_pool51Part0070
    gPool3p51_pool51Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0073 : BasePool := (.leaf ⟨((-4607, 4930, 3026), (-5710,
    -4495, -1370), (926, -3190, 6607)), 2, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0074 : BasePool := (.leaf ⟨((-2177, 2290, 6686), (-3230,
    -6545, 1190), (6286, -2570, 2927)), 2, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0075 : BasePool := (.node gPool3p51_pool51Part0073
    gPool3p51_pool51Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0076 : BasePool := (.node gPool3p51_pool51Part0072
    gPool3p51_pool51Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0077 : BasePool := (.node gPool3p51_pool51Part0069
    gPool3p51_pool51Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0078 : BasePool := (.leaf ⟨((3569, -5770, -2942), (-6442,
    -2815, -2294), (670, 3670, -6385)), 2, 3,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0079 : BasePool := (.leaf ⟨((7313, -370, -1034), (-1090,
    -3295, -6530), (-134, 6610, -3313)), 2, 3, 15,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0080 : BasePool := (.node gPool3p51_pool51Part0078
    gPool3p51_pool51Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0081 : BasePool := (.leaf ⟨((1615, 1870, -6970), (4066,
    5665, 2462), (5962, -4370, 209)), 2, 3, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0082 : BasePool := (.leaf ⟨((-6833, -350, -2806), (1310,
    -6895, -2330), (-2506, -2650, 6433)), 2, 3, 16,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0083 : BasePool := (.node gPool3p51_pool51Part0081
    gPool3p51_pool51Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0084 : BasePool := (.node gPool3p51_pool51Part0080
    gPool3p51_pool51Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0085 : BasePool := (.leaf ⟨((5663, -2134, -4250), (3434,
    -2737, 5950), (-3290, -6530,
    -1105)), 2, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0086 : BasePool := (.leaf ⟨((-3857, -1574, 6110), (5974,
    1393, 4130), (-2030, 7090, 545)),
    2, 4, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0087 : BasePool := (.node gPool3p51_pool51Part0085
    gPool3p51_pool51Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0088 : BasePool := (.leaf ⟨((-5777, 4486, -1090), (4586,
    5777, -530), (530, -1090, -7295)),
    2, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0089 : BasePool := (.leaf ⟨((5345, -5110, 70), (-4438,
    -4591, 3730), (-2534, -2738, -6385)), 2, 4,
    11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0090 : BasePool := (.node gPool3p51_pool51Part0088
    gPool3p51_pool51Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0091 : BasePool := (.node gPool3p51_pool51Part0087
    gPool3p51_pool51Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0092 : BasePool := (.node gPool3p51_pool51Part0084
    gPool3p51_pool51Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0093 : BasePool := (.node gPool3p51_pool51Part0077
    gPool3p51_pool51Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0094 : BasePool := (.leaf ⟨((-5999, 682, -4270), (-4010,
    1855, 5930),
    (1618, 7126, -1135)), 2, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0095 : BasePool := (.leaf ⟨((7295, 1190, -230), (230,
    -2737,
    -6866), (-1190,
    6766, -2737)), 2, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0096 : BasePool := (.node gPool3p51_pool51Part0094
    gPool3p51_pool51Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0097 : BasePool := (.leaf ⟨((-4495, 3962, -4334), (5510,
    959, -4838),
    (-2030, -6170, -3535)), 2, 5, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0098 : BasePool := (.leaf ⟨((-1855, 6110, 3730), (-7150,
    -1393, -1274),
    (-350, -3926, 6257)), 2, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0099 : BasePool := (.node gPool3p51_pool51Part0097
    gPool3p51_pool51Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0100 : BasePool := (.node gPool3p51_pool51Part0096
    gPool3p51_pool51Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0101 : BasePool := (.leaf ⟨((-6545, -1190, 3230), (-470,
    7183, 1694), (-3410, 1294, -6433)), 2, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0102 : BasePool := (.leaf ⟨((-5105, 5350, 50), (4250,
    4097,
    -4454), (-3250, -3046, -5903)), 2, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0103 : BasePool := (.node gPool3p51_pool51Part0101
    gPool3p51_pool51Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0104 : BasePool := (.leaf ⟨((-4255, -4030, 4510), (2210,
    4097, 5746), (-5630, 4654, -1153)), 2, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0105 : BasePool := (.leaf ⟨((-2095, 170, 7090), (-5930,
    -4097,
    -1654), (3890, -6154, 1297)), 2, 6, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0106 : BasePool := (.node gPool3p51_pool51Part0104
    gPool3p51_pool51Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0107 : BasePool := (.node gPool3p51_pool51Part0103
    gPool3p51_pool51Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0108 : BasePool := (.node gPool3p51_pool51Part0100
    gPool3p51_pool51Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0109 : BasePool := (.leaf ⟨((3905, -790,
    -6230), (-1610, -7217, -94), (-6070, 1406, -3983)), 2, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0110 : BasePool := (.leaf ⟨((5215, -686, 5198),
    (370, -7265, -1330), (5230, 1198, -5089)), 2, 6, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0111 : BasePool := (.node gPool3p51_pool51Part0109
    gPool3p51_pool51Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0112 : BasePool := (.leaf ⟨((1825, -2066,
    -6862), (6770, -1825, 2350), (-2350, -6862, 1441)), 2, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0113 : BasePool := (.leaf ⟨((6433, 1694,
    -3230), (1294, -7183, -1190), (-3410, 470, -6545)), 3, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0114 : BasePool := (.node gPool3p51_pool51Part0112
    gPool3p51_pool51Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0115 : BasePool := (.node gPool3p51_pool51Part0111
    gPool3p51_pool51Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0116 : BasePool := (.leaf ⟨((-3425, 3950, 5230), (5102,
    5311, -670), (-4114, 3298, -5185)), 3, 1, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0117 : BasePool := (.leaf ⟨((-5951, -418, -4370), (4370,
    -1265, -5830), (-418, -7274, 1265)), 3, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0118 : BasePool := (.node gPool3p51_pool51Part0116
    gPool3p51_pool51Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0119 : BasePool := (.leaf ⟨((-4655, 4610, 3430), (4418,
    49,
    5930), (3674, 5782, -2785)), 3, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0120 : BasePool := (.leaf ⟨((-7201, 1282, -1090), (-50,
    4625, 5770), (1682, 5626, -4495)), 3, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0121 : BasePool := (.node gPool3p51_pool51Part0119
    gPool3p51_pool51Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0122 : BasePool := (.node gPool3p51_pool51Part0118
    gPool3p51_pool51Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0123 : BasePool := (.node gPool3p51_pool51Part0115
    gPool3p51_pool51Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0124 : BasePool := (.node gPool3p51_pool51Part0108
    gPool3p51_pool51Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0125 : BasePool := (.node gPool3p51_pool51Part0093
    gPool3p51_pool51Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0126 : BasePool := (.node gPool3p51_pool51Part0062
    gPool3p51_pool51Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0127 : BasePool := (.leaf ⟨((4769, -5270, 2042), (1258,
    -1615, -7106), (5510,
    4930, -145)), 3, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0128 : BasePool := (.leaf ⟨((-1073, 7310, -314), (-7250,
    -1105, -950), (-986, 170,
    7327)), 3, 2, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0129 : BasePool := (.node gPool3p51_pool51Part0127
    gPool3p51_pool51Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0130 : BasePool := (.leaf ⟨((3073, -3430, -5786), (-6250,
    895, -3850), (2486, 6490,
    -2527)), 3, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0131 : BasePool := (.leaf ⟨((1615, -6970, 1870), (-2234,
    -2305, -6662), (6862, 890,
    -2609)), 3, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0132 : BasePool := (.node gPool3p51_pool51Part0130
    gPool3p51_pool51Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0133 : BasePool := (.node gPool3p51_pool51Part0129
    gPool3p51_pool51Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0134 : BasePool := (.leaf ⟨((4031, -5510, -2842), (5642,
    1855, 4406),
    (-2570, -4570, 5215)), 3, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0135 : BasePool := (.leaf ⟨((-5425, 4270, -2650), (-4894,
    -5375, 1358),
    (-1142, 2750, 6769)), 3, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0136 : BasePool := (.node gPool3p51_pool51Part0134
    gPool3p51_pool51Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0137 : BasePool := (.leaf ⟨((5663, -4250, -2134), (-3290,
    -1105,
    -6530), (3434, 5950, -2737)), 3, 3, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0138 : BasePool := (.leaf ⟨((-1025, 6230, 3850), (6986,
    -335, 2402),
    (2198, 3970, -5839)), 3, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0139 : BasePool := (.node gPool3p51_pool51Part0137
    gPool3p51_pool51Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0140 : BasePool := (.node gPool3p51_pool51Part0136
    gPool3p51_pool51Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0141 : BasePool := (.node gPool3p51_pool51Part0133
    gPool3p51_pool51Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0142 : BasePool := (.leaf ⟨((-3857, 6110, -1574),
    (-2030, 545, 7090), (5974, 4130, 1393)), 3, 3, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0143 : BasePool := (.leaf ⟨((5345, 70, -5110), (-2534,
    -6385, -2738), (-4438, 3730, -4591)), 3, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0144 : BasePool := (.node gPool3p51_pool51Part0142
    gPool3p51_pool51Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0145 : BasePool := (.leaf ⟨((-3425, 230, 6550),
    (1814, 7135, 698), (-6298, 1930, -3361)), 3, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0146 : BasePool := (.leaf ⟨((-5999, -4270, 682), (1618,
    -1135, 7126), (-4010, 5930, 1855)), 3, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0147 : BasePool := (.node gPool3p51_pool51Part0145
    gPool3p51_pool51Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0148 : BasePool := (.node gPool3p51_pool51Part0144
    gPool3p51_pool51Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0149 : BasePool := (.leaf ⟨((209, -2462,
    -6970), (4370, 5665, -1870), (5962, -4066, 1615)), 3, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0150 : BasePool := (.leaf ⟨((-2177, 6686, 2290),
    (-6286, -2927, 2570), (3230, -1190, 6545)), 3, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0151 : BasePool := (.node gPool3p51_pool51Part0149
    gPool3p51_pool51Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0152 : BasePool := (.leaf ⟨((4879, -4522,
    -3230), (2470, 5615, -4130), (4978, 1646, 5215)), 3, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0153 : BasePool := (.leaf ⟨((7313, -1034, -370),
    (134, 3313, -6610), (1090, 6530, 3295)), 3, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0154 : BasePool := (.node gPool3p51_pool51Part0152
    gPool3p51_pool51Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0155 : BasePool := (.node gPool3p51_pool51Part0151
    gPool3p51_pool51Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0156 : BasePool := (.node gPool3p51_pool51Part0148
    gPool3p51_pool51Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0157 : BasePool := (.node gPool3p51_pool51Part0141
    gPool3p51_pool51Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0158 : BasePool := (.leaf ⟨((6145, 3290, 2470), (4102,
    -4561, -4130), (-314, 4802, -5615)), 3, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0159 : BasePool := (.leaf ⟨((-6833, -2806, -350), (2506,
    -6433, 2650), (-1310, 2330, 6895)), 3, 4, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0160 : BasePool := (.node gPool3p51_pool51Part0158
    gPool3p51_pool51Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0161 : BasePool := (.leaf ⟨((-6385, -2942, 2294), (670,
    3569, 6442), (-3670, 5770, -2815)), 3, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0162 : BasePool := (.leaf ⟨((7055, 1666, -1462), (-2030,
    6815, -2030), (890, 2338, 6959)), 3, 5, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0163 : BasePool := (.node gPool3p51_pool51Part0161
    gPool3p51_pool51Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0164 : BasePool := (.node gPool3p51_pool51Part0160
    gPool3p51_pool51Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0165 : BasePool := (.leaf ⟨((5215, 5198, -686), (5230,
    -5089, 1198), (370, -1330, -7265)), 3, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0166 : BasePool := (.leaf ⟨((6785, -2858, -694), (-1430,
    -1681, -7058), (2570, 6610, -2095)), 3, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0167 : BasePool := (.node gPool3p51_pool51Part0165
    gPool3p51_pool51Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0168 : BasePool := (.leaf ⟨((7295, -230, 1190), (1190,
    2737,
    -6766), (-230, 6866, 2737)), 3, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0169 : BasePool := (.leaf ⟨((-4495, -4334, 3962), (-2030,
    -3535, -6170), (5510, -4838, 959)), 3, 6, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0170 : BasePool := (.node gPool3p51_pool51Part0168
    gPool3p51_pool51Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0171 : BasePool := (.node gPool3p51_pool51Part0167
    gPool3p51_pool51Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0172 : BasePool := (.node gPool3p51_pool51Part0164
    gPool3p51_pool51Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0173 : BasePool := (.leaf ⟨((145, -6250, -3950), (-3190,
    -3617, 5606), (-6670, 1594, -2767)), 3, 6,
    6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0174 : BasePool := (.leaf ⟨((-2975, 2822, 6154), (2650,
    6671, -1778), (-6230, 1490, -3695)), 3, 6, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0175 : BasePool := (.node gPool3p51_pool51Part0173
    gPool3p51_pool51Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0176 : BasePool := (.leaf ⟨((-6545, 3230, -1190), (-3410,
    -6433, 1294), (-470, 1694, 7183)), 3, 6,
    13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0177 : BasePool := (.leaf ⟨((-4255, 4510, -4030), (-5630,
    -1153, 4654), (2210, 5746, 4097)), 3, 6, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0178 : BasePool := (.node gPool3p51_pool51Part0176
    gPool3p51_pool51Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0179 : BasePool := (.node gPool3p51_pool51Part0175
    gPool3p51_pool51Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0180 : BasePool := (.leaf ⟨((7297, -154, 1190), (154,
    -7153,
    -1870), (1190, 1870, -7055)),
    4, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0181 : BasePool := (.leaf ⟨((-2849, 6818, 290), (-6530,
    -2815, 2030), (1982, 526, 7105)), 4, 1, 8,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0182 : BasePool := (.node gPool3p51_pool51Part0180
    gPool3p51_pool51Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0183 : BasePool := (.leaf ⟨((-2623, 4786, 4990), (-6914,
    -1777, -1930), (-50, -5350, 5105)), 4, 1, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0184 : BasePool := (.leaf ⟨((1327, -3514, -6370), (4186,
    -4927, 3590), (-5950, -4250, 1105)), 4, 1, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0185 : BasePool := (.node gPool3p51_pool51Part0183
    gPool3p51_pool51Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0186 : BasePool := (.node gPool3p51_pool51Part0182
    gPool3p51_pool51Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0187 : BasePool := (.node gPool3p51_pool51Part0179
    gPool3p51_pool51Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0188 : BasePool := (.node gPool3p51_pool51Part0172
    gPool3p51_pool51Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0189 : BasePool := (.node gPool3p51_pool51Part0157
    gPool3p51_pool51Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0190 : BasePool := (.leaf ⟨((-6319, -2942, 2470), (2210,
    1105,
    6970), (-3142, 6694, -65)), 4, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0191 : BasePool := (.leaf ⟨((6767, 2806, -1010), (2906,
    -6767, 670),
    (-670, -1010, -7295)), 4, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0192 : BasePool := (.node gPool3p51_pool51Part0190
    gPool3p51_pool51Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0193 : BasePool := (.leaf ⟨((-5551, -4718, 1270), (-3170,
    2015,
    -6370), (3718, -5326, -3535)), 4, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0194 : BasePool := (.leaf ⟨((-6385, -2030, 3130), (-3598,
    1711,
    -6230), (986, -6902, -2465)), 4, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0195 : BasePool := (.node gPool3p51_pool51Part0193
    gPool3p51_pool51Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0196 : BasePool := (.node gPool3p51_pool51Part0192
    gPool3p51_pool51Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0197 : BasePool := (.leaf ⟨((6463, -166, 3590),
    (-1766, 6287, 3470), (-3130, -3890, 5455)), 4, 1, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0198 : BasePool := (.leaf ⟨((-6719, -1210, -2842),
    (-1142, 7295, -406), (2870, 70, -6815)), 4, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0199 : BasePool := (.node gPool3p51_pool51Part0197
    gPool3p51_pool51Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0200 : BasePool := (.leaf ⟨((-2623, 4990, 4786),
    (50, -5105, 5350), (6914, 1930, 1777)), 4, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0201 : BasePool := (.leaf ⟨((1327, -6370, -3514), (5950,
    -1105, 4250), (-4186, -3590, 4927)), 4, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0202 : BasePool := (.node gPool3p51_pool51Part0200
    gPool3p51_pool51Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0203 : BasePool := (.node gPool3p51_pool51Part0199
    gPool3p51_pool51Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0204 : BasePool := (.node gPool3p51_pool51Part0196
    gPool3p51_pool51Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0205 : BasePool := (.leaf ⟨((6767,
    -1010, 2806), (-670, -7295, -1010), (2906, 670, -6767)), 4, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0206 : BasePool := (.leaf ⟨((-6385, 3130,
    -2030), (986, -2465, -6902), (-3598, -6230, 1711)), 4, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0207 : BasePool := (.node gPool3p51_pool51Part0205
    gPool3p51_pool51Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0208 : BasePool := (.leaf ⟨((-2767,
    6670, 1594), (-3950, -145, -6250), (-5606, -3190, 3617)), 4, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0209 : BasePool := (.leaf ⟨((4591, -5770,
    -562), (2662, 2735, -6334), (5150, 3730, 3775)), 4, 2, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0210 : BasePool := (.node gPool3p51_pool51Part0208
    gPool3p51_pool51Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0211 : BasePool := (.node gPool3p51_pool51Part0207
    gPool3p51_pool51Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0212 : BasePool := (.leaf ⟨((5537, 2290, -4334), (4610,
    -4655, 3430), (-1666, -5270, -4913)), 4, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0213 : BasePool := (.leaf ⟨((-6815, 2870, -70), (-406,
    -785,
    7342), (2842, 6770, 881)), 4, 2, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0214 : BasePool := (.node gPool3p51_pool51Part0212
    gPool3p51_pool51Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0215 : BasePool := (.leaf ⟨((-5215, -2570, 4570), (3434,
    -6545, 238), (3962, 2290, 5809)), 4, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0216 : BasePool := (.leaf ⟨((-1247,
    6830, 2546), (-7250, -895, -1150), (-754, -2690, 6847)), 4, 3, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0217 : BasePool := (.node gPool3p51_pool51Part0215
    gPool3p51_pool51Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0218 : BasePool := (.node gPool3p51_pool51Part0214
    gPool3p51_pool51Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0219 : BasePool := (.node gPool3p51_pool51Part0211
    gPool3p51_pool51Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0220 : BasePool := (.node gPool3p51_pool51Part0204
    gPool3p51_pool51Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0221 : BasePool := (.leaf ⟨((2737, 1190, -6766), (5830,
    -4255, 1610), (-3634, -5930, -2513)), 4, 3,
    8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0222 : BasePool := (.leaf ⟨((-2689, 1090, 6802), (898,
    7295,
    -814), (-6830, 530, -2785)), 4, 3, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0223 : BasePool := (.node gPool3p51_pool51Part0221
    gPool3p51_pool51Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0224 : BasePool := (.leaf ⟨((5137, -3430, -4066), (2890,
    6545, -1870), (4466, -290, 5887)), 4, 3, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0225 : BasePool := (.leaf ⟨((-5713, -2030, 4234), (-2030,
    -4945, -5110), (4234, -5110, 3263)), 4, 3, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0226 : BasePool := (.node gPool3p51_pool51Part0224
    gPool3p51_pool51Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0227 : BasePool := (.node gPool3p51_pool51Part0223
    gPool3p51_pool51Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0228 : BasePool := (.leaf ⟨((-5215, 4570, -2570), (-3962,
    -5809, -2290), (-3434, -238, 6545)), 4,
    4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0229 : BasePool := (.leaf ⟨((-2689, 6802, 1090), (6830,
    2785, -530), (-898, 814, -7295)), 4, 4, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0230 : BasePool := (.node gPool3p51_pool51Part0228
    gPool3p51_pool51Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0231 : BasePool := (.leaf ⟨((5137, -4066, -3430), (-4466,
    -5887, 290), (-2890, 1870, -6545)), 4, 4,
    14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0232 : BasePool := (.leaf ⟨((-5713, 4234, -2030), (4234,
    3263, -5110), (-2030, -5110, -4945)), 4, 4, 14,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0233 : BasePool := (.node gPool3p51_pool51Part0231
    gPool3p51_pool51Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0234 : BasePool := (.node gPool3p51_pool51Part0230
    gPool3p51_pool51Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0235 : BasePool := (.node gPool3p51_pool51Part0227
    gPool3p51_pool51Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0236 : BasePool := (.leaf ⟨((-2815, 5542, 4006), (3670,
    -2431, 5942), (5770, 4250,
    -1825)), 4, 5, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0237 : BasePool := (.leaf ⟨((-4495, -5270, 2590), (-5510,
    4913, 434), (-2030, -1666,
    -6913)), 4, 5, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0238 : BasePool := (.node gPool3p51_pool51Part0236
    gPool3p51_pool51Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0239 : BasePool := (.leaf ⟨((6305, -3662, 1234), (1010,
    3841, 6238), (-3730,
    -5150, 3775)), 4, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0240 : BasePool := (.leaf ⟨((-5665, 2374, -4118), (-470,
    -6655, -3190), (-4730,
    -2182, 5249)), 4, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0241 : BasePool := (.node gPool3p51_pool51Part0239
    gPool3p51_pool51Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0242 : BasePool := (.node gPool3p51_pool51Part0238
    gPool3p51_pool51Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0243 : BasePool := (.leaf ⟨((-6655, -590, -3170), (2290,
    -5983,
    -3694), (-2270, -4306, 5567)), 4, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0244 : BasePool := (.leaf ⟨((3695, -6230, -1490), (3430,
    3377,
    -5614), (5410, 2114, 4577)), 4, 5, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0245 : BasePool := (.node gPool3p51_pool51Part0243
    gPool3p51_pool51Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0246 : BasePool := (.leaf ⟨((-7105, -2030, -290), (2050,
    -7057, -826), (-50, -874, 7343)), 4, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0247 : BasePool := (.leaf ⟨((145, 6554, 3422), (-7370,
    -145,
    590), (590, -3422, 6529)), 4, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0248 : BasePool := (.node gPool3p51_pool51Part0246
    gPool3p51_pool51Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0249 : BasePool := (.node gPool3p51_pool51Part0245
    gPool3p51_pool51Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0250 : BasePool := (.node gPool3p51_pool51Part0242
    gPool3p51_pool51Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0251 : BasePool := (.node gPool3p51_pool51Part0235
    gPool3p51_pool51Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0252 : BasePool := (.node gPool3p51_pool51Part0220
    gPool3p51_pool51Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0253 : BasePool := (.node gPool3p51_pool51Part0189
    gPool3p51_pool51Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0254 : BasePool := (.node gPool3p51_pool51Part0126
    gPool3p51_pool51Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0255 : BasePool := (.leaf ⟨((2255, -5570, -4310), (-1010,
    4223, -5986), (6970, 2414, 527)), 4, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0256 : BasePool := (.leaf ⟨((-7295, -406, 1142), (-70,
    -6815, -2870), (1210, -2842, 6719)), 4, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0257 : BasePool := (.node gPool3p51_pool51Part0255
    gPool3p51_pool51Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0258 : BasePool := (.leaf ⟨((-2465, 4046, 5678), (2030,
    -5345, 4690), (6670, 3122, 671)), 4, 5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0259 : BasePool := (.leaf ⟨((-6545, 986, -3298), (-1670,
    -7105, 1190), (-3010, 1798, 6511)), 4, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0260 : BasePool := (.node gPool3p51_pool51Part0258
    gPool3p51_pool51Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0261 : BasePool := (.node gPool3p51_pool51Part0257
    gPool3p51_pool51Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0262 : BasePool := (.leaf ⟨((1615, -7174, 782), (-7030,
    -1745, -1490), (1630, -418, -7201)), 4, 6, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0263 : BasePool := (.leaf ⟨((145, 3422, 6554), (-590,
    -6529,
    3422), (7370, -590, 145)), 4, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0264 : BasePool := (.node gPool3p51_pool51Part0262
    gPool3p51_pool51Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0265 : BasePool := (.leaf ⟨((2255, -4310, -5570), (6970,
    527, 2414), (-1010, -5986, 4223)), 4, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0266 : BasePool := (.leaf ⟨((-5665, -4118, 2374), (-4730,
    5249, -2182), (-470, -3190, -6655)), 4, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0267 : BasePool := (.node gPool3p51_pool51Part0265
    gPool3p51_pool51Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0268 : BasePool := (.node gPool3p51_pool51Part0264
    gPool3p51_pool51Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0269 : BasePool := (.node gPool3p51_pool51Part0261
    gPool3p51_pool51Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0270 : BasePool := (.leaf ⟨((3695, -1490, -6230), (5410,
    4577, 2114), (3430, -5614, 3377)), 4, 6,
    11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0271 : BasePool := (.leaf ⟨((-7105, -290, -2030), (50,
    -7343, 874), (-2050, 826, 7057)), 4, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0272 : BasePool := (.node gPool3p51_pool51Part0270
    gPool3p51_pool51Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0273 : BasePool := (.leaf ⟨((-7295, 1142, -406), (1210,
    6719, -2842), (-70, -2870, -6815)), 4, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0274 : BasePool := (.leaf ⟨((-2465, 5678, 4046), (6670,
    671,
    3122), (2030, 4690, -5345)), 4, 6, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0275 : BasePool := (.node gPool3p51_pool51Part0273
    gPool3p51_pool51Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0276 : BasePool := (.node gPool3p51_pool51Part0272
    gPool3p51_pool51Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0277 : BasePool := (.leaf ⟨((1827, -3480, -6264), (6264,
    3915, -348), (3480, -5220, 3915)), 0, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0278 : BasePool := (.leaf ⟨((2639, -290, -6902), (1798,
    -7105, 986), (-6670, -2030, -2465)), 4, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0279 : BasePool := (.node gPool3p51_pool51Part0277
    gPool3p51_pool51Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0280 : BasePool := (.leaf ⟨((-7105, 290, -2030), (1798,
    -2639, -6670), (-986, -6902, 2465)), 2, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0281 : BasePool := (.leaf ⟨((2805, 3060, -6120), (3060,
    -6477, -1836), (-6120, -1836, -3723)), 0, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0282 : BasePool := (.node gPool3p51_pool51Part0280
    gPool3p51_pool51Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0283 : BasePool := (.node gPool3p51_pool51Part0279
    gPool3p51_pool51Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0284 : BasePool := (.node gPool3p51_pool51Part0276
    gPool3p51_pool51Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0285 : BasePool := (.node gPool3p51_pool51Part0269
    gPool3p51_pool51Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0286 : BasePool := (.leaf ⟨((6525, 2400, -2520), (0,
    5355,
    5100), (3480, -4500, 4725)), 0,
    0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0287 : BasePool := (.leaf ⟨((4655, -1330, 5590), (3430,
    6415, -1330), (-4610, 3430, 4655)), 2, 0, 15,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0288 : BasePool := (.node gPool3p51_pool51Part0286
    gPool3p51_pool51Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0289 : BasePool := (.leaf ⟨((-4145, 6050, -950), (1450,
    -145, -7250), (-5950, -4250, -1105)), 3, 0,
    7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0290 : BasePool := (.leaf ⟨((-3339, 5748, -3240), (6348,
    3789, 180), (1800, -2700, -6645)), 0, 1, 16,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0291 : BasePool := (.node gPool3p51_pool51Part0289
    gPool3p51_pool51Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0292 : BasePool := (.node gPool3p51_pool51Part0288
    gPool3p51_pool51Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0293 : BasePool := (.leaf ⟨((-4587, 5760, -684), (1584,
    405,
    -7212), (-5580, -4620, -1485)),
    0, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0294 : BasePool := (.leaf ⟨((6669, 2508, -1980), (2508,
    -1269, 6840), (1980, -6840, -1995)), 0, 4,
    5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0295 : BasePool := (.node gPool3p51_pool51Part0293
    gPool3p51_pool51Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0296 : BasePool := (.leaf ⟨((-4587, -684, 5760), (-5580,
    -1485, -4620), (1584, -7212, 405)), 0, 4,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0297 : BasePool := (.leaf ⟨((5345, -3010, -4130), (1190,
    6545, -3230), (4970, 1670, 5215)), 2, 0, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0298 : BasePool := (.node gPool3p51_pool51Part0296
    gPool3p51_pool51Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0299 : BasePool := (.node gPool3p51_pool51Part0295
    gPool3p51_pool51Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0300 : BasePool := (.node gPool3p51_pool51Part0292
    gPool3p51_pool51Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0301 : BasePool := (.leaf ⟨((4495, 5770, -1090), (-2030,
    2815, 6530), (5510, -3670,
    3295)), 2, 0, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0302 : BasePool := (.leaf ⟨((4437, 5916, 0), (5700,
    -4275,
    -1980), (-1584, 1188, -7125)),
    0, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0303 : BasePool := (.node gPool3p51_pool51Part0301
    gPool3p51_pool51Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0304 : BasePool := (.leaf ⟨((-1899, -4080, 5868), (-2400,
    -5355, -4500), (6732, -3060,
    51)), 0, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0305 : BasePool := (.leaf ⟨((-4437, 4080, 4284), (2784,
    -3285, 6012), (5220, 5220, 435)), 0,
    2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0306 : BasePool := (.node gPool3p51_pool51Part0304
    gPool3p51_pool51Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0307 : BasePool := (.node gPool3p51_pool51Part0303
    gPool3p51_pool51Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0308 : BasePool := (.leaf ⟨((-477, 936, -7320), (2520,
    6915,
    720), (6936, -2448,
    -765)), 0, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0309 : BasePool := (.leaf ⟨((-4725, -5688, 84), (-2520,
    1995, -6660), (5100, -4284,
    -3213)), 0, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0310 : BasePool := (.node gPool3p51_pool51Part0308
    gPool3p51_pool51Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0311 : BasePool := (.leaf ⟨((-6593, 2926, -1630), (-3074,
    -3857, 5510), (1330,
    5590, 4655)), 2, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0312 : BasePool := (.leaf ⟨((3233, -106, -6650), (-5306,
    4417, -2650), (4010, 5930,
    1855)), 2, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0313 : BasePool := (.node gPool3p51_pool51Part0311
    gPool3p51_pool51Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0314 : BasePool := (.node gPool3p51_pool51Part0310
    gPool3p51_pool51Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0315 : BasePool := (.node gPool3p51_pool51Part0307
    gPool3p51_pool51Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0316 : BasePool := (.node gPool3p51_pool51Part0300
    gPool3p51_pool51Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0317 : BasePool := (.node gPool3p51_pool51Part0285
    gPool3p51_pool51Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0318 : BasePool := (.leaf ⟨((-4369, 2210, 5542),
    (-5458, -4255, -2606), (2410, -5630, 4145)), 2, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0319 : BasePool := (.leaf ⟨((4495, -1370, -5710),
    (5626, -1055, 4682), (-1682, -7190, 401)), 2, 3, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0320 : BasePool := (.node gPool3p51_pool51Part0318
    gPool3p51_pool51Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0321 : BasePool := (.leaf ⟨((-6337, -3634,
    1150), (-3634, 5087, -3950), (1150, -3950, -6145)), 2, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0322 : BasePool := (.leaf ⟨((145, 7390, 230),
    (-7250, 97, 1454), (1450, -254, 7247)), 2, 6, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0323 : BasePool := (.node gPool3p51_pool51Part0321
    gPool3p51_pool51Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0324 : BasePool := (.node gPool3p51_pool51Part0320
    gPool3p51_pool51Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0325 : BasePool := (.leaf ⟨((-3361, 1930,
    -6298), (-698, -7135, -1814), (-6550, -230, 3425)), 3, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0326 : BasePool := (.leaf ⟨((-6593, -1630,
    2926), (-1330, -4655, -5590), (3074, -5510, 3857)), 3, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0327 : BasePool := (.node gPool3p51_pool51Part0325
    gPool3p51_pool51Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0328 : BasePool := (.leaf ⟨((3233,
    -6650, -106), (-4010, -1855, -5930), (5306, 2650, -4417)), 3, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0329 : BasePool := (.leaf ⟨((4223,
    -1010, -5986), (-5570, 2255, -4310), (2414, 6970, 527)), 3, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0330 : BasePool := (.node gPool3p51_pool51Part0328
    gPool3p51_pool51Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0331 : BasePool := (.node gPool3p51_pool51Part0327
    gPool3p51_pool51Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0332 : BasePool := (.node gPool3p51_pool51Part0324
    gPool3p51_pool51Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0333 : BasePool := (.leaf ⟨((4031, 5950, 1742), (-5858,
    2975, 3394), (2030, -3230, 6335)), 3, 3, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0334 : BasePool := (.leaf ⟨((-6337, 1150, -3634), (1150,
    -6145, -3950), (-3634, -3950, 5087)), 3, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0335 : BasePool := (.node gPool3p51_pool51Part0333
    gPool3p51_pool51Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0336 : BasePool := (.leaf ⟨((-4369, 5542, 2210), (-2410,
    -4145, 5630), (5458, 2606, 4255)), 3, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0337 : BasePool := (.leaf ⟨((4495, -5710, -1370), (1682,
    -401, 7190), (-5626, -4682, 1055)), 3, 4, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0338 : BasePool := (.node gPool3p51_pool51Part0336
    gPool3p51_pool51Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0339 : BasePool := (.node gPool3p51_pool51Part0335
    gPool3p51_pool51Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0340 : BasePool := (.leaf ⟨((-3295, -6530, -1090), (6610,
    -3313, -134), (-370, -1034, 7313)), 3, 5,
    8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0341 : BasePool := (.leaf ⟨((6815, 406, -2842), (-70,
    -7295,
    -1210), (-2870, 1142, -6719)), 3, 5, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0342 : BasePool := (.node gPool3p51_pool51Part0340
    gPool3p51_pool51Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0343 : BasePool := (.leaf ⟨((-5249, -2182, 4730), (3190,
    -6655, 470), (4118, 2374, 5665)), 4, 1, 15,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0344 : BasePool := (.leaf ⟨((5839, 2402, -3850), (-3970,
    -335, -6230), (-2198, 6986, 1025)), 4, 1, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0345 : BasePool := (.node gPool3p51_pool51Part0343
    gPool3p51_pool51Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0346 : BasePool := (.node gPool3p51_pool51Part0342
    gPool3p51_pool51Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0347 : BasePool := (.node gPool3p51_pool51Part0339
    gPool3p51_pool51Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0348 : BasePool := (.node gPool3p51_pool51Part0332
    gPool3p51_pool51Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0349 : BasePool := (.leaf ⟨((607, 7370, 26), (1450, -145,
    7250), (7226,
    -590, -1457)), 4, 2, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0350 : BasePool := (.leaf ⟨((-5249, 4730, -2182), (4118,
    5665, 2374), (3190, 470,
    -6655)), 4, 2, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0351 : BasePool := (.node gPool3p51_pool51Part0349
    gPool3p51_pool51Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0352 : BasePool := (.leaf ⟨((-3487, -6050, 2434), (3890,
    -4145, -4730), (5234,
    -950, 5137)), 4, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0353 : BasePool := (.leaf ⟨((5839, -3850, 2402), (-2198,
    1025, 6986), (-3970, -6230,
    -335)), 4, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0354 : BasePool := (.node gPool3p51_pool51Part0352
    gPool3p51_pool51Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0355 : BasePool := (.node gPool3p51_pool51Part0351
    gPool3p51_pool51Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0356 : BasePool := (.leaf ⟨((4753, 4250, 3746), (-5110,
    1105, 5230),
    (2446, -5950, 3647)), 4, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0357 : BasePool := (.leaf ⟨((6385, 3470, 1370), (-254,
    -2305, 7022), (3722,
    -6110, -1871)), 4, 3, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0358 : BasePool := (.node gPool3p51_pool51Part0356
    gPool3p51_pool51Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0359 : BasePool := (.leaf ⟨((3247, 4454, -4930), (6554,
    -1247, 3190),
    (1090, -5770, -4495)), 4, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0360 : BasePool := (.leaf ⟨((-4495, 5710, -1370), (-4930,
    -4607, -3026),
    (-3190, -926, 6607)), 4, 5, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0361 : BasePool := (.node gPool3p51_pool51Part0359
    gPool3p51_pool51Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0362 : BasePool := (.node gPool3p51_pool51Part0358
    gPool3p51_pool51Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0363 : BasePool := (.node gPool3p51_pool51Part0355
    gPool3p51_pool51Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0364 : BasePool := (.leaf ⟨((6305, -2210, -3170),
    (1010, -4913, 5434), (-3730, -5066, -3887)), 4, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0365 : BasePool := (.leaf ⟨((2305, 890, -6970), (4010,
    5857, 2074), (5770, -4426, 1343)), 4, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0366 : BasePool := (.node gPool3p51_pool51Part0364
    gPool3p51_pool51Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0367 : BasePool := (.leaf ⟨((-5615, -4786, -502), (4030,
    -4255, -4510), (2630, -3698, 5839)), 4, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0368 : BasePool := (.leaf ⟨((1825, -6826, -2182), (5770,
    2735,
    -3730), (4250, -782, 6001)), 4, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0369 : BasePool := (.node gPool3p51_pool51Part0367
    gPool3p51_pool51Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0370 : BasePool := (.node gPool3p51_pool51Part0366
    gPool3p51_pool51Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0371 : BasePool := (.leaf ⟨((2465, 170, 6970), (-986,
    7327, 170), (-6902, -986, 2465)), 2, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0372 : BasePool := (.leaf ⟨((6645, -1800, -2700), (1080,
    7029,
    -2028), (3060, 1428, 6579)), 0, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0373 : BasePool := (.node gPool3p51_pool51Part0371
    gPool3p51_pool51Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0374 : BasePool := (.leaf ⟨((-765, 408, 7344), (-7320,
    -765,
    -720), (720, -7344, 483)), 0, 5, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0375 : BasePool := (.leaf ⟨((-7245, 1380, 540), (1380,
    5301,
    4968),
    (540, 4968, -5451)), 0, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0376 : BasePool := (.node gPool3p51_pool51Part0374
    gPool3p51_pool51Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0377 : BasePool := (.node gPool3p51_pool51Part0373
    gPool3p51_pool51Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0378 : BasePool := (.node gPool3p51_pool51Part0370
    gPool3p51_pool51Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0379 : BasePool := (.node gPool3p51_pool51Part0363
    gPool3p51_pool51Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0380 : BasePool := (.node gPool3p51_pool51Part0348
    gPool3p51_pool51Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0381 : BasePool := (.node gPool3p51_pool51Part0317
    gPool3p51_pool51Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0382 : BasePool := (.leaf ⟨((-4275, 5004, -3372), (-4500,
    -5397, -2304), (-4020, 720, 6165)), 0, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0383 : BasePool := (.leaf ⟨((6929, -2578, -170), (-1010,
    -2255, -6970), (2378, 6554, -2465)), 2, 1, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0384 : BasePool := (.node gPool3p51_pool51Part0382
    gPool3p51_pool51Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0385 : BasePool := (.leaf ⟨((-1265, -6866, 2438), (4370,
    1265, 5830), (-5830, 2438, 3841)), 2, 6, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0386 : BasePool := (.leaf ⟨((4495, 5390, -2330), (2030,
    1327, 6986), (5510, -4886, -673)), 3, 5, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0387 : BasePool := (.node gPool3p51_pool51Part0385
    gPool3p51_pool51Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0388 : BasePool := (.node gPool3p51_pool51Part0384
    gPool3p51_pool51Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0389 : BasePool := (.leaf ⟨((-1265, 2438, -6866), (-5830,
    3841, 2438), (4370, 5830, 1265)), 3, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0390 : BasePool := (.leaf ⟨((-2095, -6830, 1910), (5230,
    -2833, -4394), (4790, 106, 5633)), 3, 5, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0391 : BasePool := (.node gPool3p51_pool51Part0389
    gPool3p51_pool51Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0392 : BasePool := (.leaf ⟨((-6641, -638, -3190), (-3190,
    -145, 6670), (-638, 7366, -145)), 2, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0393 : BasePool := (.leaf ⟨((-1485, -6180, -3780), (5580,
    1485, -4620), (4620, -3780, 4365)), 0, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0394 : BasePool := (.node gPool3p51_pool51Part0392
    gPool3p51_pool51Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0395 : BasePool := (.node gPool3p51_pool51Part0391
    gPool3p51_pool51Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0396 : BasePool := (.node gPool3p51_pool51Part0388
    gPool3p51_pool51Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0397 : BasePool := (.leaf ⟨((145, 6250, 3950), (7250,
    -895,
    1150), (1450, 3850, -6145)), 2, 0, 7,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0398 : BasePool := (.leaf ⟨((2095, -7090, -170), (-2410,
    -545, -6970), (6670, 2030, -2465)), 3, 0, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0399 : BasePool := (.node gPool3p51_pool51Part0397
    gPool3p51_pool51Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0400 : BasePool := (.leaf ⟨((-2305, -3470, -6110),
    (-5770,
    -2735, 3730), (-4010, 5930, -1855)), 4, 0, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0401 : BasePool := (.leaf ⟨((5931, 3708, -2400), (1692,
    -5619, -4500), (-4080, 3060, -5355)), 0, 1, 13,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0402 : BasePool := (.node gPool3p51_pool51Part0400
    gPool3p51_pool51Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0403 : BasePool := (.node gPool3p51_pool51Part0399
    gPool3p51_pool51Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0404 : BasePool := (.leaf ⟨((6669, 1980, 2508), (-1980,
    -1995, 6840), (2508, -6840, -1269)),
    0, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0405 : BasePool := (.leaf ⟨((1827, 6840, -2136), (6264,
    -2595, -2952), (-3480, -1080, -6435)), 0,
    3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0406 : BasePool := (.node gPool3p51_pool51Part0404
    gPool3p51_pool51Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0407 : BasePool := (.leaf ⟨((-4097, 6154, 170), (-5846,
    -3953, 2210), (1930, 1090, 7055)), 2,
    1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0408 : BasePool := (.leaf ⟨((-4097, 170, 6154), (-1930,
    -7055, -1090), (5846, -2210, 3953)), 3, 2, 3,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0409 : BasePool := (.node gPool3p51_pool51Part0407
    gPool3p51_pool51Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0410 : BasePool := (.node gPool3p51_pool51Part0406
    gPool3p51_pool51Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0411 : BasePool := (.node gPool3p51_pool51Part0403
    gPool3p51_pool51Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0412 : BasePool := (.node gPool3p51_pool51Part0396
    gPool3p51_pool51Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0413 : BasePool := (.leaf ⟨((3857, -2030, -5974), (1870,
    7055, -1190), (6026,
    -890, 4193)), 3, 2, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0414 : BasePool := (.leaf ⟨((6463, -3250, 1534), (-2210,
    -1105, 6970), (-2834, -6550,
    -1937)), 3, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0415 : BasePool := (.node gPool3p51_pool51Part0413
    gPool3p51_pool51Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0416 : BasePool := (.leaf ⟨((-1919, 7058, -1090), (-3470,
    65, 6530), (6242, 2206,
    3295)), 4, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0417 : BasePool := (.leaf ⟨((-1919, -1090, 7058), (6242,
    3295, 2206), (-3470, 6530, 65)),
    4, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0418 : BasePool := (.node gPool3p51_pool51Part0416
    gPool3p51_pool51Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0419 : BasePool := (.node gPool3p51_pool51Part0415
    gPool3p51_pool51Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0420 : BasePool := (.leaf ⟨((-3103, 754, 6670), (-3746,
    5903, -2410), (-5570,
    -4390, -2095)), 4, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0421 : BasePool := (.leaf ⟨((2465, 6970, -170), (6902,
    -2465, -986), (-986, 170,
    -7327)), 4, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0422 : BasePool := (.node gPool3p51_pool51Part0420
    gPool3p51_pool51Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0423 : BasePool := (.leaf ⟨((-1519, 1670, 7042), (-5242,
    -5215, 106), (4990,
    -4970, 2255)), 2, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0424 : BasePool := (.leaf ⟨((-6385, -3670, 670), (-2182,
    4751, 5230), (-3026, 4318,
    -5185)), 2, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0425 : BasePool := (.node gPool3p51_pool51Part0423
    gPool3p51_pool51Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0426 : BasePool := (.node gPool3p51_pool51Part0422
    gPool3p51_pool51Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0427 : BasePool := (.node gPool3p51_pool51Part0419
    gPool3p51_pool51Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0428 : BasePool := (.leaf ⟨((-145, 590, -7370), (-7250,
    -1457,
    26), (-1450, 7226, 607)), 2, 6, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0429 : BasePool := (.leaf ⟨((-5455, 2326, -4418), (3130,
    -3505, -5710),
    (-3890, -6082, 1601)), 4, 6, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0430 : BasePool := (.node gPool3p51_pool51Part0428
    gPool3p51_pool51Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0431 : BasePool := (.leaf ⟨((2465, -4930, 4930), (-2798,
    -5489,
    -4090), (6386, -502, -3695)), 2, 1, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0432 : BasePool := (.leaf ⟨((-1519, 7042, 1670), (-4990,
    -2255,
    4970), (5242, -106, 5215)), 3, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0433 : BasePool := (.node gPool3p51_pool51Part0431
    gPool3p51_pool51Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0434 : BasePool := (.node gPool3p51_pool51Part0430
    gPool3p51_pool51Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0435 : BasePool := (.leaf ⟨((-895, 3850, -6250), (6490,
    -2527, -2486), (-3430, -5786, -3073)), 3, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0436 : BasePool := (.leaf ⟨((-673, -5510, -4886), (2330,
    4495, -5390), (6986, -2030, 1327)), 4, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0437 : BasePool := (.node gPool3p51_pool51Part0435
    gPool3p51_pool51Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0438 : BasePool := (.leaf ⟨((-5425, 2650, 4270), (1142,
    6769, -2750), (-4894, -1358, -5375)), 4, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0439 : BasePool := (.leaf ⟨((-5455, -4418, 2326), (-3890,
    1601, -6082), (3130, -5710, -3505)), 4, 5, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0440 : BasePool := (.node gPool3p51_pool51Part0438
    gPool3p51_pool51Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0441 : BasePool := (.node gPool3p51_pool51Part0437
    gPool3p51_pool51Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0442 : BasePool := (.node gPool3p51_pool51Part0434
    gPool3p51_pool51Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0443 : BasePool := (.node gPool3p51_pool51Part0427
    gPool3p51_pool51Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0444 : BasePool := (.node gPool3p51_pool51Part0412
    gPool3p51_pool51Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0445 : BasePool := (.leaf ⟨((2465, 6970, 170), (4930,
    -1615,
    -5270), (-4930, 1870, -5185)), 3, 0, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0446 : BasePool := (.leaf ⟨((-4607, -5474, -1870), (4930,
    -2465, -4930), (3026, -4318, 5185)), 2, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0447 : BasePool := (.node gPool3p51_pool51Part0445
    gPool3p51_pool51Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0448 : BasePool := (.leaf ⟨((-1485, 6180, 3780), (-5580,
    1485, -4620), (-4620, -3780, 4365)), 0, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0449 : BasePool := (.leaf ⟨((-2805, 6120, 3060), (-4248,
    1035, -5964), (-5364, -4020, 3123)), 0, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0450 : BasePool := (.node gPool3p51_pool51Part0448
    gPool3p51_pool51Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0451 : BasePool := (.node gPool3p51_pool51Part0447
    gPool3p51_pool51Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0452 : BasePool := (.leaf ⟨((5931, 2400, 3708), (4080,
    -5355, -3060), (1692, 4500, -5619)), 0, 2,
    16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0453 : BasePool := (.leaf ⟨((-2015, -6370, -3170), (6970,
    -1105, -2210), (1430, -3590, 6305)), 3, 0, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0454 : BasePool := (.node gPool3p51_pool51Part0452
    gPool3p51_pool51Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0455 : BasePool := (.leaf ⟨((7105, -1450, -1450), (-50,
    5105, -5350), (2050, 5150, 4895)), 4, 0, 8,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0456 : BasePool := (.leaf ⟨((-1035, -180, 7320), (-2484,
    6963, -180), (-6888, -2484, -1035)), 0, 1, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0457 : BasePool := (.node gPool3p51_pool51Part0455
    gPool3p51_pool51Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0458 : BasePool := (.node gPool3p51_pool51Part0454
    gPool3p51_pool51Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0459 : BasePool := (.node gPool3p51_pool51Part0451
    gPool3p51_pool51Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0460 : BasePool := (.leaf ⟨((1395, 1860, 7020), (5916,
    -4437, 0), (4212, 5616,
    -2325)), 0, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0461 : BasePool := (.leaf ⟨((1395, 7020, 1860), (4212,
    -2325, 5616), (5916, 0, -4437)),
    0, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0462 : BasePool := (.node gPool3p51_pool51Part0460
    gPool3p51_pool51Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0463 : BasePool := (.leaf ⟨((-3075, -6480, -1800), (2448,
    765, -6936), (6264, -3480,
    1827)), 0, 2, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0464 : BasePool := (.leaf ⟨((-5185, 5270, -170), (-3782,
    -3551, 5270), (3674, 3782,
    5185)), 2, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0465 : BasePool := (.node gPool3p51_pool51Part0463
    gPool3p51_pool51Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0466 : BasePool := (.node gPool3p51_pool51Part0462
    gPool3p51_pool51Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0467 : BasePool := (.leaf ⟨((-7135, 530, 1870), (1682,
    5249,
    4930), (-974,
    5182, -5185)), 2, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0468 : BasePool := (.leaf ⟨((-559, -7138, -1850), (-5630,
    -785, 4730), (-4762, 1766,
    -5375)), 2, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0469 : BasePool := (.node gPool3p51_pool51Part0467
    gPool3p51_pool51Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0470 : BasePool := (.leaf ⟨((-5215, 1670, -4970), (-5242,
    -1519, 4990), (106,
    7042, 2255)), 2, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0471 : BasePool := (.leaf ⟨((-5185, -170, 5270), (-3674,
    -5185, -3782), (3782, -5270,
    3551)), 3, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0472 : BasePool := (.node gPool3p51_pool51Part0470
    gPool3p51_pool51Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0473 : BasePool := (.node gPool3p51_pool51Part0469
    gPool3p51_pool51Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0474 : BasePool := (.node gPool3p51_pool51Part0466
    gPool3p51_pool51Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0475 : BasePool := (.node gPool3p51_pool51Part0459
    gPool3p51_pool51Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0476 : BasePool := (.leaf ⟨((-3295, 4570, 4790), (-5066,
    -5185, 1462), (4262, -2630, 5441)), 3, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0477 : BasePool := (.leaf ⟨((-6959, 890, 2338), (-1462,
    -7055,
    -1666), (2030, -2030, 6815)), 3, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0478 : BasePool := (.node gPool3p51_pool51Part0476
    gPool3p51_pool51Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0479 : BasePool := (.leaf ⟨((-559, -1850, -7138), (-4762,
    -5375, 1766), (-5630, 4730, -785)), 3, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0480 : BasePool := (.leaf ⟨((-5215, -4970, 1670), (106,
    2255,
    7042), (-5242, 4990, -1519)), 3, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0481 : BasePool := (.node gPool3p51_pool51Part0479
    gPool3p51_pool51Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0482 : BasePool := (.node gPool3p51_pool51Part0478
    gPool3p51_pool51Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0483 : BasePool := (.leaf ⟨((2975, 5950, -3230),
    (5858, -4031, -2030), (-3394, -1742, -6335)), 4, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0484 : BasePool := (.leaf ⟨((-1441, -7238, -470),
    (470, 385, -7370), (7238, -1466, 385)), 4, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0485 : BasePool := (.node gPool3p51_pool51Part0483
    gPool3p51_pool51Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0486 : BasePool := (.leaf ⟨((3263, 4234, 5110),
    (4234, -5713, 2030), (5110, 2030, -4945)), 4, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0487 : BasePool := (.leaf ⟨((-1441, -470, -7238), (7238,
    385, -1466), (470, -7370, 385)), 4, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0488 : BasePool := (.node gPool3p51_pool51Part0486
    gPool3p51_pool51Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0489 : BasePool := (.node gPool3p51_pool51Part0485
    gPool3p51_pool51Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0490 : BasePool := (.node gPool3p51_pool51Part0482
    gPool3p51_pool51Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0491 : BasePool := (.leaf ⟨((799, 7310,
    782), (-7282, 895, -926), (-1010, -670, 7295)), 4, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0492 : BasePool := (.leaf ⟨((-4145, 5630, -2410),
    (2606, 4255, 5458), (5542, 2210, -4369)), 4, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0493 : BasePool := (.node gPool3p51_pool51Part0491
    gPool3p51_pool51Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0494 : BasePool := (.leaf ⟨((3263, 5110, 4234),
    (5110, -4945, 2030), (4234, 2030, -5713)), 4, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0495 : BasePool := (.leaf ⟨((-2191, -6962, -1190),
    (-6910, 1855, 1870), (-1462, 1666, -7055)), 4, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0496 : BasePool := (.node gPool3p51_pool51Part0494
    gPool3p51_pool51Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0497 : BasePool := (.node gPool3p51_pool51Part0493
    gPool3p51_pool51Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0498 : BasePool := (.leaf ⟨((4895,
    -3410, -4370), (-5518, -3551, -3410), (-526, 5518, -4895)), 4, 4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0499 : BasePool := (.leaf ⟨((1583,
    5494, 4690), (-5494, 4033, -2870), (-4690, -2870, 4945)), 4, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0500 : BasePool := (.node gPool3p51_pool51Part0498
    gPool3p51_pool51Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0501 : BasePool := (.leaf ⟨((-4769, -5650, -142), (958,
    -625, -7306), (5570, -4730, 1135)), 4, 2, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0502 : BasePool := (.leaf ⟨((1583, 4690, 5494), (-4690,
    4945, -2870), (-5494, -2870, 4033)), 4, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0503 : BasePool := (.node gPool3p51_pool51Part0501
    gPool3p51_pool51Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0504 : BasePool := (.node gPool3p51_pool51Part0500
    gPool3p51_pool51Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0505 : BasePool := (.node gPool3p51_pool51Part0497
    gPool3p51_pool51Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0506 : BasePool := (.node gPool3p51_pool51Part0490
    gPool3p51_pool51Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0507 : BasePool := (.node gPool3p51_pool51Part0475
    gPool3p51_pool51Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0508 : BasePool := (.node gPool3p51_pool51Part0444
    gPool3p51_pool51Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0509 : BasePool := (.node gPool3p51_pool51Part0381
    gPool3p51_pool51Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p51_pool51Part0510 : BasePool := (.node gPool3p51_pool51Part0254
    gPool3p51_pool51Part0509)

/-- Generated certificate root. -/
noncomputable def pool51 : BasePool := gPool3p51_pool51Part0510

theorem pool51_ok : poolValid 17 29 dirs17 dirs29 pool51 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
