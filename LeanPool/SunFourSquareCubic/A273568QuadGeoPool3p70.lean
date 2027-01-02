/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p70 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool70` for the quad geo pool3p70 case. -/
noncomputable abbrev gPool3p70_pool70Part0000 : BasePool := (.leaf ⟨((-3905, -4370, -4510), (2354,
    3905, -5822), (5822, -4510, -671)), 2, 3, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0001 : BasePool := (.leaf ⟨((3857, -2650, -5726), (-5510,
    1855, -4570), (3074, 6650, -1007)), 2, 3, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0002 : BasePool := (.node gPool3p70_pool70Part0000
    gPool3p70_pool70Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0003 : BasePool := (.leaf ⟨((2623, -6914, 50), (-4786,
    -1777, 5350), (-4990, -1930, -5105)), 2, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0004 : BasePool := (.leaf ⟨((3103, -6554, -1450), (4054,
    3103, -5350), (5350, 1450, 4895)), 2, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0005 : BasePool := (.node gPool3p70_pool70Part0003
    gPool3p70_pool70Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0006 : BasePool := (.node gPool3p70_pool70Part0002
    gPool3p70_pool70Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0007 : BasePool := (.leaf ⟨((4145, -5410,
    -2870), (3058, 4831, -4690), (5306, 1442, 4945)), 2, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0008 : BasePool := (.leaf ⟨((-5809, 3962, 2290),
    (-4570, -5215, -2570), (238, -3434, 6545)), 2, 4, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0009 : BasePool := (.node gPool3p70_pool70Part0007
    gPool3p70_pool70Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0010 : BasePool := (.leaf ⟨((-2975, -2822,
    -6154), (6650, -2479, -2078), (-1270, -6370, 3535)), 2, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0011 : BasePool := (.leaf ⟨((-2095, -1310,
    -6970), (-4318, 6001, 170), (5626, 4118, -2465)), 3, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0012 : BasePool := (.node gPool3p70_pool70Part0010
    gPool3p70_pool70Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0013 : BasePool := (.node gPool3p70_pool70Part0009
    gPool3p70_pool70Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0014 : BasePool := (.node gPool3p70_pool70Part0006
    gPool3p70_pool70Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0015 : BasePool := (.leaf ⟨((7055, -2210, 170), (782,
    1951,
    -7090), (2074, 6782, 2095)), 3, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0016 : BasePool := (.leaf ⟨((-4895,
    4730, 2890), (-106, 3775, -6358), (-5542, -4250, -2431)), 3, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0017 : BasePool := (.node gPool3p70_pool70Part0015
    gPool3p70_pool70Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0018 : BasePool := (.leaf ⟨((-6287, 3890, 166), (3470,
    5455,
    3590), (1766, 3130, -6463)), 3, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0019 : BasePool := (.leaf ⟨((5263,
    -4690, -2234), (-3010, -5345, 4130), (-4234, -2030, -5713)), 3, 3, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0020 : BasePool := (.node gPool3p70_pool70Part0018
    gPool3p70_pool70Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0021 : BasePool := (.node gPool3p70_pool70Part0017
    gPool3p70_pool70Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0022 : BasePool := (.leaf ⟨((6511, 3470, 502), (3502,
    -6385,
    -1286), (-170, 1370, -7265)), 3, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0023 : BasePool := (.leaf ⟨((6785, 2686, -1198), (-1870,
    1615, -6970), (-2270, 6698, 2161)), 3, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0024 : BasePool := (.node gPool3p70_pool70Part0022
    gPool3p70_pool70Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0025 : BasePool := (.leaf ⟨((-7105, -2030, 290), (2050,
    -7057, 826), (50, 874, 7343)), 3, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0026 : BasePool := (.leaf ⟨((-2465, 4046, -5678), (2030,
    -5345, -4690), (-6670, -3122, 671)), 3, 6, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0027 : BasePool := (.node gPool3p70_pool70Part0025
    gPool3p70_pool70Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0028 : BasePool := (.node gPool3p70_pool70Part0024
    gPool3p70_pool70Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0029 : BasePool := (.node gPool3p70_pool70Part0021
    gPool3p70_pool70Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0030 : BasePool := (.node gPool3p70_pool70Part0014
    gPool3p70_pool70Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0031 : BasePool := (.leaf ⟨((2255, -5570, 4310), (-1010,
    4223, 5986), (-6970, -2414, 527)),
    3, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0032 : BasePool := (.leaf ⟨((-7055, 782, 2074), (-2210,
    -1951, -6782), (-170, -7090, 2095)), 3, 6,
    17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0033 : BasePool := (.node gPool3p70_pool70Part0031
    gPool3p70_pool70Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0034 : BasePool := (.leaf ⟨((-4607, 5474, -1870), (2926,
    143, -6790), (-4990, -4970, -2255)), 4,
    1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0035 : BasePool := (.leaf ⟨((833, -7106, 1870), (-1694,
    -2017, -6910), (7150, 350, -1855)), 4, 1, 11,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0036 : BasePool := (.node gPool3p70_pool70Part0034
    gPool3p70_pool70Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0037 : BasePool := (.node gPool3p70_pool70Part0033
    gPool3p70_pool70Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0038 : BasePool := (.leaf ⟨((-7247, 254, -1450), (1454,
    97,
    -7250), (-230, -7390, -145)), 4,
    1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0039 : BasePool := (.leaf ⟨((-4369, 3190, -5042), (5542,
    -145, -4894), (-2210, -6670, -2305)), 4, 2,
    17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0040 : BasePool := (.node gPool3p70_pool70Part0038
    gPool3p70_pool70Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0041 : BasePool := (.leaf ⟨((6305, 2014, 3298), (-3170,
    6305, 2210), (-2210, -3298, 6239)), 4, 6,
    1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0042 : BasePool := (.leaf ⟨((145, -4930, -5510), (7030,
    -1615, 1630), (-2290, -5270, 4655)), 3, 0, 2,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0043 : BasePool := (.node gPool3p70_pool70Part0041
    gPool3p70_pool70Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0044 : BasePool := (.node gPool3p70_pool70Part0040
    gPool3p70_pool70Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0045 : BasePool := (.node gPool3p70_pool70Part0037
    gPool3p70_pool70Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0046 : BasePool := (.leaf ⟨((-1245, 2520, 6840), (2088,
    -6525, 2784), (6984, 2400,
    387)), 0, 2, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0047 : BasePool := (.leaf ⟨((-1199, -7282, -470), (5650,
    -625, -4730), (4618, -1126,
    5665)), 3, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0048 : BasePool := (.node gPool3p70_pool70Part0046
    gPool3p70_pool70Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0049 : BasePool := (.leaf ⟨((7105, 1270, -1610), (-986,
    -2975, -6698), (-1798,
    6650, -2689)), 1, 2, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0050 : BasePool := (.leaf ⟨((-5185, -170, -5270), (1462,
    7055, -1666), (5066, -2210,
    -4913)), 4, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0051 : BasePool := (.node gPool3p70_pool70Part0049
    gPool3p70_pool70Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0052 : BasePool := (.node gPool3p70_pool70Part0048
    gPool3p70_pool70Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0053 : BasePool := (.leaf ⟨((5185, -670, 5230), (5270,
    895,
    -5110), (-170,
    7310, 1105)), 3, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0054 : BasePool := (.leaf ⟨((-1131, -5292, 5040), (-7308,
    819, -780), (0, -5100,
    -5355)), 0, 4, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0055 : BasePool := (.node gPool3p70_pool70Part0053
    gPool3p70_pool70Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0056 : BasePool := (.leaf ⟨((-3295, 6530, -1090), (2206,
    -65, -7058), (-6242,
    -3470, -1919)), 1, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0057 : BasePool := (.leaf ⟨((1055, 6890, -2470), (-6890,
    1777, 2014), (2470, 2014,
    6673)), 1, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0058 : BasePool := (.node gPool3p70_pool70Part0056
    gPool3p70_pool70Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0059 : BasePool := (.node gPool3p70_pool70Part0055
    gPool3p70_pool70Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0060 : BasePool := (.node gPool3p70_pool70Part0052
    gPool3p70_pool70Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0061 : BasePool := (.node gPool3p70_pool70Part0045
    gPool3p70_pool70Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0062 : BasePool := (.node gPool3p70_pool70Part0030
    gPool3p70_pool70Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0063 : BasePool := (.leaf ⟨((7217, 1450, -706),
    (1270, -7105, -1610), (-994, 1450, -7183)), 3, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0064 : BasePool := (.leaf ⟨((-1265, 4370, 5830), (-418,
    -5951, 4370), (7274, 418, 1265)), 3, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0065 : BasePool := (.node gPool3p70_pool70Part0063
    gPool3p70_pool70Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0066 : BasePool := (.leaf ⟨((4097, -5846, 1930), (-6154,
    -3953, 1090), (170, -2210, -7055)), 4, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0067 : BasePool := (.leaf ⟨((-5345, 4886, -1498), (-4970,
    -4465, 3170), (1190, 3298, 6511)), 4, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0068 : BasePool := (.node gPool3p70_pool70Part0066
    gPool3p70_pool70Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0069 : BasePool := (.node gPool3p70_pool70Part0065
    gPool3p70_pool70Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0070 : BasePool := (.leaf ⟨((-1919, -1090,
    -7058), (6242, 3295, -2206), (3470, -6530, 65)), 3, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0071 : BasePool := (.leaf ⟨((5185, 2630, -4570),
    (-4454, 5615, -1822), (2822, 4030, 5521)), 4, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0072 : BasePool := (.node gPool3p70_pool70Part0070
    gPool3p70_pool70Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0073 : BasePool := (.leaf ⟨((4927, -3470,
    -4286), (2690, -3505, 5930), (-4814, -5510, -1073)), 1, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0074 : BasePool := (.leaf ⟨((-2737, 4234,
    -5410), (3434, 5887, 2870), (5950, -1450, -4145)), 3, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0075 : BasePool := (.node gPool3p70_pool70Part0073
    gPool3p70_pool70Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0076 : BasePool := (.node gPool3p70_pool70Part0072
    gPool3p70_pool70Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0077 : BasePool := (.node gPool3p70_pool70Part0069
    gPool3p70_pool70Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0078 : BasePool := (.leaf ⟨((5375, 4270, 2750), (-4894,
    5425, 1142), (-1358, -2650, 6769)), 3, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0079 : BasePool := (.leaf ⟨((-4847, 4046, 3850), (-2254,
    3247, -6250), (-5110, -5270, -895)), 3, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0080 : BasePool := (.node gPool3p70_pool70Part0078
    gPool3p70_pool70Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0081 : BasePool := (.leaf ⟨((-5423, -4930, 986), (4990,
    -5455, 170), (614, 790, 7327)), 4, 2, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0082 : BasePool := (.leaf ⟨((-7105, -1670, -1190), (1450,
    -1057, -7174), (1450, -7126, 1343)), 4, 6, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0083 : BasePool := (.node gPool3p70_pool70Part0081
    gPool3p70_pool70Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0084 : BasePool := (.node gPool3p70_pool70Part0080
    gPool3p70_pool70Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0085 : BasePool := (.leaf ⟨((5425, -3850, -3230), (-442,
    4369, -5950), (5006, 4558, 2975)), 3, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0086 : BasePool := (.leaf ⟨((5521, -4570, -1822), (2822,
    5185, -4454), (4030, 2630, 5615)), 4, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0087 : BasePool := (.node gPool3p70_pool70Part0085
    gPool3p70_pool70Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0088 : BasePool := (.leaf ⟨((769, 3142, -6650), (1190,
    6545,
    3230), (7258, -1406, 175)), 1, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0089 : BasePool := (.leaf ⟨((-5185, -170, -5270), (-2602,
    6511, 2350), (4586, 3502, -4625)), 4, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0090 : BasePool := (.node gPool3p70_pool70Part0088
    gPool3p70_pool70Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0091 : BasePool := (.node gPool3p70_pool70Part0087
    gPool3p70_pool70Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0092 : BasePool := (.node gPool3p70_pool70Part0084
    gPool3p70_pool70Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0093 : BasePool := (.node gPool3p70_pool70Part0077
    gPool3p70_pool70Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0094 : BasePool := (.leaf ⟨((-1247, -754, 7250), (-6946,
    2353, -950), (-2210, -6970,
    -1105)), 4, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0095 : BasePool := (.leaf ⟨((-6593, 2074, -2630), (2326,
    -1343, -6890), (-2410, -6970,
    545)), 1, 4, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0096 : BasePool := (.node gPool3p70_pool70Part0094
    gPool3p70_pool70Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0097 : BasePool := (.leaf ⟨((-5185, 170, 5270), (-1462,
    7055, -1666), (-5066, -2210,
    -4913)), 1, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0098 : BasePool := (.leaf ⟨((5235, -4068, -3276), (5220,
    3915, 3480), (-180, -4776,
    5643)), 0, 6, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0099 : BasePool := (.node gPool3p70_pool70Part0097
    gPool3p70_pool70Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0100 : BasePool := (.node gPool3p70_pool70Part0096
    gPool3p70_pool70Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0101 : BasePool := (.leaf ⟨((-145, -7030, -2290), (7366,
    -335, 562), (-638,
    -2270, 7009)), 1, 3, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0102 : BasePool := (.leaf ⟨((1343, -6970, -2074), (6890,
    545, 2630), (-2326, -2410,
    6593)), 1, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0103 : BasePool := (.node gPool3p70_pool70Part0101
    gPool3p70_pool70Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0104 : BasePool := (.leaf ⟨((785, 6770, 2870), (-1666,
    2975,
    -6562), (-7162, 50,
    1841)), 1, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0105 : BasePool := (.leaf ⟨((2017, -7106, -350), (-1694,
    -833, 7150), (-6910, -1870,
    -1855)), 1, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0106 : BasePool := (.node gPool3p70_pool70Part0104
    gPool3p70_pool70Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0107 : BasePool := (.node gPool3p70_pool70Part0103
    gPool3p70_pool70Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0108 : BasePool := (.node gPool3p70_pool70Part0100
    gPool3p70_pool70Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0109 : BasePool := (.leaf ⟨((4591, -2738, 5110), (3730,
    6385, 70),
    (-4438, 2534, 5345)), 1, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0110 : BasePool := (.leaf ⟨((7295, -898, -814), (-1090,
    -2689, -6802), (530,
    6830, -2785)), 1, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0111 : BasePool := (.node gPool3p70_pool70Part0109
    gPool3p70_pool70Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0112 : BasePool := (.leaf ⟨((-6545, -3230, -1190), (3410,
    -6433, -1294),
    (-470, -1694, 7183)), 1, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0113 : BasePool := (.leaf ⟨((545, -7090, 2030), (-4130,
    1393, 5974), (-6110,
    -1574, -3857)), 1, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0114 : BasePool := (.node gPool3p70_pool70Part0112
    gPool3p70_pool70Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0115 : BasePool := (.node gPool3p70_pool70Part0111
    gPool3p70_pool70Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0116 : BasePool := (.leaf ⟨((-3505, 6446, -922), (-3470,
    -2735,
    -5930), (-5510, -2378, 4321)), 1, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0117 : BasePool := (.leaf ⟨((6145, 1450, 3850), (1450,
    5713,
    -4466), (-3850, 4466, 4463)), 1, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0118 : BasePool := (.node gPool3p70_pool70Part0116
    gPool3p70_pool70Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0119 : BasePool := (.leaf ⟨((6145, 4102, -314), (-3290,
    4561,
    -4802), (-2470, 4130, 5615)), 1, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0120 : BasePool := (.leaf ⟨((5375, -4762, 1766), (-1850,
    559, 7138),
    (-4730, -5630, -785)), 1, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0121 : BasePool := (.node gPool3p70_pool70Part0119
    gPool3p70_pool70Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0122 : BasePool := (.node gPool3p70_pool70Part0118
    gPool3p70_pool70Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0123 : BasePool := (.node gPool3p70_pool70Part0115
    gPool3p70_pool70Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0124 : BasePool := (.node gPool3p70_pool70Part0108
    gPool3p70_pool70Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0125 : BasePool := (.node gPool3p70_pool70Part0093
    gPool3p70_pool70Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0126 : BasePool := (.node gPool3p70_pool70Part0062
    gPool3p70_pool70Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0127 : BasePool := (.leaf ⟨((-2975, 6154, -2822), (1270,
    3535, 6370), (6650, 2078, -2479)), 1, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0128 : BasePool := (.leaf ⟨((-4495, 5390, -2330), (-5858,
    -4319, 1310), (-406, 2642, 6895)), 2, 1, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0129 : BasePool := (.node gPool3p70_pool70Part0127
    gPool3p70_pool70Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0130 : BasePool := (.leaf ⟨((-1919, 1090, 7058), (-6242,
    3295, -2206), (-3470, -6530, 65)), 2, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0131 : BasePool := (.leaf ⟨((4207, -1910, 5774), (2650,
    6895, 350), (-5474, 1870, 4607)), 2, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0132 : BasePool := (.node gPool3p70_pool70Part0130
    gPool3p70_pool70Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0133 : BasePool := (.node gPool3p70_pool70Part0129
    gPool3p70_pool70Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0134 : BasePool := (.leaf ⟨((2737, -1190, -6766), (-5830,
    -4255, -1610), (-3634, 5930, -2513)), 2, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0135 : BasePool := (.leaf ⟨((-3089, -2330, 6302), (6698,
    -1615, 2686), (530, 6830, 2785)), 2, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0136 : BasePool := (.node gPool3p70_pool70Part0134
    gPool3p70_pool70Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0137 : BasePool := (.leaf ⟨((-4223, 3214, 5150), (5714,
    4223, 2050), (-2050, 5150, -4895)), 2, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0138 : BasePool := (.leaf ⟨((-6815, -1778, -2254), (2030,
    1121, -7022), (2030, -7090, -545)), 2, 5, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0139 : BasePool := (.node gPool3p70_pool70Part0137
    gPool3p70_pool70Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0140 : BasePool := (.node gPool3p70_pool70Part0136
    gPool3p70_pool70Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0141 : BasePool := (.node gPool3p70_pool70Part0133
    gPool3p70_pool70Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0142 : BasePool := (.leaf ⟨((6385, -254, 3722), (3470,
    -2305, -6110), (1370, 7022, -1871)), 2, 6,
    6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0143 : BasePool := (.leaf ⟨((-6815, 2030, -2030), (-2338,
    -6959, 890), (-1666, 1462, 7055)), 3, 1, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0144 : BasePool := (.node gPool3p70_pool70Part0142
    gPool3p70_pool70Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0145 : BasePool := (.leaf ⟨((-6847, -2546, -1150), (-754,
    -1247, 7250), (-2690, 6830, 895)), 3, 1,
    11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0146 : BasePool := (.leaf ⟨((-4975, -4730, 2750), (2134,
    1745, 6862), (-5038, 5410, 191)), 3, 2, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0147 : BasePool := (.node gPool3p70_pool70Part0145
    gPool3p70_pool70Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0148 : BasePool := (.node gPool3p70_pool70Part0144
    gPool3p70_pool70Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0149 : BasePool := (.leaf ⟨((5089, -5230, 1198), (-5198,
    -5215, -686), (1330, -370, -7265)),
    3, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0150 : BasePool := (.leaf ⟨((-6641, -2662, 1870), (-3190,
    4495, -4930), (638, -5234, -5185)), 3,
    4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0151 : BasePool := (.node gPool3p70_pool70Part0149
    gPool3p70_pool70Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0152 : BasePool := (.leaf ⟨((3103, 3746, -5570), (-754,
    -5903, -4390), (-6670, 2410, -2095)),
    3, 4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0153 : BasePool := (.leaf ⟨((-1825, 2350, 6770), (6862,
    -1441, 2350), (2066, 6862, -1825)), 3, 4,
    8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0154 : BasePool := (.node gPool3p70_pool70Part0152
    gPool3p70_pool70Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0155 : BasePool := (.node gPool3p70_pool70Part0151
    gPool3p70_pool70Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0156 : BasePool := (.node gPool3p70_pool70Part0148
    gPool3p70_pool70Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0157 : BasePool := (.node gPool3p70_pool70Part0141
    gPool3p70_pool70Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0158 : BasePool := (.leaf ⟨((-6767, 2906, 670), (2806,
    6767,
    -1010),
    (-1010, -670, -7295)), 3, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0159 : BasePool := (.leaf ⟨((-145, 6910, 2630), (-638,
    2609,
    -6890),
    (-7366, -362, 545)), 3, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0160 : BasePool := (.node gPool3p70_pool70Part0158
    gPool3p70_pool70Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0161 : BasePool := (.leaf ⟨((-6335, 3746, -722), (2030,
    4495, 5510),
    (3230, 4522, -4879)), 3, 5, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0162 : BasePool := (.leaf ⟨((-5425, -4682, 1826), (3850,
    -5599, -2918),
    (3230, -1190, 6545)), 3, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0163 : BasePool := (.node gPool3p70_pool70Part0161
    gPool3p70_pool70Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0164 : BasePool := (.node gPool3p70_pool70Part0160
    gPool3p70_pool70Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0165 : BasePool := (.leaf ⟨((-2975, 2822, 6154), (-6650,
    -2479, -2078), (1270, -6370, 3535)), 3, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0166 : BasePool := (.leaf ⟨((4255, -4510, -4030), (3698,
    5839,
    -2630), (4786, -502, 5615)), 4, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0167 : BasePool := (.node gPool3p70_pool70Part0165
    gPool3p70_pool70Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0168 : BasePool := (.leaf ⟨((-4319, 5390, 2642), (-5858,
    -4495, -406), (1310, -2330, 6895)), 4, 3, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0169 : BasePool := (.leaf ⟨((6785, 1870, -2270), (398,
    -6239,
    -3950), (-2914, 3502, -5825)), 4, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0170 : BasePool := (.node gPool3p70_pool70Part0168
    gPool3p70_pool70Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0171 : BasePool := (.node gPool3p70_pool70Part0167
    gPool3p70_pool70Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0172 : BasePool := (.node gPool3p70_pool70Part0164
    gPool3p70_pool70Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0173 : BasePool := (.leaf ⟨((-7201, -1682,
    -50), (1090, -4495, -5770), (1282, -5626, 4625)), 4, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0174 : BasePool := (.leaf ⟨((6671, -1778, 2650),
    (1490, -3695, -6230), (2822, 6154, -2975)), 4, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0175 : BasePool := (.node gPool3p70_pool70Part0173
    gPool3p70_pool70Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0176 : BasePool := (.leaf ⟨((-7105, -1610,
    1270), (1450, -7183, -994), (1450, -706, 7217)), 4, 5, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0177 : BasePool := (.leaf ⟨((-7135, -1406, 1342),
    (-530, -3505, -6490), (1870, -6358, 3281)), 4, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0178 : BasePool := (.node gPool3p70_pool70Part0176
    gPool3p70_pool70Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0179 : BasePool := (.node gPool3p70_pool70Part0175
    gPool3p70_pool70Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0180 : BasePool := (.leaf ⟨((-1105,
    -2210, 6970), (-3250, 6463, 1534), (-6550, -2834, -1937)), 4, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0181 : BasePool := (.leaf ⟨((7295,
    1078, -554), (1190, -5729, 4522), (230, -4550, -5825)), 4, 6, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0182 : BasePool := (.node gPool3p70_pool70Part0180
    gPool3p70_pool70Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0183 : BasePool := (.leaf ⟨((3695,
    502, -6386), (4090, 5489, 2798), (4930, -4930, 2465)), 4, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0184 : BasePool := (.leaf ⟨((1105, 7310,
    170), (-2414, 527, -6970), (-6902, 986, 2465)), 4, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0185 : BasePool := (.node gPool3p70_pool70Part0183
    gPool3p70_pool70Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0186 : BasePool := (.node gPool3p70_pool70Part0182
    gPool3p70_pool70Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0187 : BasePool := (.node gPool3p70_pool70Part0179
    gPool3p70_pool70Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0188 : BasePool := (.node gPool3p70_pool70Part0172
    gPool3p70_pool70Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0189 : BasePool := (.node gPool3p70_pool70Part0157
    gPool3p70_pool70Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0190 : BasePool := (.leaf ⟨((-65, 6530, 3470), (-6158,
    -1969, 3590), (4094, -2858, 5455)), 4, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0191 : BasePool := (.leaf ⟨((-1871, -6778, -2290), (6550,
    -2575, 2270), (-2878, -1454, 6655)), 4, 1, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0192 : BasePool := (.node gPool3p70_pool70Part0190
    gPool3p70_pool70Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0193 : BasePool := (.leaf ⟨((6385, -670, -3670), (-2942,
    3569, -5770), (2294, 6442, 2815)), 4, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0194 : BasePool := (.leaf ⟨((3857, -3074, 5510), (-5974,
    -3857, 2030), (2030, -5510, -4495)), 3, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0195 : BasePool := (.node gPool3p70_pool70Part0193
    gPool3p70_pool70Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0196 : BasePool := (.node gPool3p70_pool70Part0192
    gPool3p70_pool70Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0197 : BasePool := (.leaf ⟨((2465, 4930, -4930), (-1234,
    5455, 4838), (6862, -790, 2641)), 3, 2,
    16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0198 : BasePool := (.leaf ⟨((-385, 4798, 5614), (-6670,
    -2639, 1798), (3170, -4970, 4465)), 4, 5, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0199 : BasePool := (.node gPool3p70_pool70Part0197
    gPool3p70_pool70Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0200 : BasePool := (.leaf ⟨((4577, -4814, -3250), (2686,
    5423, -4250), (5150, 1450, 5105)), 3, 1, 5,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0201 : BasePool := (.leaf ⟨((1855, 350, 7150), (3730,
    6257,
    -1274), (-6110, 3926, 1393)), 3, 5, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0202 : BasePool := (.node gPool3p70_pool70Part0200
    gPool3p70_pool70Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0203 : BasePool := (.node gPool3p70_pool70Part0199
    gPool3p70_pool70Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0204 : BasePool := (.node gPool3p70_pool70Part0196
    gPool3p70_pool70Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0205 : BasePool := (.leaf ⟨((-2465, 6554, 2378), (-4930,
    145, -5510), (-4930, -3422, 4321)),
    4, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0206 : BasePool := (.leaf ⟨((-4303, -4954, -3410),
    (-5654,
    1903, 4370), (-2050, 5150, -4895)), 2,
    1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0207 : BasePool := (.node gPool3p70_pool70Part0205
    gPool3p70_pool70Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0208 : BasePool := (.leaf ⟨((5263, -2234, -4690), (-4234,
    -5713, -2030), (-3010, 4130,
    -5345)), 2, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0209 : BasePool := (.leaf ⟨((6145, 1150, 3950), (3470,
    -5263, -3866), (2210, 5066,
    -4913)), 2, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0210 : BasePool := (.node gPool3p70_pool70Part0208
    gPool3p70_pool70Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0211 : BasePool := (.node gPool3p70_pool70Part0207
    gPool3p70_pool70Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0212 : BasePool := (.leaf ⟨((-4895, -5150, -2050), (2050,
    -4223, 5714),
    (-5150, 3214, 4223)), 2, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0213 : BasePool := (.leaf ⟨((-1615, 4930, 5270), (-2914,
    4495, -5098),
    (-6602, -3190, 961)), 3, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0214 : BasePool := (.node gPool3p70_pool70Part0212
    gPool3p70_pool70Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0215 : BasePool := (.leaf ⟨((-3089, 6698, 530), (-2330,
    -1615, 6830),
    (6302, 2686, 2785)), 4, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0216 : BasePool := (.leaf ⟨((-6385, -3026, 2182), (670,
    -5185, -5230), (3670,
    -4318, 4751)), 4, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0217 : BasePool := (.node gPool3p70_pool70Part0215
    gPool3p70_pool70Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0218 : BasePool := (.node gPool3p70_pool70Part0214
    gPool3p70_pool70Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0219 : BasePool := (.node gPool3p70_pool70Part0211
    gPool3p70_pool70Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0220 : BasePool := (.node gPool3p70_pool70Part0204
    gPool3p70_pool70Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0221 : BasePool := (.leaf ⟨((3295, -3046, -5878),
    (3670, 6305, -1210), (5510, -2378, 4321)), 4, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0222 : BasePool := (.leaf ⟨((1135, -7306, 142), (4730,
    625, -5650), (5570, 958, 4769)), 3, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0223 : BasePool := (.node gPool3p70_pool70Part0221
    gPool3p70_pool70Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0224 : BasePool := (.leaf ⟨((-3505, -2690, 5930), (3470,
    4927, 4286), (-5510, 4814, -1073)), 3, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0225 : BasePool := (.leaf ⟨((385, 7370, 470), (1466, 385,
    -7238), (-7238, 470, -1441)), 4, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0226 : BasePool := (.node gPool3p70_pool70Part0224
    gPool3p70_pool70Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0227 : BasePool := (.node gPool3p70_pool70Part0223
    gPool3p70_pool70Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0228 : BasePool := (.leaf ⟨((-6785, 2570, 1430),
    (694, -2095, 7058), (2858, 6610, 1681)), 4, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0229 : BasePool := (.leaf ⟨((-145, 1450, -7250), (-7030,
    -2273, -314), (-2290, 6886, 1423)), 4, 5, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0230 : BasePool := (.node gPool3p70_pool70Part0228
    gPool3p70_pool70Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0231 : BasePool := (.leaf ⟨((-6815, 2842, -406),
    (2030, 4031, -5858), (-2030, -5510, -4495)), 2, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0232 : BasePool := (.leaf ⟨((-2161, -6698, 2270),
    (-6970, 1615, -1870), (1198, -2686, -6785)), 3, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0233 : BasePool := (.node gPool3p70_pool70Part0231
    gPool3p70_pool70Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0234 : BasePool := (.node gPool3p70_pool70Part0230
    gPool3p70_pool70Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0235 : BasePool := (.node gPool3p70_pool70Part0227
    gPool3p70_pool70Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0236 : BasePool := (.leaf ⟨((-5999, 3818, -2030), (-230,
    3185, 6670), (4318, 5474, -2465)), 3, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0237 : BasePool := (.leaf ⟨((271,
    22, -7390), (-6550, 3425, -230), (3422, 6554, 145)), 2, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0238 : BasePool := (.node gPool3p70_pool70Part0236
    gPool3p70_pool70Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0239 : BasePool := (.leaf ⟨((7105,
    -986, -1798), (-1670, -6545, -3010), (-1190, 3298, -6511)), 2, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0240 : BasePool := (.leaf ⟨((-895, 6250,
    3850), (-7250, -145, -1450), (-1150, -3950, 6145)), 4, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0241 : BasePool := (.node gPool3p70_pool70Part0239
    gPool3p70_pool70Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0242 : BasePool := (.node gPool3p70_pool70Part0238
    gPool3p70_pool70Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0243 : BasePool := (.leaf ⟨((-6655, 2290, -2270), (2890,
    6545, -1870), (1430, -2570, -6785)), 4, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0244 : BasePool := (.leaf ⟨((-6001, 4318, 170), (1310,
    2095,
    -6970), (-4118, -5626, -2465)), 3, 4, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0245 : BasePool := (.node gPool3p70_pool70Part0243
    gPool3p70_pool70Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0246 : BasePool := (.leaf ⟨((1601, -4118, 5930), (-6970,
    -2465, 170), (1882, -5626, -4415)), 3, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0247 : BasePool := (.leaf ⟨((-4577, 1490, -5614), (-5410,
    -3695, 3430), (-2114, 6230, 3377)), 4, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0248 : BasePool := (.node gPool3p70_pool70Part0246
    gPool3p70_pool70Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0249 : BasePool := (.node gPool3p70_pool70Part0245
    gPool3p70_pool70Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0250 : BasePool := (.node gPool3p70_pool70Part0242
    gPool3p70_pool70Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0251 : BasePool := (.node gPool3p70_pool70Part0235
    gPool3p70_pool70Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0252 : BasePool := (.node gPool3p70_pool70Part0220
    gPool3p70_pool70Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0253 : BasePool := (.node gPool3p70_pool70Part0189
    gPool3p70_pool70Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0254 : BasePool := (.node gPool3p70_pool70Part0126
    gPool3p70_pool70Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0255 : BasePool := (.leaf ⟨((3185, -230, 6670), (4186,
    5825,
    -1798),
    (-5198, 4550, 2639)), 4, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0256 : BasePool := (.leaf ⟨((145, -7390, 230), (-3190,
    145,
    6670), (-6670,
    -230, -3185)), 4, 0, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0257 : BasePool := (.node gPool3p70_pool70Part0255
    gPool3p70_pool70Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0258 : BasePool := (.leaf ⟨((-3089, 6698, -530), (-2330,
    -1615, -6830),
    (-6302, -2686, 2785)), 3, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0259 : BasePool := (.leaf ⟨((929, 7078, 1930), (4390,
    -2095,
    5570), (5878,
    446, -4465)), 4, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0260 : BasePool := (.node gPool3p70_pool70Part0258
    gPool3p70_pool70Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0261 : BasePool := (.node gPool3p70_pool70Part0257
    gPool3p70_pool70Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0262 : BasePool := (.leaf ⟨((-1919, -3470, 6242), (7058,
    65,
    2206),
    (-1090, 6530, 3295)), 2, 3, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0263 : BasePool := (.leaf ⟨((1825, -62, 7166), (2350,
    6991,
    -538), (-6770,
    2410, 1745)), 2, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0264 : BasePool := (.node gPool3p70_pool70Part0262
    gPool3p70_pool70Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0265 : BasePool := (.leaf ⟨((-6721, 2422, 1910), (2890,
    6545, 1870), (-1078,
    2446, -6895)), 3, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0266 : BasePool := (.leaf ⟨((1679, 6490, -3122), (7078,
    -895, 1946), (1330, -3430,
    -6415)), 4, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0267 : BasePool := (.node gPool3p70_pool70Part0265
    gPool3p70_pool70Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0268 : BasePool := (.node gPool3p70_pool70Part0264
    gPool3p70_pool70Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0269 : BasePool := (.node gPool3p70_pool70Part0261
    gPool3p70_pool70Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0270 : BasePool := (.leaf ⟨((545, -4454, 5878), (6970,
    -1615,
    -1870), (2410, 5678, 4079)), 4, 5, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0271 : BasePool := (.leaf ⟨((1105, 2414, 6902), (6370,
    -3745, 290),
    (3590, 5902, -2639)), 4, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0272 : BasePool := (.node gPool3p70_pool70Part0270
    gPool3p70_pool70Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0273 : BasePool := (.leaf ⟨((-4495, -5390, -2330), (5858,
    -4319,
    -1310), (-406, -2642, 6895)), 4, 4, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0274 : BasePool := (.leaf ⟨((6511, -3298, 1190), (3502,
    6239, -1870),
    (-170, 2210, 7055)), 4, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0275 : BasePool := (.node gPool3p70_pool70Part0273
    gPool3p70_pool70Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0276 : BasePool := (.node gPool3p70_pool70Part0272
    gPool3p70_pool70Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0277 : BasePool := (.leaf ⟨((6385, -1370, -3470), (-2030,
    4495, -5510), (3130, 5710, 3505)), 1, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0278 : BasePool := (.leaf ⟨((4255, 5630, -2210), (-5930,
    4415,
    -170), (1190, 1870, 7055)), 3, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0279 : BasePool := (.node gPool3p70_pool70Part0277
    gPool3p70_pool70Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0280 : BasePool := (.leaf ⟨((-895, -6250, -3850), (7250,
    -145,
    -1450), (1150, -3950, 6145)), 1, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0281 : BasePool := (.leaf ⟨((4465, 5570, -1930), (-4970,
    2255,
    -4990), (-3170, 4310, 5105)), 4, 0, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0282 : BasePool := (.node gPool3p70_pool70Part0280
    gPool3p70_pool70Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0283 : BasePool := (.node gPool3p70_pool70Part0279
    gPool3p70_pool70Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0284 : BasePool := (.node gPool3p70_pool70Part0276
    gPool3p70_pool70Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0285 : BasePool := (.node gPool3p70_pool70Part0269
    gPool3p70_pool70Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0286 : BasePool := (.leaf ⟨((5835,
    3780, -2520), (4284, -3213, 5100), (1512, -5484, -4725)), 0, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0287 : BasePool := (.leaf ⟨((-4131,
    -5208, 3240), (-408, 4131, 6120), (-6120, 3240, -2595)), 0, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0288 : BasePool := (.node gPool3p70_pool70Part0286
    gPool3p70_pool70Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0289 : BasePool := (.leaf ⟨((-1827, -6264, -3480), (1800,
    3075, -6480), (6936, -2448, 765)), 0, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0290 : BasePool := (.leaf ⟨((-7201, 782, 1490), (1630,
    1615,
    7030), (418, 7174, -1745)), 1, 1, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0291 : BasePool := (.node gPool3p70_pool70Part0289
    gPool3p70_pool70Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0292 : BasePool := (.node gPool3p70_pool70Part0288
    gPool3p70_pool70Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0293 : BasePool := (.leaf ⟨((-4369, -5542, 2210), (2410,
    -4145, -5630), (5458, -2606, 4255)), 1, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0294 : BasePool := (.leaf ⟨((-2239, -2602, -6550), (7030,
    -335, -2270), (502, -6914, 2575)), 1, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0295 : BasePool := (.node gPool3p70_pool70Part0293
    gPool3p70_pool70Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0296 : BasePool := (.leaf ⟨((1615, 1870, 6970), (-5678,
    -4079, 2410), (4454, -5878, 545)), 1, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0297 : BasePool := (.leaf ⟨((-3361, -1930, -6298), (698,
    -7135, 1814), (-6550, 230, 3425)), 1, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0298 : BasePool := (.node gPool3p70_pool70Part0296
    gPool3p70_pool70Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0299 : BasePool := (.node gPool3p70_pool70Part0295
    gPool3p70_pool70Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0300 : BasePool := (.node gPool3p70_pool70Part0292
    gPool3p70_pool70Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0301 : BasePool := (.leaf ⟨((6385, 3670, 670), (-2294,
    2815,
    6442), (2942, -5770, 3569)), 1,
    3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0302 : BasePool := (.leaf ⟨((-4591, 5150, -2662), (-562,
    -3775, -6334), (-5770, -3730, 2735)), 1, 3,
    11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0303 : BasePool := (.node gPool3p70_pool70Part0301
    gPool3p70_pool70Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0304 : BasePool := (.leaf ⟨((-2543, -5510, -4226), (6250,
    145, -3950), (3026, -4930, 4607)), 1,
    3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0305 : BasePool := (.leaf ⟨((6511, 502, -3470), (-170,
    -7265, -1370), (-3502, 1286, -6385)), 1, 4, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0306 : BasePool := (.node gPool3p70_pool70Part0304
    gPool3p70_pool70Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0307 : BasePool := (.node gPool3p70_pool70Part0303
    gPool3p70_pool70Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0308 : BasePool := (.leaf ⟨((-145, 7106, 2042), (4930,
    1615,
    -5270), (-5510, 1258, -4769)),
    1, 6, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0309 : BasePool := (.leaf ⟨((-4945, 5474, 518), (2030,
    2465,
    -6670), (-5110, -4318, -3151)), 1, 6,
    3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0310 : BasePool := (.node gPool3p70_pool70Part0308
    gPool3p70_pool70Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0311 : BasePool := (.leaf ⟨((2015, 6434, 3038), (-3170,
    -2015, 6370), (6370, -3038, 2209)), 1, 6,
    14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0312 : BasePool := (.leaf ⟨((-1825, -2350, -6770),
    (-6862,
    -1441, 2350), (-2066, 6862, -1825)), 2, 1, 5,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0313 : BasePool := (.node gPool3p70_pool70Part0311
    gPool3p70_pool70Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0314 : BasePool := (.node gPool3p70_pool70Part0310
    gPool3p70_pool70Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0315 : BasePool := (.node gPool3p70_pool70Part0307
    gPool3p70_pool70Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0316 : BasePool := (.node gPool3p70_pool70Part0300
    gPool3p70_pool70Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0317 : BasePool := (.node gPool3p70_pool70Part0285
    gPool3p70_pool70Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0318 : BasePool := (.leaf ⟨((2737, 6766, 1190), (-3634,
    2513, -5930),
    (-5830, 1610, 4255)), 2, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0319 : BasePool := (.leaf ⟨((5633, 4394, -1910), (106,
    2833,
    6830), (4790,
    -5230, 2095)), 2, 1, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0320 : BasePool := (.node gPool3p70_pool70Part0318
    gPool3p70_pool70Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0321 : BasePool := (.leaf ⟨((-2689, 1610, -6698), (1798,
    7105, 986), (6650,
    -1270, -2975)), 2, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0322 : BasePool := (.leaf ⟨((-7217, -1610, -94), (-790,
    3905, -6230), (1406, -6070,
    -3983)), 2, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0323 : BasePool := (.node gPool3p70_pool70Part0321
    gPool3p70_pool70Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0324 : BasePool := (.node gPool3p70_pool70Part0320
    gPool3p70_pool70Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0325 : BasePool := (.leaf ⟨((2975, 6230, 2650), (6154,
    -3695, 1778),
    (2822, 1490, -6671)), 2, 3, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0326 : BasePool := (.leaf ⟨((-6305, -1010, -3730),
    (-3662,
    3841, 5150),
    (1234, 6238, -3775)), 2, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0327 : BasePool := (.node gPool3p70_pool70Part0325
    gPool3p70_pool70Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0328 : BasePool := (.leaf ⟨((2737, 2134, 6530), (-3434,
    -5663, 3290),
    (5950, -4250, -1105)), 2, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0329 : BasePool := (.leaf ⟨((-1855, -1666, -6962),
    (-1870,
    7055, -1190),
    (6910, 1462, -2191)), 2, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0330 : BasePool := (.node gPool3p70_pool70Part0328
    gPool3p70_pool70Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0331 : BasePool := (.node gPool3p70_pool70Part0327
    gPool3p70_pool70Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0332 : BasePool := (.node gPool3p70_pool70Part0324
    gPool3p70_pool70Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0333 : BasePool := (.leaf ⟨((-4495, 5510, -2030),
    (2330, -673, -6986), (-5390, -4886, -1327)), 2, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0334 : BasePool := (.leaf ⟨((7105, 1190, -1670),
    (-1798, 6511, -3010), (986, 3298, 6545)), 3, 1, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0335 : BasePool := (.node gPool3p70_pool70Part0333
    gPool3p70_pool70Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0336 : BasePool := (.leaf ⟨((-5489, -502, 4930),
    (4090, 3695, 4930), (-2798, 6386, -2465)), 3, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0337 : BasePool := (.leaf ⟨((4063, -1666, 5950), (-6034,
    463, 4250), (-1330, -7190, -1105)), 3, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0338 : BasePool := (.node gPool3p70_pool70Part0336
    gPool3p70_pool70Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0339 : BasePool := (.node gPool3p70_pool70Part0335
    gPool3p70_pool70Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0340 : BasePool := (.leaf ⟨((3281, 6358, -1870),
    (6490, -3505, -530), (-1342, -1406, -7135)), 3, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0341 : BasePool := (.leaf ⟨((-4369, -5042, -3190),
    (-2210, -2305, 6670), (-5542, 4894, -145)), 3, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0342 : BasePool := (.node gPool3p70_pool70Part0340
    gPool3p70_pool70Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0343 : BasePool := (.leaf ⟨((5713, -1450,
    -4466), (4390, 4145, 4270), (1666, -5950, 4063)), 3, 2, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0344 : BasePool := (.leaf ⟨((799, 4130, 6082),
    (4318, -5215, 2974), (5950, 3230, -2975)), 3, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0345 : BasePool := (.node gPool3p70_pool70Part0343
    gPool3p70_pool70Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0346 : BasePool := (.node gPool3p70_pool70Part0342
    gPool3p70_pool70Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0347 : BasePool := (.node gPool3p70_pool70Part0339
    gPool3p70_pool70Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0348 : BasePool := (.node gPool3p70_pool70Part0332
    gPool3p70_pool70Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0349 : BasePool := (.leaf ⟨((1343, 5110, 5174), (1190,
    -5345, 4970), (7174, -70, -1793)), 3, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0350 : BasePool := (.leaf ⟨((2111, -1610, 6902), (-6202,
    -3905, 986), (3430, -6070, -2465)), 3, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0351 : BasePool := (.node gPool3p70_pool70Part0349
    gPool3p70_pool70Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0352 : BasePool := (.leaf ⟨((-7057, 826, -2050), (-874,
    -7343, 50), (-2030, 290, 7105)), 3, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0353 : BasePool := (.leaf ⟨((3487,
    5234, -3890), (2434, -5137, -4730), (-6050, 950, -4145)), 3, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0354 : BasePool := (.node gPool3p70_pool70Part0352
    gPool3p70_pool70Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0355 : BasePool := (.node gPool3p70_pool70Part0351
    gPool3p70_pool70Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0356 : BasePool := (.leaf ⟨((-6991, -62, -2410), (-2350,
    1825, 6770), (538, 7166, -1745)), 3, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0357 : BasePool := (.leaf ⟨((-4495, 5098, -2914), (-3190,
    961, 6602), (4930, 5270, 1615)), 3, 6, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0358 : BasePool := (.node gPool3p70_pool70Part0356
    gPool3p70_pool70Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0359 : BasePool := (.leaf ⟨((2017, 7106, 350), (1694,
    -833,
    7150), (6910, -1870, -1855)), 4, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0360 : BasePool := (.leaf ⟨((-4751,
    -4318, -3670), (-5230, 5185, 670), (2182, 3026, -6385)), 4, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0361 : BasePool := (.node gPool3p70_pool70Part0359
    gPool3p70_pool70Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0362 : BasePool := (.node gPool3p70_pool70Part0358
    gPool3p70_pool70Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0363 : BasePool := (.node gPool3p70_pool70Part0355
    gPool3p70_pool70Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0364 : BasePool := (.leaf ⟨((3313, 1034, 6530), (-134,
    7313,
    -1090), (-6610, 370, 3295)), 4, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0365 : BasePool := (.leaf ⟨((3857, 2926, 5590), (-3074,
    6593, -1330), (-5510, -1630, 4655)), 4, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0366 : BasePool := (.node gPool3p70_pool70Part0364
    gPool3p70_pool70Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0367 : BasePool := (.leaf ⟨((-5567, -4306, 2270), (3694,
    -5983, -2290), (3170, -590, 6655)), 4, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0368 : BasePool := (.leaf ⟨((-6335, -3430, 1670), (314,
    -3695, -6398), (3802, -5410, 3311)), 4, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0369 : BasePool := (.node gPool3p70_pool70Part0367
    gPool3p70_pool70Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0370 : BasePool := (.node gPool3p70_pool70Part0366
    gPool3p70_pool70Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0371 : BasePool := (.leaf ⟨((-6655, -3170, -590), (2834,
    -5105, -4538), (1538, -4310, 5809)), 4, 2, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0372 : BasePool := (.leaf ⟨((3103, -1450, 6554), (-4310,
    5105, 3170), (-5146, -5150, 1297)), 4, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0373 : BasePool := (.node gPool3p70_pool70Part0371
    gPool3p70_pool70Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0374 : BasePool := (.leaf ⟨((-6161, 698, -4030), (-4090,
    -1055, 6070), (-2, 7286, 1265)), 4, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0375 : BasePool := (.leaf ⟨((-6463, -1766, 3130), (-166,
    -6287, -3890), (3590, -3470, 5455)), 4, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0376 : BasePool := (.node gPool3p70_pool70Part0374
    gPool3p70_pool70Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0377 : BasePool := (.node gPool3p70_pool70Part0373
    gPool3p70_pool70Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0378 : BasePool := (.node gPool3p70_pool70Part0370
    gPool3p70_pool70Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0379 : BasePool := (.node gPool3p70_pool70Part0363
    gPool3p70_pool70Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0380 : BasePool := (.node gPool3p70_pool70Part0348
    gPool3p70_pool70Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0381 : BasePool := (.node gPool3p70_pool70Part0317
    gPool3p70_pool70Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0382 : BasePool := (.leaf ⟨((5615, 4522, -1646), (-2470,
    4879, 4978),
    (4130, -3230, 5215)), 4, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0383 : BasePool := (.leaf ⟨((-145, -7106, -2042), (-4930,
    1615, -5270),
    (5510, 1258, -4769)), 4, 6, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0384 : BasePool := (.node gPool3p70_pool70Part0382
    gPool3p70_pool70Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0385 : BasePool := (.leaf ⟨((-385, 5614, 4798), (-3170,
    -4465, 4970),
    (6670, -1798, 2639)), 4, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0386 : BasePool := (.leaf ⟨((-7055, -2074, 782), (-1930,
    4465, -5570), (1090,
    -5518, -4801)), 4, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0387 : BasePool := (.node gPool3p70_pool70Part0385
    gPool3p70_pool70Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0388 : BasePool := (.node gPool3p70_pool70Part0384
    gPool3p70_pool70Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0389 : BasePool := (.leaf ⟨((-5425, -5018, 274), (-2650,
    3199,
    6118), (-4270, 4390, -4145)), 4, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0390 : BasePool := (.leaf ⟨((-4255, 5830, -1610), (4030,
    1265,
    -6070), (-4510, -4370, -3905)), 4, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0391 : BasePool := (.node gPool3p70_pool70Part0389
    gPool3p70_pool70Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0392 : BasePool := (.leaf ⟨((-5185, 170, 5270), (2602,
    6511, 2350), (-4586, 3502, -4625)), 1, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0393 : BasePool := (.leaf ⟨((-5887, 3434, 2870), (4234,
    2737,
    5410), (1450, 5950, -4145)), 1, 1, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0394 : BasePool := (.node gPool3p70_pool70Part0392
    gPool3p70_pool70Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0395 : BasePool := (.node gPool3p70_pool70Part0391
    gPool3p70_pool70Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0396 : BasePool := (.node gPool3p70_pool70Part0388
    gPool3p70_pool70Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0397 : BasePool := (.leaf ⟨((-5857, -2074,
    4010), (-4426, 1343, -5770), (890, -6970, -2305)), 1, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0398 : BasePool := (.leaf ⟨((7105, -290, -2030),
    (1982, 2849, 6530), (526, -6818, 2815)), 1, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0399 : BasePool := (.node gPool3p70_pool70Part0397
    gPool3p70_pool70Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0400 : BasePool := (.leaf ⟨((5137, 4066, -3430),
    (4466, -5887, -290), (-2890, -1870, -6545)), 2, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0401 : BasePool := (.leaf ⟨((4321, -2378, 5510),
    (1210, -6305, -3670), (5878, 3046, -3295)), 2, 4, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0402 : BasePool := (.node gPool3p70_pool70Part0400
    gPool3p70_pool70Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0403 : BasePool := (.node gPool3p70_pool70Part0399
    gPool3p70_pool70Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0404 : BasePool := (.leaf ⟨((6545,
    1190, -3230), (-2918, 5599, -3850), (1826, 4682, 5425)), 2, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0405 : BasePool := (.leaf ⟨((4321, 2378,
    -5510), (-5930, 2735, -3470), (922, 6446, 3505)), 3, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0406 : BasePool := (.node gPool3p70_pool70Part0404
    gPool3p70_pool70Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0407 : BasePool := (.leaf ⟨((4607, -5774,
    350), (5474, 4207, -2650), (1870, 1910, 6895)), 3, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0408 : BasePool := (.leaf ⟨((5185, -4570, -2630),
    (2822, 5521, -4030), (4454, 1822, 5615)), 3, 1, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0409 : BasePool := (.node gPool3p70_pool70Part0407
    gPool3p70_pool70Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0410 : BasePool := (.node gPool3p70_pool70Part0406
    gPool3p70_pool70Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0411 : BasePool := (.node gPool3p70_pool70Part0403
    gPool3p70_pool70Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0412 : BasePool := (.node gPool3p70_pool70Part0396
    gPool3p70_pool70Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0413 : BasePool := (.leaf ⟨((5185, -5230, 670), (-4318,
    -4751, -3670), (3026, 2182, -6385)), 3, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0414 : BasePool := (.leaf ⟨((6433, -2806, 2330), (2506,
    6833, 1310), (-2650, -350, 6895)), 4, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0415 : BasePool := (.node gPool3p70_pool70Part0413
    gPool3p70_pool70Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0416 : BasePool := (.leaf ⟨((6511, -3010, -1798), (-3298,
    -6545, -986), (-1190, 1670, -7105)), 4, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0417 : BasePool := (.leaf ⟨((-6511, -3170, 1498), (-3298,
    4465, -4886), (1190, -4970, -5345)), 4, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0418 : BasePool := (.node gPool3p70_pool70Part0416
    gPool3p70_pool70Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0419 : BasePool := (.node gPool3p70_pool70Part0415
    gPool3p70_pool70Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0420 : BasePool := (.leaf ⟨((961, 6602, -3190), (-5270,
    -1615, -4930), (-5098, 2914, 4495)), 4, 4,
    5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0421 : BasePool := (.leaf ⟨((-6593, 1630, 2926), (1330,
    -4655, 5590), (3074, 5510, 3857)), 1, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0422 : BasePool := (.node gPool3p70_pool70Part0420
    gPool3p70_pool70Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0423 : BasePool := (.leaf ⟨((2111, -3430, -6202), (6902,
    2465, 986), (1610, -6070, 3905)), 1, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0424 : BasePool := (.leaf ⟨((-1745, 2410, -6770), (538,
    6991, 2350), (7166, 62, -1825)), 1, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0425 : BasePool := (.node gPool3p70_pool70Part0423
    gPool3p70_pool70Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0426 : BasePool := (.node gPool3p70_pool70Part0422
    gPool3p70_pool70Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0427 : BasePool := (.node gPool3p70_pool70Part0419
    gPool3p70_pool70Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0428 : BasePool := (.leaf ⟨((-3199, 4390, 5018), (-6118,
    -4145, -274), (2650, -4270, 5425)), 3, 2,
    10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0429 : BasePool := (.leaf ⟨((527, -986, 7310), (5014,
    5423,
    370), (-5410, 4930, 1055)), 3, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0430 : BasePool := (.node gPool3p70_pool70Part0428
    gPool3p70_pool70Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0431 : BasePool := (.leaf ⟨((-671, 7322, -790), (3850,
    1025,
    6230), (6278, 154, -3905)), 4, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0432 : BasePool := (.leaf ⟨((97, 7250, 1454), (-7390,
    145,
    -230), (-254, -1450, 7247)), 4, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0433 : BasePool := (.node gPool3p70_pool70Part0431
    gPool3p70_pool70Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0434 : BasePool := (.node gPool3p70_pool70Part0430
    gPool3p70_pool70Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0435 : BasePool := (.leaf ⟨((3103, -6554, 1450), (-5146,
    -1297, 5150), (-4310, -3170, -5105)), 1, 4, 13,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0436 : BasePool := (.leaf ⟨((5423, 1450, -4814), (4250,
    -5105, 3250), (-2686, -5150, -4577)), 4, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0437 : BasePool := (.node gPool3p70_pool70Part0435
    gPool3p70_pool70Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0438 : BasePool := (.leaf ⟨((671, -5678, 4690), (-6670,
    -2465, -2030), (3122, -4046, -5345)), 4, 4, 3,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0439 : BasePool := (.leaf ⟨((-7105, -1450, -1450), (290,
    -5887, 4466), (-2030, 4234, 5713)), 1, 6, 5,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0440 : BasePool := (.node gPool3p70_pool70Part0438
    gPool3p70_pool70Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0441 : BasePool := (.node gPool3p70_pool70Part0437
    gPool3p70_pool70Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0442 : BasePool := (.node gPool3p70_pool70Part0434
    gPool3p70_pool70Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0443 : BasePool := (.node gPool3p70_pool70Part0427
    gPool3p70_pool70Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0444 : BasePool := (.node gPool3p70_pool70Part0412
    gPool3p70_pool70Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0445 : BasePool := (.leaf ⟨((4945, 5110, -2030), (-518,
    3151, 6670),
    (5474, -4318, 2465)), 1, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0446 : BasePool := (.leaf ⟨((-7201, 1682, 50), (-1090,
    -4495, -5770), (-1282,
    -5626, 4625)), 1, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0447 : BasePool := (.node gPool3p70_pool70Part0445
    gPool3p70_pool70Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0448 : BasePool := (.leaf ⟨((-1457, -7226, -590), (26,
    -607,
    7370), (-7250,
    1450, 145)), 1, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0449 : BasePool := (.leaf ⟨((-4607, -3026, 4930), (4226,
    2543, 5510), (-3950, 6250,
    145)), 1, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0450 : BasePool := (.node gPool3p70_pool70Part0448
    gPool3p70_pool70Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0451 : BasePool := (.node gPool3p70_pool70Part0447
    gPool3p70_pool70Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0452 : BasePool := (.leaf ⟨((-3089, -6698, -530), (2330,
    -1615, 6830),
    (-6302, 2686, 2785)), 1, 4, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0453 : BasePool := (.leaf ⟨((3313, -1034, -6530), (134,
    7313, -1090), (6610,
    370, 3295)), 1, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0454 : BasePool := (.node gPool3p70_pool70Part0452
    gPool3p70_pool70Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0455 : BasePool := (.leaf ⟨((-1055, 6994, 2158), (-4030,
    1265, -6070),
    (-6110, -2042, 3631)), 1, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0456 : BasePool := (.leaf ⟨((6913, 1666, 2030), (434,
    4913,
    -5510), (-2590,
    5270, 4495)), 2, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0457 : BasePool := (.node gPool3p70_pool70Part0455
    gPool3p70_pool70Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0458 : BasePool := (.node gPool3p70_pool70Part0454
    gPool3p70_pool70Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0459 : BasePool := (.node gPool3p70_pool70Part0451
    gPool3p70_pool70Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0460 : BasePool := (.leaf ⟨((2305, 890, 6970), (-6662,
    2609,
    1870), (-2234, -6862, 1615)), 3, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0461 : BasePool := (.leaf ⟨((1105, 7310, -170), (-1118,
    -1,
    -7310),
    (-7226, 1118, 1105)), 3, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0462 : BasePool := (.node gPool3p70_pool70Part0460
    gPool3p70_pool70Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0463 : BasePool := (.leaf ⟨((-2479, -2078, 6650), (6370,
    -3535,
    1270), (2822, 6154, 2975)), 3, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0464 : BasePool := (.leaf ⟨((-847, 7246, -1210), (7346,
    847,
    -70), (70,
    -1210, -7295)), 3, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0465 : BasePool := (.node gPool3p70_pool70Part0463
    gPool3p70_pool70Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0466 : BasePool := (.node gPool3p70_pool70Part0462
    gPool3p70_pool70Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0467 : BasePool := (.leaf ⟨((5105, -50, 5350), (-4990,
    2623,
    4786), (-1930, -6914, 1777)), 4, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0468 : BasePool := (.leaf ⟨((-3939, 2448, -5760), (-2448,
    5661,
    4080), (5760, 4080, -2205)), 0, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0469 : BasePool := (.node gPool3p70_pool70Part0467
    gPool3p70_pool70Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0470 : BasePool := (.leaf ⟨((-6463, 2210, 2834), (-3250,
    -1105,
    -6550), (-1534, -6970, 1937)), 1, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0471 : BasePool := (.leaf ⟨((-3295, -5510, -3670),
    (-5878,
    4321,
    -1210), (3046, 2378, -6305)), 3, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0472 : BasePool := (.node gPool3p70_pool70Part0470
    gPool3p70_pool70Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0473 : BasePool := (.node gPool3p70_pool70Part0469
    gPool3p70_pool70Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0474 : BasePool := (.node gPool3p70_pool70Part0466
    gPool3p70_pool70Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0475 : BasePool := (.node gPool3p70_pool70Part0459
    gPool3p70_pool70Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0476 : BasePool := (.leaf ⟨((4769,
    -1258, 5510), (-5270, 1615, 4930), (-2042, -7106, 145)), 1, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0477 : BasePool := (.leaf ⟨((385, -470,
    -7370), (7238, -1441, 470), (-1466, -7238, 385)), 1, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0478 : BasePool := (.node gPool3p70_pool70Part0476
    gPool3p70_pool70Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0479 : BasePool := (.leaf ⟨((6385,
    -3730, 70), (2738, 4591, -5110), (2534, 4438, 5345)), 3, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0480 : BasePool := (.leaf ⟨((-6847, 754,
    -2690), (2546, -1247, -6830), (-1150, -7250, 895)), 4, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0481 : BasePool := (.node gPool3p70_pool70Part0479
    gPool3p70_pool70Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0482 : BasePool := (.node gPool3p70_pool70Part0478
    gPool3p70_pool70Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0483 : BasePool := (.leaf ⟨((7105, 290, 2030), (-1982,
    2849,
    6530), (-526, -6818, 2815)), 4, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0484 : BasePool := (.leaf ⟨((-6655,
    2890, -1430), (-442, 2431, 6970), (3194, 6358, -2015)), 4, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0485 : BasePool := (.node gPool3p70_pool70Part0483
    gPool3p70_pool70Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0486 : BasePool := (.leaf ⟨((-3617,
    -1594, -6250), (5606, 2767, -3950), (3190, -6670, -145)), 4, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0487 : BasePool := (.leaf ⟨((4417, -106,
    5930), (5306, -3233, -4010), (2650, 6650, -1855)), 4, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0488 : BasePool := (.node gPool3p70_pool70Part0486
    gPool3p70_pool70Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0489 : BasePool := (.node gPool3p70_pool70Part0485
    gPool3p70_pool70Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0490 : BasePool := (.node gPool3p70_pool70Part0482
    gPool3p70_pool70Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0491 : BasePool := (.leaf ⟨((3151, -518, 6670), (5110,
    4945,
    -2030), (-4318, 5474, 2465)), 1, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0492 : BasePool := (.leaf ⟨((5345, 4690, 2030), (3122,
    -671,
    -6670), (-4046, 5678, -2465)), 3, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0493 : BasePool := (.node gPool3p70_pool70Part0491
    gPool3p70_pool70Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0494 : BasePool := (.leaf ⟨((5397, 396, 5040), (1260,
    -7245,
    -780), (4896, 1428, -5355)), 0, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0495 : BasePool := (.leaf ⟨((3213,
    3060, 5916), (-2484, 6645, -2088), (-6180, -1080, 3915)), 0, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0496 : BasePool := (.node gPool3p70_pool70Part0494
    gPool3p70_pool70Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0497 : BasePool := (.node gPool3p70_pool70Part0493
    gPool3p70_pool70Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0498 : BasePool := (.leaf ⟨((2111, 3430, 6202), (-6902,
    2465, 986), (-1610, -6070, 3905)), 4, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0499 : BasePool := (.leaf ⟨((671,
    6278, -3850), (-790, 3905, 6230), (7322, -154, 1025)), 1, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0500 : BasePool := (.node gPool3p70_pool70Part0498
    gPool3p70_pool70Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0501 : BasePool := (.leaf ⟨((-4415,
    5630, 1870), (5930, 4255, 1190), (-170, 2210, -7055)), 3, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0502 : BasePool := (.leaf ⟨((-7201, 1490,
    782), (-418, 1745, -7174), (-1630, -7030, -1615)), 1, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0503 : BasePool := (.node gPool3p70_pool70Part0501
    gPool3p70_pool70Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0504 : BasePool := (.node gPool3p70_pool70Part0500
    gPool3p70_pool70Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0505 : BasePool := (.node gPool3p70_pool70Part0497
    gPool3p70_pool70Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0506 : BasePool := (.node gPool3p70_pool70Part0490
    gPool3p70_pool70Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0507 : BasePool := (.node gPool3p70_pool70Part0475
    gPool3p70_pool70Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0508 : BasePool := (.node gPool3p70_pool70Part0444
    gPool3p70_pool70Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0509 : BasePool := (.node gPool3p70_pool70Part0381
    gPool3p70_pool70Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p70_pool70Part0510 : BasePool := (.node gPool3p70_pool70Part0254
    gPool3p70_pool70Part0509)

/-- Generated certificate root. -/
noncomputable def pool70 : BasePool := gPool3p70_pool70Part0510

theorem pool70_ok : poolValid 17 29 dirs17 dirs29 pool70 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
