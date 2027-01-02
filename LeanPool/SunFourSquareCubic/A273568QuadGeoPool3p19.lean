/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p19 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool19` for the quad geo pool3p19 case. -/
noncomputable abbrev gPool3p19_pool19Part0000 : BasePool := (.leaf ⟨((2975, -6562, 1666), (-3230,
    -2975, -5950), (5950, 1666, -4063)), 2, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0001 : BasePool := (.leaf ⟨((4495, 4930, 3190), (5270,
    -1615,
    -4930), (-2590, 5270, -4495)), 1, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0002 : BasePool := (.node gPool3p19_pool19Part0000
    gPool3p19_pool19Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0003 : BasePool := (.leaf ⟨((6545, 3230, 1190), (-1670,
    5215,
    -4970), (-3010, 4130, 5345)), 1, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0004 : BasePool := (.leaf ⟨((6545, 3230, 1190), (3430,
    -6335,
    -1670), (290, 2030, -7105)), 1, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0005 : BasePool := (.node gPool3p19_pool19Part0003
    gPool3p19_pool19Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0006 : BasePool := (.node gPool3p19_pool19Part0002
    gPool3p19_pool19Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0007 : BasePool := (.leaf ⟨((7055, 1190, -1870),
    (-2210, 4255, -5630), (170, 5930, 4415)), 1, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0008 : BasePool := (.leaf ⟨((4625, -2350, -5270),
    (-5770, -1825, -4250), (50, 6770, -2975)), 2, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0009 : BasePool := (.node gPool3p19_pool19Part0007
    gPool3p19_pool19Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0010 : BasePool := (.leaf ⟨((145, 4930, 5510),
    (-2630, 5185, -4570), (-6910, -1870, 1855)), 2, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0011 : BasePool := (.leaf ⟨((-145, -6670, 3190), (230,
    3185, 6670), (-7390, 230, 145)), 2, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0012 : BasePool := (.node gPool3p19_pool19Part0010
    gPool3p19_pool19Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0013 : BasePool := (.node gPool3p19_pool19Part0009
    gPool3p19_pool19Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0014 : BasePool := (.node gPool3p19_pool19Part0006
    gPool3p19_pool19Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0015 : BasePool := (.leaf ⟨((895, -2690,
    6830), (6490, 3505, 530), (-3430, 5930, 2785)), 2, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0016 : BasePool := (.leaf ⟨((-2465, 6670, 2030),
    (-170, 2095, -7090), (-6970, -2410, -545)), 2, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0017 : BasePool := (.node gPool3p19_pool19Part0015
    gPool3p19_pool19Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0018 : BasePool := (.leaf ⟨((6655, 1430,
    2890), (2270, -6785, -1870), (2290, 2570, -6545)), 3, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0019 : BasePool := (.leaf ⟨((51, -6732, 3060),
    (-5868, -1899, -4080), (4500, -2400, -5355)), 0, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0020 : BasePool := (.node gPool3p19_pool19Part0018
    gPool3p19_pool19Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0021 : BasePool := (.node gPool3p19_pool19Part0017
    gPool3p19_pool19Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0022 : BasePool := (.leaf ⟨((-1293,
    -5724, -4500), (-5220, 3915, -3480), (5076, 2568, -4725)), 0, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0023 : BasePool := (.leaf ⟨((-867, 0,
    7344), (3456, -6525, 408), (6480, 3480, 765)), 0, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0024 : BasePool := (.node gPool3p19_pool19Part0022
    gPool3p19_pool19Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0025 : BasePool := (.leaf ⟨((7245, 780,
    1260), (-1428, 5355, 4896), (-396, -5040, 5397)), 0, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0026 : BasePool := (.leaf ⟨((-477, 7320, -936),
    (-6936, -765, -2448), (-2520, 720, 6915)), 0, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0027 : BasePool := (.node gPool3p19_pool19Part0025
    gPool3p19_pool19Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0028 : BasePool := (.node gPool3p19_pool19Part0024
    gPool3p19_pool19Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0029 : BasePool := (.node gPool3p19_pool19Part0021
    gPool3p19_pool19Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0030 : BasePool := (.node gPool3p19_pool19Part0014
    gPool3p19_pool19Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0031 : BasePool := (.leaf ⟨((2325, -7020, 0), (4212,
    1395,
    -5916), (5616, 1860, 4437)), 0, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0032 : BasePool := (.leaf ⟨((-1827, -3480, -6264),
    (-2136,
    6435, -2952), (6840, 1080, -2595)), 0, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0033 : BasePool := (.node gPool3p19_pool19Part0031
    gPool3p19_pool19Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0034 : BasePool := (.leaf ⟨((765, 6120, 4080), (7272,
    -1245,
    504), (1104, 3960, -6147)), 0, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0035 : BasePool := (.leaf ⟨((765, 6120, 4080), (-4968,
    -2595, 4824), (5424, -3240, 3843)), 0, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0036 : BasePool := (.node gPool3p19_pool19Part0034
    gPool3p19_pool19Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0037 : BasePool := (.node gPool3p19_pool19Part0033
    gPool3p19_pool19Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0038 : BasePool := (.leaf ⟨((-1827, 3480, -6264), (6936,
    -765, -2448), (-1800, -6480, -3075)), 0, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0039 : BasePool := (.leaf ⟨((3723, 1260, -6264), (1836,
    -7155, -348), (-6120, -1380, -3915)), 0, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0040 : BasePool := (.node gPool3p19_pool19Part0038
    gPool3p19_pool19Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0041 : BasePool := (.leaf ⟨((-765, -7320, 720), (408,
    -765,
    -7344), (7344, -720, 483)), 0, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0042 : BasePool := (.leaf ⟨((2205, 5760, -4080), (-2304,
    -3453, -6120), (-6672, 3096, 765)), 0, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0043 : BasePool := (.node gPool3p19_pool19Part0041
    gPool3p19_pool19Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0044 : BasePool := (.node gPool3p19_pool19Part0040
    gPool3p19_pool19Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0045 : BasePool := (.node gPool3p19_pool19Part0037
    gPool3p19_pool19Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0046 : BasePool := (.leaf ⟨((-405, 240, 7380), (-1056,
    -7317, 180), (7308, -1044, 435)), 0,
    4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0047 : BasePool := (.leaf ⟨((-867, 3456, -6480), (0,
    -6525,
    -3480), (-7344, -408, 765)), 0, 4, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0048 : BasePool := (.node gPool3p19_pool19Part0046
    gPool3p19_pool19Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0049 : BasePool := (.leaf ⟨((-3915, 6264, 348), (-1080,
    -1077, 7236), (6180, 3780, 1485)), 0, 6, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0050 : BasePool := (.leaf ⟨((-765, 6936, -2448), (-7320,
    -477, 936), (720, 2520, 6915)), 0, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0051 : BasePool := (.node gPool3p19_pool19Part0049
    gPool3p19_pool19Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0052 : BasePool := (.node gPool3p19_pool19Part0048
    gPool3p19_pool19Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0053 : BasePool := (.leaf ⟨((6645, 2700, 1800), (3060,
    -6579, -1428), (1080, 2028, -7029)), 0, 6,
    9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0054 : BasePool := (.leaf ⟨((-4369, 2210, -5542), (-5458,
    -4255, 2606), (-2410, 5630, 4145)), 1, 2, 7,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0055 : BasePool := (.node gPool3p19_pool19Part0053
    gPool3p19_pool19Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0056 : BasePool := (.leaf ⟨((-1679, 1330, 7078), (3122,
    -6415, 1946), (6490, 3430, 895)), 1, 2, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0057 : BasePool := (.leaf ⟨((-2431, -3670, 5942), (-5542,
    -2815, -4006), (4250, -5770, -1825)), 1, 2, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0058 : BasePool := (.node gPool3p19_pool19Part0056
    gPool3p19_pool19Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0059 : BasePool := (.node gPool3p19_pool19Part0055
    gPool3p19_pool19Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0060 : BasePool := (.node gPool3p19_pool19Part0052
    gPool3p19_pool19Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0061 : BasePool := (.node gPool3p19_pool19Part0045
    gPool3p19_pool19Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0062 : BasePool := (.node gPool3p19_pool19Part0030
    gPool3p19_pool19Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0063 : BasePool := (.leaf ⟨((2431, 2890, 6358), (442,
    6655,
    -3194),
    (-6970, 1430, 2015)), 1, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0064 : BasePool := (.leaf ⟨((335, -7030, 2270), (7366,
    145,
    -638), (562,
    2290, 7009)), 1, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0065 : BasePool := (.node gPool3p19_pool19Part0063
    gPool3p19_pool19Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0066 : BasePool := (.leaf ⟨((7057, -2030, 874), (2050,
    7105,
    -50), (-826,
    290, 7343)), 1, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0067 : BasePool := (.leaf ⟨((-6415, -3430, -1330), (1946,
    -895, -7078), (3122, -6490,
    1679)), 1, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0068 : BasePool := (.node gPool3p19_pool19Part0066
    gPool3p19_pool19Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0069 : BasePool := (.node gPool3p19_pool19Part0065
    gPool3p19_pool19Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0070 : BasePool := (.leaf ⟨((-4415, -5930, -170), (-1882,
    1601, -6970),
    (5626, -4118, -2465)), 1, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0071 : BasePool := (.leaf ⟨((-6415, -1330, -3430), (3122,
    1679, -6490),
    (1946, -7078, -895)), 1, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0072 : BasePool := (.node gPool3p19_pool19Part0070
    gPool3p19_pool19Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0073 : BasePool := (.leaf ⟨((-2975, -50, -6770), (-6562,
    1841, 2870),
    (1666, 7162, -785)), 1, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0074 : BasePool := (.leaf ⟨((-2975, -6698, -986), (-2650,
    161, 6902), (-6230,
    3130, -2465)), 1, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0075 : BasePool := (.node gPool3p19_pool19Part0073
    gPool3p19_pool19Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0076 : BasePool := (.node gPool3p19_pool19Part0072
    gPool3p19_pool19Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0077 : BasePool := (.node gPool3p19_pool19Part0069
    gPool3p19_pool19Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0078 : BasePool := (.leaf ⟨((-1105, 4250, -5950), (-7190,
    463, 1666), (1330, 6034, 4063)), 1, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0079 : BasePool := (.leaf ⟨((-545, 2254, -7022), (2030,
    6815,
    2030), (7090, -1778, -1121)), 1, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0080 : BasePool := (.node gPool3p19_pool19Part0078
    gPool3p19_pool19Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0081 : BasePool := (.leaf ⟨((-1919, -6242, 3470), (-1090,
    -3295, -6530), (7058, -2206, -65)), 2, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0082 : BasePool := (.leaf ⟨((881, 6770, 2842), (-7342,
    785,
    406), (70, -2870, 6815)), 2, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0083 : BasePool := (.node gPool3p19_pool19Part0081
    gPool3p19_pool19Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0084 : BasePool := (.node gPool3p19_pool19Part0080
    gPool3p19_pool19Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0085 : BasePool := (.leaf ⟨((-2095, -7090, -170), (6782,
    -1951, -2210), (2074, -782, 7055)), 2, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0086 : BasePool := (.leaf ⟨((4415, 5630, 1870), (3422,
    -4321,
    4930), (4846, -2078, -5185)), 2, 4, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0087 : BasePool := (.node gPool3p19_pool19Part0085
    gPool3p19_pool19Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0088 : BasePool := (.leaf ⟨((4433, -5794, 1210), (-4706,
    -4367, -3670), (3590, 1430, -6305)), 2, 4, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0089 : BasePool := (.leaf ⟨((3295, -4790, -4570), (-3670,
    2927, -5714), (5510, 4814, -1073)), 2, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0090 : BasePool := (.node gPool3p19_pool19Part0088
    gPool3p19_pool19Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0091 : BasePool := (.node gPool3p19_pool19Part0087
    gPool3p19_pool19Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0092 : BasePool := (.node gPool3p19_pool19Part0084
    gPool3p19_pool19Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0093 : BasePool := (.node gPool3p19_pool19Part0077
    gPool3p19_pool19Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0094 : BasePool := (.leaf ⟨((6655, 2290, 2270), (-590,
    5983,
    -4306), (-3170, 3694, 5567)), 2, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0095 : BasePool := (.leaf ⟨((7105, 2050, 50), (-2030,
    7057,
    -874), (-290, 826, 7343)), 2, 5, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0096 : BasePool := (.node gPool3p19_pool19Part0094
    gPool3p19_pool19Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0097 : BasePool := (.leaf ⟨((1615, 7174, 782), (-5270,
    625,
    5150), (4930, -1682, 5249)), 2, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0098 : BasePool := (.leaf ⟨((1745,
    -3970, -5990), (-5410, -4783, 1594), (-4730, 4006, -4033)), 2, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0099 : BasePool := (.node gPool3p19_pool19Part0097
    gPool3p19_pool19Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0100 : BasePool := (.node gPool3p19_pool19Part0096
    gPool3p19_pool19Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0101 : BasePool := (.leaf ⟨((-895, -1150, -7250), (7310,
    527, -986), (670, -7286, 1073)), 2, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0102 : BasePool := (.leaf ⟨((-5665, -1126, 4618), (4730,
    -625, 5650), (-470, 7282, 1199)), 2, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0103 : BasePool := (.node gPool3p19_pool19Part0101
    gPool3p19_pool19Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0104 : BasePool := (.leaf ⟨((4705, 5390, 1870), (5698,
    -4561, -1190), (286, 2198, -7055)), 3, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0105 : BasePool := (.leaf ⟨((3425,
    5230, 3950), (-3746, -2095, 6022), (5378, -4790, 1679)), 3, 2, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0106 : BasePool := (.node gPool3p19_pool19Part0104
    gPool3p19_pool19Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0107 : BasePool := (.node gPool3p19_pool19Part0103
    gPool3p19_pool19Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0108 : BasePool := (.node gPool3p19_pool19Part0100
    gPool3p19_pool19Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0109 : BasePool := (.leaf ⟨((-335, 6230, 3970), (6986,
    -1025, 2198), (2402, 3850, -5839)), 3, 2, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0110 : BasePool := (.leaf ⟨((-2975, 4250, -5270), (-2282,
    -6049, -3590), (-6374, 182, 3745)), 3, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0111 : BasePool := (.node gPool3p19_pool19Part0109
    gPool3p19_pool19Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0112 : BasePool := (.leaf ⟨((-5759, -2938, -3590), (2570,
    -6785, 1430), (-3862, -134, 6305)), 3, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0113 : BasePool := (.leaf ⟨((-2975, 6650, 1270), (2822,
    2479, -6370), (-6154, -2078, -3535)), 3, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0114 : BasePool := (.node gPool3p19_pool19Part0112
    gPool3p19_pool19Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0115 : BasePool := (.node gPool3p19_pool19Part0111
    gPool3p19_pool19Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0116 : BasePool := (.leaf ⟨((5375, -362, 5066), (1850,
    7009,
    -1462), (-4730, 2330, 5185)), 3, 6, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0117 : BasePool := (.leaf ⟨((1855, -7150, -350), (6110,
    1393, 3926), (-3730, -1274, 6257)), 3, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0118 : BasePool := (.node gPool3p19_pool19Part0116
    gPool3p19_pool19Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0119 : BasePool := (.leaf ⟨((-4625, -2806, -5042),
    (-5770,
    2305, 4010), (50, 6442, -3631)), 3, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0120 : BasePool := (.leaf ⟨((-145, -638, -7366), (2290,
    -7009, 562), (-7030, -2270, 335)), 3, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0121 : BasePool := (.node gPool3p19_pool19Part0119
    gPool3p19_pool19Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0122 : BasePool := (.node gPool3p19_pool19Part0118
    gPool3p19_pool19Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0123 : BasePool := (.node gPool3p19_pool19Part0115
    gPool3p19_pool19Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0124 : BasePool := (.node gPool3p19_pool19Part0108
    gPool3p19_pool19Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0125 : BasePool := (.node gPool3p19_pool19Part0093
    gPool3p19_pool19Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0126 : BasePool := (.node gPool3p19_pool19Part0062
    gPool3p19_pool19Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0127 : BasePool := (.leaf ⟨((3535, 2030, 6170), (5858,
    -4031, -2030),
    (2806, 5858, -3535)), 4, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0128 : BasePool := (.leaf ⟨((65, -6530, -3470), (2206,
    -3295, 6242), (-7058,
    -1090, 1919)), 4, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0129 : BasePool := (.node gPool3p19_pool19Part0127
    gPool3p19_pool19Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0130 : BasePool := (.leaf ⟨((7295, 670, -1010), (-926,
    -895,
    -7282), (-782,
    7310, -799)), 4, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0131 : BasePool := (.leaf ⟨((929, 4390, 5878), (-7078,
    2095,
    -446), (-1930, -5570,
    4465)), 4, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0132 : BasePool := (.node gPool3p19_pool19Part0130
    gPool3p19_pool19Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0133 : BasePool := (.node gPool3p19_pool19Part0129
    gPool3p19_pool19Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0134 : BasePool := (.leaf ⟨((1393, 6110, 3926), (-7150,
    1855, -350),
    (-1274, -3730, 6257)), 4, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0135 : BasePool := (.leaf ⟨((1105, 170, 7310), (-4954,
    5455,
    622), (-5378,
    -4990, 929)), 4, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0136 : BasePool := (.node gPool3p19_pool19Part0134
    gPool3p19_pool19Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0137 : BasePool := (.leaf ⟨((2095, -5230, 4790), (-3746,
    3425, 5378), (-6022,
    -3950, -1679)), 4, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0138 : BasePool := (.leaf ⟨((1727, 4090, 5914), (-7190,
    1055, 1370), (-86, -6070,
    4223)), 4, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0139 : BasePool := (.node gPool3p19_pool19Part0137
    gPool3p19_pool19Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0140 : BasePool := (.node gPool3p19_pool19Part0136
    gPool3p19_pool19Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0141 : BasePool := (.node gPool3p19_pool19Part0133
    gPool3p19_pool19Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0142 : BasePool := (.leaf ⟨((545, -4130, -6110), (3934,
    5345,
    -3262), (6238, -3010, 2591)), 4, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0143 : BasePool := (.leaf ⟨((-7183, 1294, -1190), (1694,
    6433,
    -3230), (470, -3410, -6545)), 4, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0144 : BasePool := (.node gPool3p19_pool19Part0142
    gPool3p19_pool19Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0145 : BasePool := (.leaf ⟨((-1601, -1882, -6970),
    (-5930,
    4415, 170), (4118, 5626, -2465)), 4, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0146 : BasePool := (.leaf ⟨((-175, -6650, -3230), (-7258,
    769,
    -1190), (1406, 3142, -6545)), 4, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0147 : BasePool := (.node gPool3p19_pool19Part0145
    gPool3p19_pool19Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0148 : BasePool := (.node gPool3p19_pool19Part0144
    gPool3p19_pool19Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0149 : BasePool := (.leaf ⟨((-4607, 3026, -4930),
    (-926, -6607, -3190), (-5710, -1370, 4495)), 4, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0150 : BasePool := (.leaf ⟨((-1217, -7294, 50), (7006,
    -1183, -2050), (2030, -290, 7105)), 4, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0151 : BasePool := (.node gPool3p19_pool19Part0149
    gPool3p19_pool19Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0152 : BasePool := (.leaf ⟨((1265, 5830, -4370),
    (-2438, -3841, -5830), (-6866, 2438, 1265)), 4, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0153 : BasePool := (.leaf ⟨((-6895, -2330, -1310),
    (2650, -6433, -2506), (-350, -2806, 6833)), 4, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0154 : BasePool := (.node gPool3p19_pool19Part0152
    gPool3p19_pool19Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0155 : BasePool := (.node gPool3p19_pool19Part0151
    gPool3p19_pool19Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0156 : BasePool := (.node gPool3p19_pool19Part0148
    gPool3p19_pool19Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0157 : BasePool := (.node gPool3p19_pool19Part0141
    gPool3p19_pool19Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0158 : BasePool := (.leaf ⟨((145, -6670, -3190), (3950,
    2767, -5606), (6250, -1594, 3617)), 4, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0159 : BasePool := (.leaf ⟨((-6895, 2650, -350), (-2330,
    -6433, -2806), (-1310, -2506, 6833)), 4, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0160 : BasePool := (.node gPool3p19_pool19Part0158
    gPool3p19_pool19Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0161 : BasePool := (.leaf ⟨((1055, -1370, -7190), (6070,
    4223, 86), (4090, -5914, 1727)), 4, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0162 : BasePool := (.leaf ⟨((435, -5220, 5220), (-5220,
    -3915, -3480), (5220, -3480, -3915)), 0, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0163 : BasePool := (.node gPool3p19_pool19Part0161
    gPool3p19_pool19Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0164 : BasePool := (.node gPool3p19_pool19Part0160
    gPool3p19_pool19Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0165 : BasePool := (.leaf ⟨((-4437, 0, 5916), (2784,
    -6525,
    2088), (5220, 3480, 3915)), 0, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0166 : BasePool := (.leaf ⟨((-1615, -5270, -4930), (1870,
    -5185, 4930), (-6970, -170, 2465)), 3, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0167 : BasePool := (.node gPool3p19_pool19Part0165
    gPool3p19_pool19Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0168 : BasePool := (.leaf ⟨((-1395, 5700, -4500), (-4500,
    -4275, -4020), (-5700, 1980, 4275)), 0, 0, 5,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0169 : BasePool := (.leaf ⟨((1105, -4250, -5950), (-5950,
    2975, -3230), (4250, 5270, -2975)), 2, 0, 0,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0170 : BasePool := (.node gPool3p19_pool19Part0168
    gPool3p19_pool19Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0171 : BasePool := (.node gPool3p19_pool19Part0167
    gPool3p19_pool19Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0172 : BasePool := (.node gPool3p19_pool19Part0164
    gPool3p19_pool19Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0173 : BasePool := (.leaf ⟨((-867, -7344, 0), (7344,
    -867,
    0), (0, 0, 7395)), 0, 4,
    0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0174 : BasePool := (.leaf ⟨((-5713, 1450, -4466), (2030,
    7105, -290), (4234, -1450, -5887)), 4, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0175 : BasePool := (.node gPool3p19_pool19Part0173
    gPool3p19_pool19Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0176 : BasePool := (.leaf ⟨((2975, -4250, 5270), (-6154,
    -4097, 170), (2822, -4454, -5185)), 3, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0177 : BasePool := (.leaf ⟨((6315, -720, 3780), (3456,
    -2133, -6180), (1692, 7044, -1485)), 0, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0178 : BasePool := (.node gPool3p19_pool19Part0176
    gPool3p19_pool19Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0179 : BasePool := (.node gPool3p19_pool19Part0175
    gPool3p19_pool19Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0180 : BasePool := (.leaf ⟨((3213, -3060, -5916), (5100,
    5355, 0), (4284, -4080, 4437)), 0, 2, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0181 : BasePool := (.leaf ⟨((765, -6120, 4080), (6936,
    -765,
    -2448), (2448, 4080, 5661)), 0, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0182 : BasePool := (.node gPool3p19_pool19Part0180
    gPool3p19_pool19Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0183 : BasePool := (.leaf ⟨((-7155, -180, 1860), (-1860,
    1395, -7020), (-180, -7260, -1395)), 0, 0, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0184 : BasePool := (.leaf ⟨((1105, 2210, 6970), (-5746,
    -4097, 2210), (4522, -5746, 1105)), 3, 4, 0,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0185 : BasePool := (.node gPool3p19_pool19Part0183
    gPool3p19_pool19Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0186 : BasePool := (.node gPool3p19_pool19Part0182
    gPool3p19_pool19Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0187 : BasePool := (.node gPool3p19_pool19Part0179
    gPool3p19_pool19Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0188 : BasePool := (.node gPool3p19_pool19Part0172
    gPool3p19_pool19Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0189 : BasePool := (.node gPool3p19_pool19Part0157
    gPool3p19_pool19Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0190 : BasePool := (.leaf ⟨((2737, 1190, -6766), (3434,
    -6545, 238),
    (-5950, -3230, -2975)), 4, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0191 : BasePool := (.leaf ⟨((6305, -2210, -3170), (-3590,
    -1105, -6370),
    (1430, 6970, -2015)), 4, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0192 : BasePool := (.node gPool3p19_pool19Part0190
    gPool3p19_pool19Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0193 : BasePool := (.leaf ⟨((-5455, 3130, -3890), (-4930,
    -2465,
    4930), (790, 6230, 3905)), 4, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0194 : BasePool := (.leaf ⟨((-1539, -1080, 7152), (-6840,
    2595, -1080),
    (-2352, -6840, -1539)), 0, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0195 : BasePool := (.node gPool3p19_pool19Part0193
    gPool3p19_pool19Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0196 : BasePool := (.node gPool3p19_pool19Part0192
    gPool3p19_pool19Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0197 : BasePool := (.leaf ⟨((-6477, 3060, 1836), (-1836,
    405, -7152), (-3060, -6720, 405)), 0, 3, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0198 : BasePool := (.leaf ⟨((-5427, 4236, 2700), (-3540,
    -405,
    -6480), (-3564, -6048, 2325)), 0, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0199 : BasePool := (.node gPool3p19_pool19Part0197
    gPool3p19_pool19Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0200 : BasePool := (.leaf ⟨((-4131, 408, -6120), (-5592,
    2781, 3960), (2520, 6840, -1245)), 0, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0201 : BasePool := (.leaf ⟨((405, -7380, 240), (-3060,
    51,
    6732), (-6720, -468, -3051)), 0, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0202 : BasePool := (.node gPool3p19_pool19Part0200
    gPool3p19_pool19Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0203 : BasePool := (.node gPool3p19_pool19Part0199
    gPool3p19_pool19Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0204 : BasePool := (.node gPool3p19_pool19Part0196
    gPool3p19_pool19Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0205 : BasePool := (.leaf ⟨((2735, 6854,
    -478), (-5930, 2095, -3890), (-3470, 1822, 6271)), 1, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0206 : BasePool := (.leaf ⟨((2209, -3038,
    -6370), (-6370, 2015, -3170), (3038, 6434, -2015)), 2, 1, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0207 : BasePool := (.node gPool3p19_pool19Part0205
    gPool3p19_pool19Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0208 : BasePool := (.leaf ⟨((1777,
    -5350, 4786), (1930, 5105, 4990), (-6914, 50, 2623)), 3, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0209 : BasePool := (.leaf ⟨((1055, -6110,
    4030), (2158, -3631, -6070), (6994, 2042, 1265)), 4, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0210 : BasePool := (.node gPool3p19_pool19Part0208
    gPool3p19_pool19Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0211 : BasePool := (.node gPool3p19_pool19Part0207
    gPool3p19_pool19Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0212 : BasePool := (.leaf ⟨((5441, 1462, -4790), (-2630,
    -5185, -4570), (-4262, 5066, -3295)), 4, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0213 : BasePool := (.leaf ⟨((5599, -982, 4730), (4310,
    -2255, -5570), (2182, 6974, -1135)), 4, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0214 : BasePool := (.node gPool3p19_pool19Part0212
    gPool3p19_pool19Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0215 : BasePool := (.leaf ⟨((2639, -6902, -290), (6670,
    2465, 2030), (-1798, -986, 7105)), 4, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0216 : BasePool := (.leaf ⟨((-4131,
    -6120, 408), (408, -765, -7344), (6120, -4080, 765)), 0, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0217 : BasePool := (.node gPool3p19_pool19Part0215
    gPool3p19_pool19Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0218 : BasePool := (.node gPool3p19_pool19Part0214
    gPool3p19_pool19Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0219 : BasePool := (.node gPool3p19_pool19Part0211
    gPool3p19_pool19Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0220 : BasePool := (.node gPool3p19_pool19Part0204
    gPool3p19_pool19Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0221 : BasePool := (.leaf ⟨((-145, -5510, 4930), (-7250,
    1073, 986), (-1450, -4814, -5423)), 4, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0222 : BasePool := (.leaf ⟨((1247, 7250, 754), (-3190,
    -145,
    6670), (6554, -1450, 3103)), 2, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0223 : BasePool := (.node gPool3p19_pool19Part0221
    gPool3p19_pool19Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0224 : BasePool := (.leaf ⟨((-5185, -5270, 170), (-5066,
    4913, -2210), (1462, -1666, -7055)), 3, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0225 : BasePool := (.leaf ⟨((-5661, -4080, -2448),
    (-2448,
    -765, 6936), (-4080, 6120, -765)), 0, 2, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0226 : BasePool := (.node gPool3p19_pool19Part0224
    gPool3p19_pool19Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0227 : BasePool := (.node gPool3p19_pool19Part0223
    gPool3p19_pool19Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0228 : BasePool := (.leaf ⟨((-4369, -5542, -2210), (-442,
    -2431, 6970), (-5950, 4250, 1105)), 2, 1,
    0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0229 : BasePool := (.leaf ⟨((-1105, -6970, -2210), (6370,
    -2015, 3170), (-3590, -1430, 6305)), 2, 0, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0230 : BasePool := (.node gPool3p19_pool19Part0228
    gPool3p19_pool19Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0231 : BasePool := (.leaf ⟨((-1395, 6732, -2724), (-180,
    -2805, -6840), (-7260, -1224, 693)), 0, 5,
    3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0232 : BasePool := (.leaf ⟨((-405, 4620, -5760), (-3540,
    4941, 4212), (6480, 2988, 1941)), 0, 6, 9,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0233 : BasePool := (.node gPool3p19_pool19Part0231
    gPool3p19_pool19Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0234 : BasePool := (.node gPool3p19_pool19Part0230
    gPool3p19_pool19Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0235 : BasePool := (.node gPool3p19_pool19Part0227
    gPool3p19_pool19Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0236 : BasePool := (.leaf ⟨((-4725, -5076, 2568), (-4500,
    1293, -5724), (3480,
    -5220, -3915)), 0, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0237 : BasePool := (.leaf ⟨((65, -6530, 3470), (2206,
    -3295,
    -6242), (7058, 1090,
    1919)), 3, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0238 : BasePool := (.node gPool3p19_pool19Part0236
    gPool3p19_pool19Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0239 : BasePool := (.leaf ⟨((-2255, 1010, 6970), (-5570,
    4223, -2414), (-4310,
    -5986, -527)), 3, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0240 : BasePool := (.leaf ⟨((-6655, -590, -3170), (1538,
    5809, -4310), (2834, -4538,
    -5105)), 4, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0241 : BasePool := (.node gPool3p19_pool19Part0239
    gPool3p19_pool19Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0242 : BasePool := (.node gPool3p19_pool19Part0238
    gPool3p19_pool19Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0243 : BasePool := (.leaf ⟨((-1055, 6890, -2470), (442,
    -2431, -6970),
    (-7306, -1142, -65)), 4, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0244 : BasePool := (.leaf ⟨((5355, 1428, 4896), (3060,
    -6579, -1428), (4080,
    3060, -5355)), 0, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0245 : BasePool := (.node gPool3p19_pool19Part0243
    gPool3p19_pool19Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0246 : BasePool := (.leaf ⟨((2805, -3060, -6120), (-3060,
    -6477, 1836),
    (-6120, 1836, -3723)), 0, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0247 : BasePool := (.leaf ⟨((4369, -442, -5950), (-5542,
    2431, -4250),
    (2210, 6970, 1105)), 4, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0248 : BasePool := (.node gPool3p19_pool19Part0246
    gPool3p19_pool19Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0249 : BasePool := (.node gPool3p19_pool19Part0245
    gPool3p19_pool19Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0250 : BasePool := (.node gPool3p19_pool19Part0242
    gPool3p19_pool19Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0251 : BasePool := (.node gPool3p19_pool19Part0235
    gPool3p19_pool19Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0252 : BasePool := (.node gPool3p19_pool19Part0220
    gPool3p19_pool19Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0253 : BasePool := (.node gPool3p19_pool19Part0189
    gPool3p19_pool19Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0254 : BasePool := (.node gPool3p19_pool19Part0126
    gPool3p19_pool19Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0255 : BasePool := (.leaf ⟨((-5185, -4930, 1870), (-2330,
    4495, 5390), (-4730, 3190, -4705)), 2, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0256 : BasePool := (.leaf ⟨((-2095, -1910, 6830), (-1310,
    -6895, -2330), (6970, -1870, 1615)), 3, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0257 : BasePool := (.node gPool3p19_pool19Part0255
    gPool3p19_pool19Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0258 : BasePool := (.leaf ⟨((-1293, 5724, -4500), (5220,
    3915, 3480), (5076, -2568, -4725)), 0, 4, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0259 : BasePool := (.leaf ⟨((1343, -7174, 1190), (6970,
    1615, 1870), (-2074, 782, 7055)), 1, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0260 : BasePool := (.node gPool3p19_pool19Part0258
    gPool3p19_pool19Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0261 : BasePool := (.node gPool3p19_pool19Part0257
    gPool3p19_pool19Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0262 : BasePool := (.leaf ⟨((5423, 2686, 4250), (-4930,
    1615, 5270), (986, -6698, 2975)), 3, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0263 : BasePool := (.leaf ⟨((1105, 2210, -6970), (-5746,
    -4097, -2210), (-4522, 5746, 1105)), 4, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0264 : BasePool := (.node gPool3p19_pool19Part0262
    gPool3p19_pool19Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0265 : BasePool := (.leaf ⟨((4941, -3540, -4212), (4620,
    -405, 5760), (-2988, -6480, 1941)), 0, 2, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0266 : BasePool := (.leaf ⟨((1035, -180, 7320), (-7308,
    435,
    1044), (-456, -7380, -117)), 0, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0267 : BasePool := (.node gPool3p19_pool19Part0265
    gPool3p19_pool19Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0268 : BasePool := (.node gPool3p19_pool19Part0264
    gPool3p19_pool19Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0269 : BasePool := (.node gPool3p19_pool19Part0261
    gPool3p19_pool19Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0270 : BasePool := (.leaf ⟨((-1995, -4284, 5688), (-6660,
    3213, 84), (-2520, -5100, -4725)), 0, 5,
    3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0271 : BasePool := (.leaf ⟨((-2205, -2304, -6672), (5760,
    3453, -3096), (4080, -6120, 765)), 0, 5, 7,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0272 : BasePool := (.node gPool3p19_pool19Part0270
    gPool3p19_pool19Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0273 : BasePool := (.leaf ⟨((5355, -4896, -1428), (-2160,
    -4053, 5796), (-4620, -3780, -4365)), 0,
    5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0274 : BasePool := (.leaf ⟨((4705, -5390, 1870), (1870,
    -833, -7106), (5390, 4994, 833)), 1, 6, 1,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0275 : BasePool := (.node gPool3p19_pool19Part0273
    gPool3p19_pool19Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0276 : BasePool := (.node gPool3p19_pool19Part0272
    gPool3p19_pool19Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0277 : BasePool := (.leaf ⟨((-1615, -4066, -5962),
    (-1870,
    -5665, 4370), (-6970, 2462,
    209)), 1, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0278 : BasePool := (.leaf ⟨((1247, 4454, 5770), (6554,
    -3247, 1090), (3190, 4930, -4495)),
    2, 4, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0279 : BasePool := (.node gPool3p19_pool19Part0277
    gPool3p19_pool19Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0280 : BasePool := (.leaf ⟨((4417, -5306, -2650), (-106,
    3233, -6650), (5930, 4010, 1855)),
    2, 4, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0281 : BasePool := (.leaf ⟨((2975, -4102, 5386), (-4250,
    -5711, -2002), (5270, -2290, -4655)), 2,
    6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0282 : BasePool := (.node gPool3p19_pool19Part0280
    gPool3p19_pool19Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0283 : BasePool := (.node gPool3p19_pool19Part0279
    gPool3p19_pool19Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0284 : BasePool := (.node gPool3p19_pool19Part0276
    gPool3p19_pool19Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0285 : BasePool := (.node gPool3p19_pool19Part0269
    gPool3p19_pool19Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0286 : BasePool := (.leaf ⟨((-4303, -3410, -4954), (2050,
    4895,
    -5150), (5654, -4370, -1903)), 3, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0287 : BasePool := (.leaf ⟨((2239, -502, 7030), (6550,
    -2575,
    -2270), (2602, 6914, -335)), 3, 4, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0288 : BasePool := (.node gPool3p19_pool19Part0286
    gPool3p19_pool19Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0289 : BasePool := (.leaf ⟨((145, 5510, -4930), (-2042,
    4769,
    5270), (7106, 1258, 1615)), 4, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0290 : BasePool := (.leaf ⟨((-3295, 370, 6610), (-6574,
    -1055, -3218),
    (782, -7310, 799)), 4, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0291 : BasePool := (.node gPool3p19_pool19Part0289
    gPool3p19_pool19Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0292 : BasePool := (.node gPool3p19_pool19Part0288
    gPool3p19_pool19Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0293 : BasePool := (.leaf ⟨((5825, 1798, 4186), (-4550,
    2639,
    5198), (-230, -6670, 3185)), 4, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0294 : BasePool := (.leaf ⟨((-2975, 5270, 4250), (6698,
    1615, 2686),
    (986, 4930, -5423)), 4, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0295 : BasePool := (.node gPool3p19_pool19Part0293
    gPool3p19_pool19Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0296 : BasePool := (.leaf ⟨((-1035, -7320, -180), (-6120,
    765, 4080),
    (-4020, 720, -6165)), 0, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0297 : BasePool := (.leaf ⟨((2975, 6766, -238), (5950,
    -2737, -3434), (-3230,
    1190, -6545)), 3, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0298 : BasePool := (.node gPool3p19_pool19Part0296
    gPool3p19_pool19Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0299 : BasePool := (.node gPool3p19_pool19Part0295
    gPool3p19_pool19Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0300 : BasePool := (.node gPool3p19_pool19Part0292
    gPool3p19_pool19Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0301 : BasePool := (.leaf ⟨((-6645, 3060, -1080), (180,
    2805, 6840), (3240, 6120, -2595)), 0, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0302 : BasePool := (.leaf ⟨((-7055, 2074, 782), (-1190,
    -1343,
    -7174), (-1870, -6970, 1615)), 2, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0303 : BasePool := (.node gPool3p19_pool19Part0301
    gPool3p19_pool19Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0304 : BasePool := (.leaf ⟨((-6545, -3230, 1190), (-3230,
    4879, -4522), (1190, -4522, -5729)), 2, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0305 : BasePool := (.leaf ⟨((-1105, -6530, 3290), (-6970,
    -65,
    -2470), (2210, -3470, -6145)), 3, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0306 : BasePool := (.node gPool3p19_pool19Part0304
    gPool3p19_pool19Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0307 : BasePool := (.node gPool3p19_pool19Part0303
    gPool3p19_pool19Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0308 : BasePool := (.leaf ⟨((-143, 4970, -5474),
    (-6790, -2255, -1870), (-2926, 4990, 4607)), 3, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0309 : BasePool := (.leaf ⟨((-625, -5150, 5270),
    (7358, -719, 170), (394, 5258, 5185)), 3, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0310 : BasePool := (.node gPool3p19_pool19Part0308
    gPool3p19_pool19Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0311 : BasePool := (.leaf ⟨((145, 3190, -6670),
    (-5510, 4495, 2030), (4930, 4930, 2465)), 2, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0312 : BasePool := (.leaf ⟨((-2465, 2030, -6670), (-6902,
    -1711, 2030), (-986, 6902, 2465)), 4, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0313 : BasePool := (.node gPool3p19_pool19Part0311
    gPool3p19_pool19Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0314 : BasePool := (.node gPool3p19_pool19Part0310
    gPool3p19_pool19Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0315 : BasePool := (.node gPool3p19_pool19Part0307
    gPool3p19_pool19Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0316 : BasePool := (.node gPool3p19_pool19Part0300
    gPool3p19_pool19Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0317 : BasePool := (.node gPool3p19_pool19Part0285
    gPool3p19_pool19Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0318 : BasePool := (.leaf ⟨((6815, -2030, 2030), (-2842,
    -4031, 5510), (-406, -5858, -4495)), 3, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0319 : BasePool := (.leaf ⟨((-6477, -1836, -3060),
    (-1836,
    -3723, 6120), (-3060, 6120, 2805)), 0, 1, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0320 : BasePool := (.node gPool3p19_pool19Part0318
    gPool3p19_pool19Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0321 : BasePool := (.leaf ⟨((-5665, 4730, 470), (4370,
    4895,
    3410), (1870, 2890, -6545)), 1, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0322 : BasePool := (.leaf ⟨((2975, 3230, 5950), (-238,
    6545,
    -3434), (-6766, 1190, 2737)), 2, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0323 : BasePool := (.node gPool3p19_pool19Part0321
    gPool3p19_pool19Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0324 : BasePool := (.node gPool3p19_pool19Part0320
    gPool3p19_pool19Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0325 : BasePool := (.leaf ⟨((527, -986, 7310), (-6970,
    -2465, 170), (2414, -6902, -1105)), 3, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0326 : BasePool := (.leaf ⟨((6545, 1190, 3230), (3434,
    -2737, -5950), (238, 6766, -2975)), 1, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0327 : BasePool := (.node gPool3p19_pool19Part0325
    gPool3p19_pool19Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0328 : BasePool := (.leaf ⟨((-2465, -6970, 170), (-986,
    527,
    7310), (-6902, 2414, -1105)), 4, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0329 : BasePool := (.leaf ⟨((-4705, -4730, -3190), (1870,
    -5185, 4930), (-5390, 2330, 4495)), 3, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0330 : BasePool := (.node gPool3p19_pool19Part0328
    gPool3p19_pool19Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0331 : BasePool := (.node gPool3p19_pool19Part0327
    gPool3p19_pool19Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0332 : BasePool := (.node gPool3p19_pool19Part0324
    gPool3p19_pool19Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0333 : BasePool := (.leaf ⟨((6545, 3230, 1190), (238,
    -2975,
    6766), (3434, -5950, -2737)), 1, 3, 0,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0334 : BasePool := (.leaf ⟨((5729, -4522, 1190), (4522,
    4879, -3230), (1190, 3230, 6545)), 1, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0335 : BasePool := (.node gPool3p19_pool19Part0333
    gPool3p19_pool19Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0336 : BasePool := (.leaf ⟨((-6545, -3298, 986), (-1870,
    5185, 4930), (-2890, 4114, -5423)), 4, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0337 : BasePool := (.leaf ⟨((-1055, 5410, 4930), (4090,
    -3695, 4930), (6070, 3430, -2465)), 1, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0338 : BasePool := (.node gPool3p19_pool19Part0336
    gPool3p19_pool19Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0339 : BasePool := (.node gPool3p19_pool19Part0335
    gPool3p19_pool19Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0340 : BasePool := (.leaf ⟨((-2465, 4930, 4930), (6070,
    -1055, 4090), (3430, 5410, -3695)), 1, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0341 : BasePool := (.leaf ⟨((-4145, 2870, 5410), (5630,
    -785, 4730), (2410, 6770, -1745)), 3, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0342 : BasePool := (.node gPool3p19_pool19Part0340
    gPool3p19_pool19Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0343 : BasePool := (.leaf ⟨((-4255, 4510, -4030), (1610,
    -3905, -6070), (-5830, -4370, 1265)), 3, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0344 : BasePool := (.leaf ⟨((-1825, 5770, -4250), (2350,
    4625, 5270), (6770, -50, -2975)), 4, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0345 : BasePool := (.node gPool3p19_pool19Part0343
    gPool3p19_pool19Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0346 : BasePool := (.node gPool3p19_pool19Part0342
    gPool3p19_pool19Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0347 : BasePool := (.node gPool3p19_pool19Part0339
    gPool3p19_pool19Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0348 : BasePool := (.node gPool3p19_pool19Part0332
    gPool3p19_pool19Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0349 : BasePool := (.leaf ⟨((-6545, 1670, -3010), (3230,
    5215, -4130), (1190, -4970,
    -5345)), 4, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0350 : BasePool := (.leaf ⟨((6525, -2400, 2520), (2784,
    387,
    -6840), (2088, 6984, 1245)),
    0, 1, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0351 : BasePool := (.node gPool3p19_pool19Part0349
    gPool3p19_pool19Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0352 : BasePool := (.leaf ⟨((-387, 2784, 6840), (-2400,
    -6525, 2520), (6984, -2088,
    1245)), 0, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0353 : BasePool := (.leaf ⟨((-435, 180, -7380), (7308,
    -1035, -456), (-1044, -7320, -117)),
    0, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0354 : BasePool := (.node gPool3p19_pool19Part0352
    gPool3p19_pool19Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0355 : BasePool := (.node gPool3p19_pool19Part0351
    gPool3p19_pool19Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0356 : BasePool := (.leaf ⟨((1485, -6180, 3780), (-348,
    -3915, -6264), (7236,
    1080, -1077)), 0, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0357 : BasePool := (.leaf ⟨((5619, 4500, 1692), (3060,
    -5355, 4080), (3708, -2400,
    -5931)), 0, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0358 : BasePool := (.node gPool3p19_pool19Part0356
    gPool3p19_pool19Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0359 : BasePool := (.leaf ⟨((-4131, 6120, 408), (-2520,
    -1245, -6840), (-5592,
    -3960, 2781)), 0, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0360 : BasePool := (.leaf ⟨((-6165, 4020, 720), (-3372,
    -4275, -5004), (-2304,
    -4500, 5397)), 0, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0361 : BasePool := (.node gPool3p19_pool19Part0359
    gPool3p19_pool19Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0362 : BasePool := (.node gPool3p19_pool19Part0358
    gPool3p19_pool19Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0363 : BasePool := (.node gPool3p19_pool19Part0355
    gPool3p19_pool19Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0364 : BasePool := (.leaf ⟨((1485, -3780, -6180), (-7236,
    -1077, -1080), (-348, 6264, -3915)), 0, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0365 : BasePool := (.leaf ⟨((6525, -2784, 2088), (2400,
    387,
    -6984), (2520, 6840, 1245)), 0, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0366 : BasePool := (.node gPool3p19_pool19Part0364
    gPool3p19_pool19Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0367 : BasePool := (.leaf ⟨((-2465, 4930, -4930), (4318,
    5185,
    3026), (5474, -1870, -4607)), 2, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0368 : BasePool := (.leaf ⟨((-6335, -2030, -3230),
    (-1670,
    7105,
    -1190), (3430, -290, -6545)), 1, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0369 : BasePool := (.node gPool3p19_pool19Part0367
    gPool3p19_pool19Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0370 : BasePool := (.node gPool3p19_pool19Part0366
    gPool3p19_pool19Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0371 : BasePool := (.leaf ⟨((145, -230, 7390), (6670,
    -3185, -230), (3190, 6670, 145)), 1, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0372 : BasePool := (.leaf ⟨((-5375, -2750, -4270),
    (-4730,
    4975,
    2750), (1850, 4730, -5375)), 2, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0373 : BasePool := (.node gPool3p19_pool19Part0371
    gPool3p19_pool19Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0374 : BasePool := (.leaf ⟨((4655, 4610, 3430), (-5590,
    4655,
    1330), (-1330, -3430, 6415)), 2, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0375 : BasePool := (.leaf ⟨((6315, 720, 3780), (-3456,
    -2133, 6180),
    (1692, -7044, -1485)), 0, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0376 : BasePool := (.node gPool3p19_pool19Part0374
    gPool3p19_pool19Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0377 : BasePool := (.node gPool3p19_pool19Part0373
    gPool3p19_pool19Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0378 : BasePool := (.node gPool3p19_pool19Part0370
    gPool3p19_pool19Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0379 : BasePool := (.node gPool3p19_pool19Part0363
    gPool3p19_pool19Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0380 : BasePool := (.node gPool3p19_pool19Part0348
    gPool3p19_pool19Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0381 : BasePool := (.node gPool3p19_pool19Part0317
    gPool3p19_pool19Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0382 : BasePool := (.leaf ⟨((4779, 5472, 1380), (5328,
    -4971, 1260), (1860, 180, -7155)), 0, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0383 : BasePool := (.leaf ⟨((5517,
    -3780, -3156), (-2844, -6315, 2592), (-4020, -720, -6165)), 0, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0384 : BasePool := (.node gPool3p19_pool19Part0382
    gPool3p19_pool19Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0385 : BasePool := (.leaf ⟨((4725, 3480, 4500), (2568,
    3915,
    -5724), (-5076, 5220, 1293)), 0, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0386 : BasePool := (.leaf ⟨((-483,
    -2160, -7056), (-7056, 2205, -192), (2160, 6720, -2205)), 0, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0387 : BasePool := (.node gPool3p19_pool19Part0385
    gPool3p19_pool19Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0388 : BasePool := (.node gPool3p19_pool19Part0384
    gPool3p19_pool19Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0389 : BasePool := (.leaf ⟨((-7317, -240, -1044), (-1056,
    405, 7308), (-180, 7380, -435)), 0, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0390 : BasePool := (.leaf ⟨((3453,
    -5760, 3096), (2304, -2205, -6672), (6120, 4080, 765)), 0, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0391 : BasePool := (.node gPool3p19_pool19Part0389
    gPool3p19_pool19Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0392 : BasePool := (.leaf ⟨((-4131,
    -6120, 408), (2520, -1245, 6840), (-5592, 3960, 2781)), 0, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0393 : BasePool := (.leaf ⟨((-435, 180,
    7380), (7308, -1035, 456), (1044, 7320, -117)), 0, 3, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0394 : BasePool := (.node gPool3p19_pool19Part0392
    gPool3p19_pool19Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0395 : BasePool := (.node gPool3p19_pool19Part0391
    gPool3p19_pool19Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0396 : BasePool := (.node gPool3p19_pool19Part0388
    gPool3p19_pool19Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0397 : BasePool := (.leaf ⟨((-2805, 6120, -3060), (-4248,
    1035, 5964), (5364, 4020, 3123)), 0, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0398 : BasePool := (.leaf ⟨((-4437, -4080, -4284),
    (-2784,
    6165, -2988), (5220, -180, -5235)), 0, 3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0399 : BasePool := (.node gPool3p19_pool19Part0397
    gPool3p19_pool19Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0400 : BasePool := (.leaf ⟨((-6813, 1584, 2400), (720,
    6915,
    -2520), (-2784, -2088, -6525)), 0, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0401 : BasePool := (.leaf ⟨((1539, -2352, -6840), (7152,
    1539, 1080), (1080, -6840, 2595)), 0, 4, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0402 : BasePool := (.node gPool3p19_pool19Part0400
    gPool3p19_pool19Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0403 : BasePool := (.node gPool3p19_pool19Part0399
    gPool3p19_pool19Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0404 : BasePool := (.leaf ⟨((6813, -2784, -720), (-2400,
    -6525, 2520), (-1584, -2088, -6915)), 0, 4, 13,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0405 : BasePool := (.leaf ⟨((6525, 2400, 2520), (-2784,
    387,
    6840), (2088, -6984, 1245)), 0, 4, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0406 : BasePool := (.node gPool3p19_pool19Part0404
    gPool3p19_pool19Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0407 : BasePool := (.leaf ⟨((435, -180, 7380), (-1044,
    7317,
    240), (-7308, -1056, 405)), 0, 4, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0408 : BasePool := (.leaf ⟨((3555, -5040, 4080), (6480,
    2589, -2448), (240, 4752, 5661)), 0, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0409 : BasePool := (.node gPool3p19_pool19Part0407
    gPool3p19_pool19Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0410 : BasePool := (.node gPool3p19_pool19Part0406
    gPool3p19_pool19Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0411 : BasePool := (.node gPool3p19_pool19Part0403
    gPool3p19_pool19Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0412 : BasePool := (.node gPool3p19_pool19Part0396
    gPool3p19_pool19Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0413 : BasePool := (.leaf ⟨((2805, -6120, -3060), (-3960,
    -4149, 4668), (-5580, -132,
    -4851)), 0, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0414 : BasePool := (.leaf ⟨((6435, 2136, 2952), (3480,
    -1827, -6264), (-1080, 6840,
    -2595)), 0, 6, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0415 : BasePool := (.node gPool3p19_pool19Part0413
    gPool3p19_pool19Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0416 : BasePool := (.leaf ⟨((2325, -6048, 3564), (6480,
    405,
    -3540), (2700, 4236,
    5427)), 0, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0417 : BasePool := (.leaf ⟨((-2737, 3434, -5950), (-2134,
    5663, 4250), (6530, 3290,
    -1105)), 1, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0418 : BasePool := (.node gPool3p19_pool19Part0416
    gPool3p19_pool19Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0419 : BasePool := (.node gPool3p19_pool19Part0415
    gPool3p19_pool19Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0420 : BasePool := (.leaf ⟨((-6641, 2662, 1870), (3190,
    4495, 4930), (638,
    5234, -5185)), 1, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0421 : BasePool := (.leaf ⟨((1855, -6110, 3730), (-2338,
    -4159, -5650), (6766, 238,
    -2975)), 1, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0422 : BasePool := (.node gPool3p19_pool19Part0420
    gPool3p19_pool19Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0423 : BasePool := (.leaf ⟨((959, 3962, 6170), (5510,
    -4495,
    2030), (4838, 4334,
    -3535)), 1, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0424 : BasePool := (.leaf ⟨((1601, 3890, -6082), (4418,
    -5455, -2326), (-5710, -3130,
    -3505)), 1, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0425 : BasePool := (.node gPool3p19_pool19Part0423
    gPool3p19_pool19Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0426 : BasePool := (.node gPool3p19_pool19Part0422
    gPool3p19_pool19Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0427 : BasePool := (.node gPool3p19_pool19Part0419
    gPool3p19_pool19Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0428 : BasePool := (.leaf ⟨((-4369, 2210, -5542), (5042,
    -2305,
    -4894), (-3190, -6670, -145)), 1, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0429 : BasePool := (.leaf ⟨((2431, 2890, 6358), (-5542,
    4895,
    -106), (-4250, -4730, 3775)), 1, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0430 : BasePool := (.node gPool3p19_pool19Part0428
    gPool3p19_pool19Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0431 : BasePool := (.leaf ⟨((-1007, -6650, -3074), (4570,
    1855, -5510), (5726, -2650, 3857)), 1, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0432 : BasePool := (.leaf ⟨((2431, -4250, 5542), (-5942,
    1825,
    4006), (-3670, -5770, -2815)), 1, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0433 : BasePool := (.node gPool3p19_pool19Part0431
    gPool3p19_pool19Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0434 : BasePool := (.node gPool3p19_pool19Part0430
    gPool3p19_pool19Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0435 : BasePool := (.leaf ⟨((-6385, -670, -3670),
    (3026, -5185, -4318), (-2182, -5230, 4751)), 1, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0436 : BasePool := (.leaf ⟨((4913, 5066, 2210),
    (-5434, 3887, 3170), (1010, -3730, 6305)), 1, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0437 : BasePool := (.node gPool3p19_pool19Part0435
    gPool3p19_pool19Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0438 : BasePool := (.leaf ⟨((-1871, -3722,
    -6110), (-1370, 6385, -3470), (7022, 254, -2305)), 1, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0439 : BasePool := (.leaf ⟨((1135, 2182,
    -6974), (-4730, 5599, 982), (5570, 4310, 2255)), 1, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0440 : BasePool := (.node gPool3p19_pool19Part0438
    gPool3p19_pool19Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0441 : BasePool := (.node gPool3p19_pool19Part0437
    gPool3p19_pool19Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0442 : BasePool := (.node gPool3p19_pool19Part0434
    gPool3p19_pool19Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0443 : BasePool := (.node gPool3p19_pool19Part0427
    gPool3p19_pool19Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0444 : BasePool := (.node gPool3p19_pool19Part0412
    gPool3p19_pool19Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0445 : BasePool := (.leaf ⟨((545, 362, -7366), (6890,
    2609,
    638), (2630, -6910, -145)), 1, 6, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0446 : BasePool := (.leaf ⟨((5185, 4114, 3298), (-5230,
    3425, 3950), (670, -5102, 5311)), 1, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0447 : BasePool := (.node gPool3p19_pool19Part0445
    gPool3p19_pool19Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0448 : BasePool := (.leaf ⟨((-6001, -4318, -170), (-2690,
    3505, 5930), (-3382, 4874, -4415)), 2, 1, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0449 : BasePool := (.leaf ⟨((2735, -5770, 3730), (-2662,
    -4591, -5150), (6334, 562, -3775)), 2, 1, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0450 : BasePool := (.node gPool3p19_pool19Part0448
    gPool3p19_pool19Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0451 : BasePool := (.node gPool3p19_pool19Part0447
    gPool3p19_pool19Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0452 : BasePool := (.leaf ⟨((6239, -1870, 3502), (-398,
    -6785, -2914), (3950, 2270, -5825)), 2, 2,
    9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0453 : BasePool := (.leaf ⟨((-6929, -1010, 2378), (2578,
    -2255, 6554), (-170, 6970, 2465)), 2, 2, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0454 : BasePool := (.node gPool3p19_pool19Part0452
    gPool3p19_pool19Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0455 : BasePool := (.leaf ⟨((-7201, 50, -1682), (1282,
    -4625, -5626), (-1090, -5770, 4495)), 2, 3, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0456 : BasePool := (.leaf ⟨((-2689, -1090, 6802), (-898,
    7295, 814), (-6830, -530, -2785)), 2, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0457 : BasePool := (.node gPool3p19_pool19Part0455
    gPool3p19_pool19Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0458 : BasePool := (.node gPool3p19_pool19Part0454
    gPool3p19_pool19Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0459 : BasePool := (.node gPool3p19_pool19Part0451
    gPool3p19_pool19Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0460 : BasePool := (.leaf ⟨((5633, 1910, -4394), (4790,
    -2095, 5230), (106, -6830, -2833)),
    2, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0461 : BasePool := (.leaf ⟨((1055, 1370, -7190), (-6070,
    4223, -86), (4090, 5914, 1727)), 2, 5, 9,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0462 : BasePool := (.node gPool3p19_pool19Part0460
    gPool3p19_pool19Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0463 : BasePool := (.leaf ⟨((145, -3422, 6554), (7390,
    271,
    -22), (-230, 6550, 3425)), 2, 5, 15,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0464 : BasePool := (.leaf ⟨((-6529, -3422, 590), (590,
    145,
    7370), (-3422, 6554, 145)), 3, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0465 : BasePool := (.node gPool3p19_pool19Part0463
    gPool3p19_pool19Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0466 : BasePool := (.node gPool3p19_pool19Part0462
    gPool3p19_pool19Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0467 : BasePool := (.leaf ⟨((6319, -3142, -2210), (-2470,
    -65, -6970), (2942, 6694, -1105)), 3, 4,
    1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0468 : BasePool := (.leaf ⟨((4031, 2842, 5510), (2570,
    5215,
    -4570), (-5642, 4406, 1855)), 3, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0469 : BasePool := (.node gPool3p19_pool19Part0467
    gPool3p19_pool19Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0470 : BasePool := (.leaf ⟨((3137, -2066, -6370), (-4466,
    -5887, -290), (-4990, 3970, -3745)), 3, 4, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0471 : BasePool := (.leaf ⟨((4591, -4438, 3730), (-5110,
    -5345, -70), (2738, -2534, -6385)), 3, 4, 14,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0472 : BasePool := (.node gPool3p19_pool19Part0470
    gPool3p19_pool19Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0473 : BasePool := (.node gPool3p19_pool19Part0469
    gPool3p19_pool19Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0474 : BasePool := (.node gPool3p19_pool19Part0466
    gPool3p19_pool19Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0475 : BasePool := (.node gPool3p19_pool19Part0459
    gPool3p19_pool19Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0476 : BasePool := (.leaf ⟨((-6545, -3298, -986), (290,
    -2639, 6902),
    (-3430, 6070, 2465)), 3, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0477 : BasePool := (.leaf ⟨((-1855, 1870, -6910), (7150,
    833, -1694), (350,
    -7106, -2017)), 3, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0478 : BasePool := (.node gPool3p19_pool19Part0476
    gPool3p19_pool19Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0479 : BasePool := (.leaf ⟨((7247, -1454, -230), (254,
    97,
    7390), (-1450,
    -7250, 145)), 4, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0480 : BasePool := (.leaf ⟨((-6463, 3130, -1766), (-3590,
    -5455, 3470), (166, 3890,
    6287)), 4, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0481 : BasePool := (.node gPool3p19_pool19Part0479
    gPool3p19_pool19Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0482 : BasePool := (.node gPool3p19_pool19Part0478
    gPool3p19_pool19Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0483 : BasePool := (.leaf ⟨((-1615, -6830, -2330), (2686,
    -2785, 6302),
    (-6698, 530, 3089)), 4, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0484 : BasePool := (.leaf ⟨((-799, -2750, -6818), (4318,
    5375, -2674), (5950,
    -4270, 1025)), 4, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0485 : BasePool := (.node gPool3p19_pool19Part0483
    gPool3p19_pool19Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0486 : BasePool := (.leaf ⟨((3695, 4090, 4930), (-502,
    -5489, 4930), (6386,
    -2798, -2465)), 4, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0487 : BasePool := (.leaf ⟨((-4561, 5698, -1190), (5390,
    4705, 1870), (2198, 286,
    -7055)), 4, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0488 : BasePool := (.node gPool3p19_pool19Part0486
    gPool3p19_pool19Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0489 : BasePool := (.node gPool3p19_pool19Part0485
    gPool3p19_pool19Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0490 : BasePool := (.node gPool3p19_pool19Part0482
    gPool3p19_pool19Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0491 : BasePool := (.leaf ⟨((-1489, 4702, -5510), (1870,
    -5185,
    -4930), (-6998, -2386, -145)), 4, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0492 : BasePool := (.leaf ⟨((-7201, 418, 1630), (-1490,
    1745,
    -7030), (-782, -7174, -1615)), 4, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0493 : BasePool := (.node gPool3p19_pool19Part0491
    gPool3p19_pool19Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0494 : BasePool := (.leaf ⟨((4705, -1870, 5390), (-5390,
    833, 4994), (-1870, -7106, -833)), 4, 5, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0495 : BasePool := (.leaf ⟨((785, -1766, 7138), (-4730,
    5375,
    1850), (-5630, -4762, -559)), 4, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0496 : BasePool := (.node gPool3p19_pool19Part0494
    gPool3p19_pool19Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0497 : BasePool := (.node gPool3p19_pool19Part0493
    gPool3p19_pool19Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0498 : BasePool := (.leaf ⟨((7295, -530, 1090),
    (1090, 5777, -4486), (-530, 4586, 5777)), 4, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0499 : BasePool := (.leaf ⟨((-2465, -4930, 4930),
    (-4930, -2465, -4930), (4930, -4930, -2465)), 3, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0500 : BasePool := (.node gPool3p19_pool19Part0498
    gPool3p19_pool19Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0501 : BasePool := (.leaf ⟨((2465, -4930,
    4930), (-986, -5423, -4930), (6902, 986, -2465)), 2, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0502 : BasePool := (.leaf ⟨((-4437, 5916, 0),
    (-5220, -3915, 3480), (2784, 2088, 6525)), 0, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0503 : BasePool := (.node gPool3p19_pool19Part0501
    gPool3p19_pool19Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0504 : BasePool := (.node gPool3p19_pool19Part0500
    gPool3p19_pool19Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0505 : BasePool := (.node gPool3p19_pool19Part0497
    gPool3p19_pool19Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0506 : BasePool := (.node gPool3p19_pool19Part0490
    gPool3p19_pool19Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0507 : BasePool := (.node gPool3p19_pool19Part0475
    gPool3p19_pool19Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0508 : BasePool := (.node gPool3p19_pool19Part0444
    gPool3p19_pool19Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0509 : BasePool := (.node gPool3p19_pool19Part0381
    gPool3p19_pool19Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p19_pool19Part0510 : BasePool := (.node gPool3p19_pool19Part0254
    gPool3p19_pool19Part0509)

/-- Generated certificate root. -/
noncomputable def pool19 : BasePool := gPool3p19_pool19Part0510

theorem pool19_ok : poolValid 17 29 dirs17 dirs29 pool19 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
