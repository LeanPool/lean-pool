/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p47 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool47` for the quad geo pool5p47 case. -/
noncomputable abbrev gPool5p47_pool47_part_0000 : BasePool := (.leaf ⟨((4279, 3278, -3730), (-4510,
    505, -4730), (-2078, 5654, 2585)), 4, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0001 : BasePool := (.leaf ⟨((-695, -5230, 3890), (-3250,
    -3113,
    -4766), (5650, -2434, -2263)), 4, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0002 : BasePool := (.node gPool5p47_pool47_part_0000
    gPool5p47_pool47_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0003 : BasePool := (.leaf ⟨((6185, -602, 2086), (-2170,
    -1511, 5998), (-70, -6350, -1625)), 4, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0004 : BasePool := (.leaf ⟨((-6265, 154, -1922), (-470,
    6215,
    2030), (1870, 2078, -5929)), 4, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0005 : BasePool := (.node gPool5p47_pool47_part_0003
    gPool5p47_pool47_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0006 : BasePool := (.node gPool5p47_pool47_part_0002
    gPool5p47_pool47_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0007 : BasePool := (.leaf ⟨((5605, -1520, 3040),
    (1520, 6365, 380), (-3040, 380, 5795)), 1, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0008 : BasePool := (.leaf ⟨((805, 6440, 920), (-5704,
    253,
    3220), (3128, -1196, 5635)), 4, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0009 : BasePool := (.node gPool5p47_pool47_part_0007
    gPool5p47_pool47_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0010 : BasePool := (.leaf ⟨((-475, 5320, -3800), (-6536,
    -475,
    152), (-152, 3800, 5339)), 4, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0011 : BasePool := (.leaf ⟨((-3645, -5220, -1560), (2340,
    195, -6120),
    (4920, -3960, 1755)), 0, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0012 : BasePool := (.node gPool5p47_pool47_part_0010
    gPool5p47_pool47_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0013 : BasePool := (.node gPool5p47_pool47_part_0009
    gPool5p47_pool47_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0014 : BasePool := (.node gPool5p47_pool47_part_0006
    gPool5p47_pool47_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0015 : BasePool := (.leaf ⟨((-4395, 180, -4860),
    (-4860, -405, 4380), (-180, 6540, 405)), 0, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0016 : BasePool := (.leaf ⟨((-455, 6430, -1190), (5530,
    1015, 3370), (3490, -770, -5495)), 1, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0017 : BasePool := (.node gPool5p47_pool47_part_0015
    gPool5p47_pool47_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0018 : BasePool := (.leaf ⟨((-1625, -5570, 3050),
    (-4550, -1175, -4570), (4430, -3250, -3575)), 2, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0019 : BasePool := (.leaf ⟨((-99, -6432, -1260),
    (-432, -1251, 6420), (-6540, 180, -405)), 0, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0020 : BasePool := (.node gPool5p47_pool47_part_0018
    gPool5p47_pool47_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0021 : BasePool := (.node gPool5p47_pool47_part_0017
    gPool5p47_pool47_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0022 : BasePool := (.leaf ⟨((3843, 4824,
    -2220), (1560, -3645, -5220), (-5076, 2532, -3285)), 0, 1, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0023 : BasePool := (.leaf ⟨((-2493, -5880,
    1476), (-5976, 2115, -1668), (1020, -1980, -6165)), 0, 2, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0024 : BasePool := (.node gPool5p47_pool47_part_0022
    gPool5p47_pool47_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0025 : BasePool := (.leaf ⟨((55,
    -6410, -1370), (5090, 905, -4030), (4130, -1030, 4985)), 1, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0026 : BasePool := (.leaf ⟨((905, 6410,
    -1030), (5090, -55, 4130), (4030, -1370, -4985)), 1, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0027 : BasePool := (.node gPool5p47_pool47_part_0025
    gPool5p47_pool47_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0028 : BasePool := (.node gPool5p47_pool47_part_0024
    gPool5p47_pool47_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0029 : BasePool := (.node gPool5p47_pool47_part_0021
    gPool5p47_pool47_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0030 : BasePool := (.node gPool5p47_pool47_part_0014
    gPool5p47_pool47_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0031 : BasePool := (.leaf ⟨((6025, 1570, -2050), (-250,
    -4825, -4430), (-2570, 4150, -4375)), 2, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0032 : BasePool := (.leaf ⟨((1175, 5570, 3250), (-4550,
    -1625, 4430), (4570, -3050, 3575)), 2, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0033 : BasePool := (.node gPool5p47_pool47_part_0031
    gPool5p47_pool47_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0034 : BasePool := (.leaf ⟨((5945, 1010, -2570), (-2710,
    3305, -4970), (530, 5570, 3415)), 2, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0035 : BasePool := (.leaf ⟨((-1895, 5990, -1870), (-6190,
    -2105, -470), (-1030, 1630, 6265)), 4, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0036 : BasePool := (.node gPool5p47_pool47_part_0034
    gPool5p47_pool47_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0037 : BasePool := (.node gPool5p47_pool47_part_0033
    gPool5p47_pool47_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0038 : BasePool := (.leaf ⟨((-2301, 5868, 1800), (-468,
    1749, -6300), (-6120, -2340, -195)), 0, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0039 : BasePool := (.leaf ⟨((-5445, -3600, -600), (2640,
    -3141, -5112), (2520, -4488, 4059)), 0, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0040 : BasePool := (.node gPool5p47_pool47_part_0038
    gPool5p47_pool47_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0041 : BasePool := (.leaf ⟨((6119, -2350, -58), (-1342,
    -3625, 5294), (-1930, -4930, -3865)), 1, 2, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0042 : BasePool := (.leaf ⟨((-601, 1190, -6418), (6518,
    455,
    -526), (350, -6430, -1225)), 1, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0043 : BasePool := (.node gPool5p47_pool47_part_0041
    gPool5p47_pool47_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0044 : BasePool := (.node gPool5p47_pool47_part_0040
    gPool5p47_pool47_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0045 : BasePool := (.node gPool5p47_pool47_part_0037
    gPool5p47_pool47_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0046 : BasePool := (.leaf ⟨((-5753, -3050, 754), (-3110,
    5305, -2270), (446, -2350, -6103)),
    1, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0047 : BasePool := (.leaf ⟨((919, 6490, 58), (6442, -905,
    -806), (-790, 170, -6505)), 1, 3, 20,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0048 : BasePool := (.node gPool5p47_pool47_part_0046
    gPool5p47_pool47_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0049 : BasePool := (.leaf ⟨((5705, -610, -3170), (2978,
    3479, 4690), (1246, -5522, 3305)), 2, 1, 19,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0050 : BasePool := (.leaf ⟨((-1511, -4310, -4702),
    (-2998,
    4745, -3386), (5630, 1370, -3065)), 2, 3, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0051 : BasePool := (.node gPool5p47_pool47_part_0049
    gPool5p47_pool47_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0052 : BasePool := (.node gPool5p47_pool47_part_0048
    gPool5p47_pool47_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0053 : BasePool := (.leaf ⟨((775, -1430, 6350), (6266,
    1895,
    -338), (-1762, 6110, 1591)), 2,
    3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0054 : BasePool := (.leaf ⟨((-313, -6490, -866), (-1030,
    905, -6410), (6466, -170, -1063)), 2, 3, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0055 : BasePool := (.node gPool5p47_pool47_part_0053
    gPool5p47_pool47_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0056 : BasePool := (.leaf ⟨((-2711, -3410, 4898), (4898,
    -4345, -314), (3410, 3530, 4345)), 2, 3,
    14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0057 : BasePool := (.leaf ⟨((6055, 1966, 1562), (770,
    -5335,
    3730), (2390, -3262, -5159)), 2, 6, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0058 : BasePool := (.node gPool5p47_pool47_part_0056
    gPool5p47_pool47_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0059 : BasePool := (.node gPool5p47_pool47_part_0055
    gPool5p47_pool47_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0060 : BasePool := (.node gPool5p47_pool47_part_0052
    gPool5p47_pool47_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0061 : BasePool := (.node gPool5p47_pool47_part_0045
    gPool5p47_pool47_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0062 : BasePool := (.node gPool5p47_pool47_part_0030
    gPool5p47_pool47_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0063 : BasePool := (.leaf ⟨((-5705, 610, 3170), (2030,
    -4327, 4486),
    (2510, 4886, 3577)), 2, 6, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0064 : BasePool := (.leaf ⟨((1225, -4934, -4138), (-3430,
    3065, -4670),
    (5450, 3038, -2009)), 2, 6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0065 : BasePool := (.node gPool5p47_pool47_part_0063
    gPool5p47_pool47_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0066 : BasePool := (.leaf ⟨((3113, 3250, 4766), (5230,
    695,
    -3890),
    (-2434, 5650, -2263)), 3, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0067 : BasePool := (.leaf ⟨((-1129, 6250, 1622), (-6022,
    -425, -2554),
    (-2330, -1930, 5815)), 3, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0068 : BasePool := (.node gPool5p47_pool47_part_0066
    gPool5p47_pool47_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0069 : BasePool := (.node gPool5p47_pool47_part_0065
    gPool5p47_pool47_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0070 : BasePool := (.leaf ⟨((-6439, 250, 1202), (-698,
    -6025, -2486), (1010, -2570, 5945)), 3, 3, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0071 : BasePool := (.leaf ⟨((2585, -146, -6022), (-1730,
    -6295, -590), (-5770, 1822, -2521)), 3, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0072 : BasePool := (.node gPool5p47_pool47_part_0070
    gPool5p47_pool47_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0073 : BasePool := (.leaf ⟨((-2455, -5042, -3394),
    (-5410, 3481, -1258), (2770, 2330, -5465)), 3, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0074 : BasePool := (.leaf ⟨((-4825, -4430, 250),
    (-1234, 985, -6362), (4262, -4730, -1559)), 4, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0075 : BasePool := (.node gPool5p47_pool47_part_0073
    gPool5p47_pool47_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0076 : BasePool := (.node gPool5p47_pool47_part_0072
    gPool5p47_pool47_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0077 : BasePool := (.node gPool5p47_pool47_part_0069
    gPool5p47_pool47_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0078 : BasePool := (.leaf ⟨((5273, 3886, 250), (-3614,
    4727,
    2750), (1450, -2350, 5945)), 4, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0079 : BasePool := (.leaf ⟨((-3977,
    86, 5210), (2186, 5977, 1570), (-4730, 2690, -3655)), 4, 4, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0080 : BasePool := (.node gPool5p47_pool47_part_0078
    gPool5p47_pool47_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0081 : BasePool := (.leaf ⟨((-5545,
    -3410, -770), (-770, -217, 6506), (-3410, 5594, -217)), 4, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0082 : BasePool := (.leaf ⟨((3065, 3886,
    -4298), (4670, -4535, -770), (-3430, -2702, -4889)), 4, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0083 : BasePool := (.node gPool5p47_pool47_part_0081
    gPool5p47_pool47_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0084 : BasePool := (.node gPool5p47_pool47_part_0080
    gPool5p47_pool47_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0085 : BasePool := (.leaf ⟨((-2105, 6074, -1282), (5770,
    1415, -2770), (-2290, -2018, -5801)), 4, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0086 : BasePool := (.leaf ⟨((55, -5950, 2750), (3730,
    -2233,
    -4906), (5390, 1606, 3367)), 4, 6, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0087 : BasePool := (.node gPool5p47_pool47_part_0085
    gPool5p47_pool47_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0088 : BasePool := (.leaf ⟨((-1863, -6210, 966), (2070,
    345,
    6210), (-5934, 2070, 1863)), 0, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0089 : BasePool := (.leaf ⟨((6365,
    380, 1520), (380, 5795, -3040), (-1520, 3040, 5605)), 1, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0090 : BasePool := (.node gPool5p47_pool47_part_0088
    gPool5p47_pool47_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0091 : BasePool := (.node gPool5p47_pool47_part_0087
    gPool5p47_pool47_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0092 : BasePool := (.node gPool5p47_pool47_part_0084
    gPool5p47_pool47_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0093 : BasePool := (.node gPool5p47_pool47_part_0077
    gPool5p47_pool47_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0094 : BasePool := (.leaf ⟨((-4681, 530, -4558), (-4558,
    215, 4706), (530, 6530, 215)), 1, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0095 : BasePool := (.leaf ⟨((-4297, -1010, -4846), (4930,
    -295, -4310), (446, -6470, 953)), 3, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0096 : BasePool := (.node gPool5p47_pool47_part_0094
    gPool5p47_pool47_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0097 : BasePool := (.leaf ⟨((-2759, -2350, -5462),
    (-5938,
    775, 2666), (-310, 6070, -2455)), 3, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0098 : BasePool := (.leaf ⟨((1415, -2030, 6070), (1246,
    6185, 1778), (-6278, 770, 1721)), 4, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0099 : BasePool := (.node gPool5p47_pool47_part_0097
    gPool5p47_pool47_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0100 : BasePool := (.node gPool5p47_pool47_part_0096
    gPool5p47_pool47_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0101 : BasePool := (.leaf ⟨((1511, -5630, 2998), (-4702,
    -3065, -3386), (4310, -1370, -4745)), 4, 2, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0102 : BasePool := (.leaf ⟨((2185, 874, 6118), (-4370,
    4807,
    874), (-4370, -4370, 2185)), 1, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0103 : BasePool := (.node gPool5p47_pool47_part_0101
    gPool5p47_pool47_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0104 : BasePool := (.leaf ⟨((-345, 6210, -2070), (-5382,
    -1449, -3450), (-3726, 1518, 5175)), 0, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0105 : BasePool := (.leaf ⟨((2147, 5396, 3040), (-6004,
    2603, -380), (-1520, -2660, 5795)), 2, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0106 : BasePool := (.node gPool5p47_pool47_part_0104
    gPool5p47_pool47_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0107 : BasePool := (.node gPool5p47_pool47_part_0103
    gPool5p47_pool47_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0108 : BasePool := (.node gPool5p47_pool47_part_0100
    gPool5p47_pool47_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0109 : BasePool := (.leaf ⟨((2147, 5396, -3040), (-6004,
    2603, 380), (1520, 2660, 5795)), 1,
    1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0110 : BasePool := (.leaf ⟨((5305, 3110, -2270), (-3710,
    3095, -4430), (-1030, 4870, 4265)), 3, 0, 14,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0111 : BasePool := (.node gPool5p47_pool47_part_0109
    gPool5p47_pool47_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0112 : BasePool := (.leaf ⟨((-4515, 4752, -36), (4320,
    4125,
    2700), (1980, 1836, -5973)), 0, 6, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0113 : BasePool := (.leaf ⟨((4745, -1930, 4090), (3754,
    -1625, -5122), (2522, 6050, -71)), 2, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0114 : BasePool := (.node gPool5p47_pool47_part_0112
    gPool5p47_pool47_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0115 : BasePool := (.node gPool5p47_pool47_part_0111
    gPool5p47_pool47_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0116 : BasePool := (.leaf ⟨((-775, 2350, -6070), (-5938,
    -2759, -310), (-2666, 5462, 2455)), 3, 1,
    14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0117 : BasePool := (.leaf ⟨((5977, -1570, -2186), (2690,
    3655, 4730), (86, -5210, 3977)), 3, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0118 : BasePool := (.node gPool5p47_pool47_part_0116
    gPool5p47_pool47_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0119 : BasePool := (.leaf ⟨((6025, -2578, -146), (-2350,
    -5321, -3022), (1070, 2830, -5815)), 3, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0120 : BasePool := (.leaf ⟨((-5207, -3526, 1850), (3974,
    -4793, 2050), (250, 2750, 5945)), 4, 1, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0121 : BasePool := (.node gPool5p47_pool47_part_0119
    gPool5p47_pool47_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0122 : BasePool := (.node gPool5p47_pool47_part_0118
    gPool5p47_pool47_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0123 : BasePool := (.node gPool5p47_pool47_part_0115
    gPool5p47_pool47_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0124 : BasePool := (.node gPool5p47_pool47_part_0108
    gPool5p47_pool47_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0125 : BasePool := (.node gPool5p47_pool47_part_0093
    gPool5p47_pool47_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0126 : BasePool := (.node gPool5p47_pool47_part_0062
    gPool5p47_pool47_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0127 : BasePool := (.leaf ⟨((-1097, -3130, 5654), (-4150,
    -4055,
    -3050), (4954, -4090, -1303)), 4, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0128 : BasePool := (.leaf ⟨((27, -4800, -4464), (6336,
    -1125, 1248),
    (-1680, -4320, 4635)), 0, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0129 : BasePool := (.node gPool5p47_pool47_part_0127
    gPool5p47_pool47_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0130 : BasePool := (.leaf ⟨((-765, 6420, 1080), (-6228,
    -405,
    -2004), (-1896, -1260, 6147)), 0, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0131 : BasePool := (.leaf ⟨((-5047, 490, -4154), (1030,
    6455,
    -490), (4054, -1030, -5047)), 4, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0132 : BasePool := (.node gPool5p47_pool47_part_0130
    gPool5p47_pool47_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0133 : BasePool := (.node gPool5p47_pool47_part_0129
    gPool5p47_pool47_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0134 : BasePool := (.leaf ⟨((-4163, 5060, 184),
    (2116, 1955, -5888), (-4600, -3680, -2875)), 3, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0135 : BasePool := (.leaf ⟨((2645, 460, -5980), (2116,
    -6187, 460), (-5612, -2116, -2645)), 3, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0136 : BasePool := (.node gPool5p47_pool47_part_0134
    gPool5p47_pool47_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0137 : BasePool := (.leaf ⟨((1015, -770, -6430), (3370,
    -5495, 1190), (-5530, -3490, -455)), 2, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0138 : BasePool := (.leaf ⟨((2235, -6120, -720), (4248,
    2085,
    -4536), (4464, 1080, 4677)), 0, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0139 : BasePool := (.node gPool5p47_pool47_part_0137
    gPool5p47_pool47_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0140 : BasePool := (.node gPool5p47_pool47_part_0136
    gPool5p47_pool47_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0141 : BasePool := (.node gPool5p47_pool47_part_0133
    gPool5p47_pool47_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0142 : BasePool := (.leaf ⟨((-4059, 3960,
    3288), (4920, 1755, 3960), (1512, 4920, -4059)), 0, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0143 : BasePool := (.leaf ⟨((-6147, -1260, -1896),
    (2004, -405, -6228), (1080, -6420, 765)), 0, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0144 : BasePool := (.node gPool5p47_pool47_part_0142
    gPool5p47_pool47_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0145 : BasePool := (.leaf ⟨((4395, -3780,
    -3060), (-1188, 3165, -5616), (4716, 4320, 1437)), 0, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0146 : BasePool := (.leaf ⟨((1155, -3240,
    -5580), (-6264, -1923, -180), (-1548, 5364, -3435)), 0, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0147 : BasePool := (.node gPool5p47_pool47_part_0145
    gPool5p47_pool47_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0148 : BasePool := (.node gPool5p47_pool47_part_0144
    gPool5p47_pool47_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0149 : BasePool := (.leaf ⟨((-4515, 4644, 1008), (3780,
    2667, 4644), (2880, 3780, -4515)), 0, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0150 : BasePool := (.leaf ⟨((-281,
    1342, 6410), (1570, -6215, 1370), (6358, 1594, -55)), 2, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0151 : BasePool := (.node gPool5p47_pool47_part_0149
    gPool5p47_pool47_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0152 : BasePool := (.leaf ⟨((5977,
    1414, -2290), (1114, -6377, -1030), (-2450, 550, -6055)), 2, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0153 : BasePool := (.leaf ⟨((631, 4342,
    -4870), (6470, 215, 1030), (842, -4906, -4265)), 2, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0154 : BasePool := (.node gPool5p47_pool47_part_0152
    gPool5p47_pool47_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0155 : BasePool := (.node gPool5p47_pool47_part_0151
    gPool5p47_pool47_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0156 : BasePool := (.node gPool5p47_pool47_part_0148
    gPool5p47_pool47_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0157 : BasePool := (.node gPool5p47_pool47_part_0141
    gPool5p47_pool47_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0158 : BasePool := (.leaf ⟨((-503, 6454, -1030), (2954,
    -697, -5810), (-5830, -910, -2855)), 2, 4, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0159 : BasePool := (.leaf ⟨((-3095, -3710, 4430), (-2030,
    -4007, -4774), (5410, -3626, 743)), 2, 6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0160 : BasePool := (.node gPool5p47_pool47_part_0158
    gPool5p47_pool47_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0161 : BasePool := (.leaf ⟨((-3529, 5230, 1778), (5278,
    3815, -746), (-1630, 1030, -6265)), 3, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0162 : BasePool := (.leaf ⟨((905, -4670, -4510), (5294,
    -2105, 3242), (-3758, -4090, 3481)), 3, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0163 : BasePool := (.node gPool5p47_pool47_part_0161
    gPool5p47_pool47_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0164 : BasePool := (.node gPool5p47_pool47_part_0160
    gPool5p47_pool47_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0165 : BasePool := (.leaf ⟨((-2681, -3370, 4942), (-3142,
    -3815, -4306), (5090, -4130, -55)), 3, 2, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0166 : BasePool := (.leaf ⟨((3271, 5090, -2522), (-3022,
    -905, -5746), (-4810, 4030, 1895)), 3, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0167 : BasePool := (.node gPool5p47_pool47_part_0165
    gPool5p47_pool47_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0168 : BasePool := (.leaf ⟨((-3449, 1010, 5482), (-5518,
    295, -3526), (-790, -6470, 695)), 3, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0169 : BasePool := (.leaf ⟨((-6473, -1030, -86), (310,
    -2455, 6070), (-986, 5990, 2473)), 3, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0170 : BasePool := (.node gPool5p47_pool47_part_0168
    gPool5p47_pool47_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0171 : BasePool := (.node gPool5p47_pool47_part_0167
    gPool5p47_pool47_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0172 : BasePool := (.node gPool5p47_pool47_part_0164
    gPool5p47_pool47_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0173 : BasePool := (.leaf ⟨((-5815, 706, 2942), (2830,
    -985,
    5830), (1070, 6442, 569)), 3,
    6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0174 : BasePool := (.leaf ⟨((-3305, -3850, 4150), (5530,
    -3223, 1414), (1210, 4214, 4873)), 3, 6, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0175 : BasePool := (.node gPool5p47_pool47_part_0173
    gPool5p47_pool47_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0176 : BasePool := (.leaf ⟨((-2585, 2078, -5654), (-3730,
    4279, 3278), (4730, 4510, -505)), 3, 6, 16,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0177 : BasePool := (.leaf ⟨((-4375, -4298, 2314), (-4150,
    1639, -4802), (2570, -4670, -3815)), 4, 6, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0178 : BasePool := (.node gPool5p47_pool47_part_0176
    gPool5p47_pool47_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0179 : BasePool := (.node gPool5p47_pool47_part_0175
    gPool5p47_pool47_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0180 : BasePool := (.leaf ⟨((-315, 5880, 2880), (-4920,
    -2115, 3780), (4320, -1980, 4515)),
    0, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0181 : BasePool := (.leaf ⟨((1219, -92, 6440), (-4508,
    4669,
    920), (-4600, -4600, 805)), 2, 4, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0182 : BasePool := (.node gPool5p47_pool47_part_0180
    gPool5p47_pool47_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0183 : BasePool := (.leaf ⟨((3285, 5220, 2220), (-5580,
    3435, 180), (-1020, -1980, 6165)), 0, 0, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0184 : BasePool := (.leaf ⟨((-2105, 5990, -1630), (-6190,
    -1895, 1030), (470, 1870, 6265)), 4, 0, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0185 : BasePool := (.node gPool5p47_pool47_part_0183
    gPool5p47_pool47_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0186 : BasePool := (.node gPool5p47_pool47_part_0182
    gPool5p47_pool47_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0187 : BasePool := (.node gPool5p47_pool47_part_0179
    gPool5p47_pool47_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0188 : BasePool := (.node gPool5p47_pool47_part_0172
    gPool5p47_pool47_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0189 : BasePool := (.node gPool5p47_pool47_part_0157
    gPool5p47_pool47_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0190 : BasePool := (.leaf ⟨((-387, 6120, 2316), (-5784,
    765,
    -2988),
    (-3060, -2220, 5355)), 0, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0191 : BasePool := (.leaf ⟨((4515, 1980, -4320), (-36,
    5973,
    2700), (4752,
    -1836, 4125)), 0, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0192 : BasePool := (.node gPool5p47_pool47_part_0190
    gPool5p47_pool47_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0193 : BasePool := (.leaf ⟨((-99, 6432, -1260), (432,
    -1251,
    -6420), (-6540,
    -180, -405)), 0, 4, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0194 : BasePool := (.leaf ⟨((-2119, -4342, -4430), (4870,
    1735, -4030), (3842, -4594,
    2665)), 2, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0195 : BasePool := (.node gPool5p47_pool47_part_0193
    gPool5p47_pool47_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0196 : BasePool := (.node gPool5p47_pool47_part_0192
    gPool5p47_pool47_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0197 : BasePool := (.leaf ⟨((-4375, -2050, -4430),
    (-4862,
    2359, 3710),
    (434, 5762, -3095)), 2, 1, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0198 : BasePool := (.leaf ⟨((-343, 5174, -4010), (3626,
    -3193, -4430),
    (-5450, -2450, -2695)), 2, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0199 : BasePool := (.node gPool5p47_pool47_part_0197
    gPool5p47_pool47_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0200 : BasePool := (.leaf ⟨((2695, 4010, 4430), (3878,
    -4871, 2050),
    (4546, 1778, -4375)), 4, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0201 : BasePool := (.leaf ⟨((1897, -6250, 554), (6230,
    1945,
    610), (-746,
    350, 6503)), 4, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0202 : BasePool := (.node gPool5p47_pool47_part_0200
    gPool5p47_pool47_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0203 : BasePool := (.node gPool5p47_pool47_part_0199
    gPool5p47_pool47_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0204 : BasePool := (.node gPool5p47_pool47_part_0196
    gPool5p47_pool47_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0205 : BasePool := (.leaf ⟨((4519, -742, -4690), (4550,
    -1175,
    4570), (-1358, -6406, -295)), 4, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0206 : BasePool := (.leaf ⟨((3863, -1934, 4930), (-1234,
    -6263,
    -1490), (5150, -50, -4055)), 4, 4, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0207 : BasePool := (.node gPool5p47_pool47_part_0205
    gPool5p47_pool47_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0208 : BasePool := (.leaf ⟨((3655, -5110, 1870), (-2690,
    -3655, -4730), (4730, 1870, -4135)), 3, 0, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0209 : BasePool := (.leaf ⟨((3305, -2350, -5150), (3850,
    5305,
    50), (4150, -3050, 4055)), 2, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0210 : BasePool := (.node gPool5p47_pool47_part_0208
    gPool5p47_pool47_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0211 : BasePool := (.node gPool5p47_pool47_part_0207
    gPool5p47_pool47_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0212 : BasePool := (.leaf ⟨((1015, 3370, -5530), (-770,
    -5495, -3490), (-6430, 1190, -455)), 2, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0213 : BasePool := (.leaf ⟨((4515, -1980, 4320), (36,
    5973,
    2700), (-4752, -1836, 4125)), 0, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0214 : BasePool := (.node gPool5p47_pool47_part_0212
    gPool5p47_pool47_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0215 : BasePool := (.leaf ⟨((3645, 1560, 5220), (4824,
    -3843,
    -2220), (2532, 5076, -3285)), 0, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0216 : BasePool := (.leaf ⟨((-2781, -4860, 3408), (5340,
    -405,
    3780), (-2592, 4380, 4131)), 0, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0217 : BasePool := (.node gPool5p47_pool47_part_0215
    gPool5p47_pool47_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0218 : BasePool := (.node gPool5p47_pool47_part_0214
    gPool5p47_pool47_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0219 : BasePool := (.node gPool5p47_pool47_part_0211
    gPool5p47_pool47_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0220 : BasePool := (.node gPool5p47_pool47_part_0204
    gPool5p47_pool47_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0221 : BasePool := (.leaf ⟨((3045,
    -2304, -5328), (-5760, -453, -3096), (720, 6120, -2235)), 0, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0222 : BasePool := (.leaf ⟨((6439, 1202,
    250), (1010, -5945, 2570), (698, -2486, -6025)), 3, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0223 : BasePool := (.node gPool5p47_pool47_part_0221
    gPool5p47_pool47_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0224 : BasePool := (.leaf ⟨((457, -4990,
    4226), (-5630, -2455, -2290), (3326, -3470, -4457)), 4, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0225 : BasePool := (.leaf ⟨((-299, 6532,
    -460), (2668, -299, -5980), (-5980, -460, -2645)), 2, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0226 : BasePool := (.node gPool5p47_pool47_part_0224
    gPool5p47_pool47_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0227 : BasePool := (.node gPool5p47_pool47_part_0223
    gPool5p47_pool47_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0228 : BasePool := (.leaf ⟨((2147, -5396, 3040), (6004,
    2603, 380), (-1520, 2660, 5795)), 4, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0229 : BasePool := (.leaf ⟨((-315,
    -4920, 4320), (5880, -2115, -1980), (2880, 3780, 4515)), 0, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0230 : BasePool := (.node gPool5p47_pool47_part_0228
    gPool5p47_pool47_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0231 : BasePool := (.leaf ⟨((5705, 610, -3170), (790,
    -6505,
    170), (-3130, -530, -5735)), 4, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0232 : BasePool := (.leaf ⟨((4059,
    -4920, 1512), (3960, 1755, -4920), (3288, 3960, 4059)), 0, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0233 : BasePool := (.node gPool5p47_pool47_part_0231
    gPool5p47_pool47_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0234 : BasePool := (.node gPool5p47_pool47_part_0230
    gPool5p47_pool47_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0235 : BasePool := (.node gPool5p47_pool47_part_0227
    gPool5p47_pool47_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0236 : BasePool := (.leaf ⟨((675, 6300, -1680), (2436,
    1323,
    5940), (6048, -1236, -2205)), 0, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0237 : BasePool := (.leaf ⟨((2883, 4356, 3960), (-1980,
    -3435, 5220), (5544, -3492, -195)), 0, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0238 : BasePool := (.node gPool5p47_pool47_part_0236
    gPool5p47_pool47_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0239 : BasePool := (.leaf ⟨((-887, -566, -6470), (1766,
    6263, -790), (6250, -1850, -695)), 1, 1, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0240 : BasePool := (.leaf ⟨((-3817, -4810, 2294), (4810,
    -1895, 4030), (-2294, 4030, 4633)), 1, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0241 : BasePool := (.node gPool5p47_pool47_part_0239
    gPool5p47_pool47_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0242 : BasePool := (.node gPool5p47_pool47_part_0238
    gPool5p47_pool47_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0243 : BasePool := (.leaf ⟨((1735, 4030, -4870), (-2882,
    4999, 3110), (5626, 1318, 3095)), 2, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0244 : BasePool := (.leaf ⟨((5273, 3614, 1450), (3886,
    -4727, -2350), (-250, 2750, -5945)), 2, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0245 : BasePool := (.node gPool5p47_pool47_part_0243
    gPool5p47_pool47_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0246 : BasePool := (.leaf ⟨((3481, -5258, 1790), (3050,
    3575, 4570), (-4642, -1594, 4345)), 2, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0247 : BasePool := (.leaf ⟨((-281, 6358, -1570), (6410,
    -55,
    -1370), (-1342, -1594, -6215)), 2, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0248 : BasePool := (.node gPool5p47_pool47_part_0246
    gPool5p47_pool47_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0249 : BasePool := (.node gPool5p47_pool47_part_0245
    gPool5p47_pool47_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0250 : BasePool := (.node gPool5p47_pool47_part_0242
    gPool5p47_pool47_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0251 : BasePool := (.node gPool5p47_pool47_part_0235
    gPool5p47_pool47_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0252 : BasePool := (.node gPool5p47_pool47_part_0220
    gPool5p47_pool47_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0253 : BasePool := (.node gPool5p47_pool47_part_0189
    gPool5p47_pool47_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0254 : BasePool := (.node gPool5p47_pool47_part_0126
    gPool5p47_pool47_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0255 : BasePool := (.leaf ⟨((-103, -6554, 50), (4054,
    -103,
    -5150), (5150, -50, 4055)), 3, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0256 : BasePool := (.leaf ⟨((-4345, -3410, 3530), (-4898,
    2711, -3410),
    (314, -4898, -4345)), 3, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0257 : BasePool := (.node gPool5p47_pool47_part_0255
    gPool5p47_pool47_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0258 : BasePool := (.leaf ⟨((-985, 6070, 2270), (-4954,
    775,
    -4222),
    (-4178, -2350, 4471)), 3, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0259 : BasePool := (.leaf ⟨((2935, 5234, 2638), (-1630,
    -2105, 5990), (5630,
    -3338, 359)), 3, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0260 : BasePool := (.node gPool5p47_pool47_part_0258
    gPool5p47_pool47_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0261 : BasePool := (.node gPool5p47_pool47_part_0257
    gPool5p47_pool47_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0262 : BasePool := (.leaf ⟨((5401, -3682, -490), (-3710,
    -5305,
    -1030), (182, 1126, -6455)), 4, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0263 : BasePool := (.leaf ⟨((649, 5990, 2582), (6518,
    -695,
    -26),
    (250, 2570, -6025)), 4, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0264 : BasePool := (.node gPool5p47_pool47_part_0262
    gPool5p47_pool47_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0265 : BasePool := (.leaf ⟨((4615, 2330, -4030), (-3802,
    5161,
    -1370), (2686, 3302, 4985)), 4, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0266 : BasePool := (.leaf ⟨((-2441, 638, 6050), (3410,
    -5255, 1930),
    (5038, 3866, 1625)), 4, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0267 : BasePool := (.node gPool5p47_pool47_part_0265
    gPool5p47_pool47_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0268 : BasePool := (.node gPool5p47_pool47_part_0264
    gPool5p47_pool47_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0269 : BasePool := (.node gPool5p47_pool47_part_0261
    gPool5p47_pool47_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0270 : BasePool := (.leaf ⟨((-323, 6460, -1064),
    (380, -1045, -6460), (-6536, -380, -323)), 1, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0271 : BasePool := (.leaf ⟨((3305, -5530, -1210), (2906,
    455, 5858), (-4858, -3490, 2681)), 1, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0272 : BasePool := (.node gPool5p47_pool47_part_0270
    gPool5p47_pool47_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0273 : BasePool := (.leaf ⟨((-2441, -5038, -3410),
    (-6050, 1625, 1930), (-638, 3866, -5255)), 3, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0274 : BasePool := (.leaf ⟨((-2183, 5306, -3170),
    (-2506, -3833, -4690), (-5650, -350, 3305)), 3, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0275 : BasePool := (.node gPool5p47_pool47_part_0273
    gPool5p47_pool47_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0276 : BasePool := (.node gPool5p47_pool47_part_0272
    gPool5p47_pool47_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0277 : BasePool := (.leaf ⟨((-4471,
    778, -4730), (3190, -4345, -3730), (-3578, -4846, 2585)), 4, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0278 : BasePool := (.leaf ⟨((2755,
    -2660, -5320), (5852, 2261, 1900), (1064, -5548, 3325)), 2, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0279 : BasePool := (.node gPool5p47_pool47_part_0277
    gPool5p47_pool47_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0280 : BasePool := (.leaf ⟨((-1155,
    -2520, -5940), (-2520, -5379, 2772), (-5940, 2772, -21)), 0, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0281 : BasePool := (.leaf ⟨((-5593, 3326,
    790), (574, 2407, -6070), (-3370, -5110, -2345)), 2, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0282 : BasePool := (.node gPool5p47_pool47_part_0280
    gPool5p47_pool47_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0283 : BasePool := (.node gPool5p47_pool47_part_0279
    gPool5p47_pool47_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0284 : BasePool := (.node gPool5p47_pool47_part_0276
    gPool5p47_pool47_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0285 : BasePool := (.node gPool5p47_pool47_part_0269
    gPool5p47_pool47_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0286 : BasePool := (.leaf ⟨((-3515, -1520, -5320),
    (-5168,
    -1349, 3800), (-1976, 6232, -475)), 2, 1, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0287 : BasePool := (.leaf ⟨((675, -1680, 6300), (6048,
    -2205, -1236), (2436, 5940, 1323)), 0, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0288 : BasePool := (.node gPool5p47_pool47_part_0286
    gPool5p47_pool47_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0289 : BasePool := (.leaf ⟨((2345, -370, -6110), (6070,
    985,
    2270), (790, -6470, 695)), 2, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0290 : BasePool := (.leaf ⟨((-2057, 3974, -4790), (5126,
    3943, 1070), (3530, -3410, -4345)), 3, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0291 : BasePool := (.node gPool5p47_pool47_part_0289
    gPool5p47_pool47_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0292 : BasePool := (.node gPool5p47_pool47_part_0288
    gPool5p47_pool47_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0293 : BasePool := (.leaf ⟨((-4135, 4730, 1870), (1870,
    3655, -5110), (-4730, -2690, -3655)), 2, 0,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0294 : BasePool := (.leaf ⟨((-2883, -5544, -1980),
    (-3960,
    195, 5220), (-4356, 3492, -3435)), 0, 1, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0295 : BasePool := (.node gPool5p47_pool47_part_0293
    gPool5p47_pool47_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0296 : BasePool := (.leaf ⟨((6455, 1030, 490), (-530,
    215,
    6530), (1010, -6470, 295)), 4, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0297 : BasePool := (.leaf ⟨((-4135, 1870, -4730), (-4730,
    -3655, 2690), (-1870, 5110, 3655)), 4, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0298 : BasePool := (.node gPool5p47_pool47_part_0296
    gPool5p47_pool47_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0299 : BasePool := (.node gPool5p47_pool47_part_0295
    gPool5p47_pool47_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0300 : BasePool := (.node gPool5p47_pool47_part_0292
    gPool5p47_pool47_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0301 : BasePool := (.leaf ⟨((-2493, -5976, 1020), (-5880,
    2115, -1980), (1476, -1668,
    -6165)), 0, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0302 : BasePool := (.leaf ⟨((3305, 1010, 5570), (2710,
    -5945, -530), (4970, 2570, -3415)),
    1, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0303 : BasePool := (.node gPool5p47_pool47_part_0301
    gPool5p47_pool47_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0304 : BasePool := (.leaf ⟨((-4265, 4430, 2270), (-4870,
    -3095, -3110), (-1030, -3710,
    5305)), 4, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0305 : BasePool := (.leaf ⟨((2883, 3960, -4356), (5544,
    -195, 3492), (1980, -5220, -3435)),
    0, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0306 : BasePool := (.node gPool5p47_pool47_part_0304
    gPool5p47_pool47_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0307 : BasePool := (.node gPool5p47_pool47_part_0303
    gPool5p47_pool47_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0308 : BasePool := (.leaf ⟨((3655, 4990, 2170), (-4382,
    4249, -2390), (-3226, -118,
    5705)), 1, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0309 : BasePool := (.leaf ⟨((-1895, -1430, -6110),
    (-6266,
    775, 1762), (338, 6350, -1591)),
    1, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0310 : BasePool := (.node gPool5p47_pool47_part_0308
    gPool5p47_pool47_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0311 : BasePool := (.leaf ⟨((-5431, 3050, 2042), (-58,
    3575,
    -5494), (-3670, -4570,
    -2935)), 1, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0312 : BasePool := (.leaf ⟨((5495, 770, -3490), (-2974,
    4535, -3682), (1982, 4670,
    4151)), 1, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0313 : BasePool := (.node gPool5p47_pool47_part_0311
    gPool5p47_pool47_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0314 : BasePool := (.node gPool5p47_pool47_part_0310
    gPool5p47_pool47_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0315 : BasePool := (.node gPool5p47_pool47_part_0307
    gPool5p47_pool47_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0316 : BasePool := (.node gPool5p47_pool47_part_0300
    gPool5p47_pool47_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0317 : BasePool := (.node gPool5p47_pool47_part_0285
    gPool5p47_pool47_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0318 : BasePool := (.leaf ⟨((569, 1070, -6442),
    (-2942, 5815, 706), (5830, 2830, 985)), 1, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0319 : BasePool := (.leaf ⟨((-3833, -350, -5306), (4690,
    -3305, -3170), (-2506, -5650, 2183)), 1, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0320 : BasePool := (.node gPool5p47_pool47_part_0318
    gPool5p47_pool47_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0321 : BasePool := (.leaf ⟨((-2695, 1310, -5830),
    (-5950, -1177, 2486), (-550, 6314, 1673)), 1, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0322 : BasePool := (.leaf ⟨((-6025, -1570, 2050), (-1906,
    6215, -842), (-1742, -1370, -6169)), 2, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0323 : BasePool := (.node gPool5p47_pool47_part_0321
    gPool5p47_pool47_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0324 : BasePool := (.node gPool5p47_pool47_part_0320
    gPool5p47_pool47_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0325 : BasePool := (.leaf ⟨((5545, 770, -3410),
    (-1694, 6185, -1358), (3058, 2030, 5431)), 3, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0326 : BasePool := (.leaf ⟨((2935, -2074, 5482), (-5770,
    55, 3110), (-1030, -6218, -1801)), 3, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0327 : BasePool := (.node gPool5p47_pool47_part_0325
    gPool5p47_pool47_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0328 : BasePool := (.leaf ⟨((-295, 3526, -5518), (-6470,
    695, 790), (1010, 5482, 3449)), 3, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0329 : BasePool := (.leaf ⟨((-4985, -1030, 4130), (1322,
    5671,
    3010), (-4046, 3122, -4105)), 4, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0330 : BasePool := (.node gPool5p47_pool47_part_0328
    gPool5p47_pool47_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0331 : BasePool := (.node gPool5p47_pool47_part_0327
    gPool5p47_pool47_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0332 : BasePool := (.node gPool5p47_pool47_part_0324
    gPool5p47_pool47_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0333 : BasePool := (.leaf ⟨((-3305, 5150,
    -2350), (-5570, -2473, 2414), (1010, 3214, 5623)), 4, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0334 : BasePool := (.leaf ⟨((1175, -5570, -3250),
    (4550, -1625, 4430), (-4570, -3050, 3575)), 3, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0335 : BasePool := (.node gPool5p47_pool47_part_0333
    gPool5p47_pool47_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0336 : BasePool := (.leaf ⟨((5047, -2510,
    3346), (-2050, -6055, -1450), (3646, 70, -5447)), 1, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0337 : BasePool := (.leaf ⟨((-103, 6554, -50),
    (-4054, -103, -5150), (-5150, -50, 4055)), 2, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0338 : BasePool := (.node gPool5p47_pool47_part_0336
    gPool5p47_pool47_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0339 : BasePool := (.node gPool5p47_pool47_part_0335
    gPool5p47_pool47_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0340 : BasePool := (.leaf ⟨((-4121,
    -2522, 4430), (-2150, 6025, 1430), (-4622, -554, -4615)), 2, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0341 : BasePool := (.leaf ⟨((2455,
    -3890, 4670), (-2770, 3767, 4594), (-5410, -3694, -233)), 2, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0342 : BasePool := (.node gPool5p47_pool47_part_0340
    gPool5p47_pool47_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0343 : BasePool := (.leaf ⟨((-905, -1030, -6410), (-1654,
    6295, -778), (6278, 1510, -1129)), 3, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0344 : BasePool := (.leaf ⟨((-1591, -6110, 1762), (338,
    -1895, -6266), (6350, -1430, 775)), 4, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0345 : BasePool := (.node gPool5p47_pool47_part_0343
    gPool5p47_pool47_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0346 : BasePool := (.node gPool5p47_pool47_part_0342
    gPool5p47_pool47_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0347 : BasePool := (.node gPool5p47_pool47_part_0339
    gPool5p47_pool47_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0348 : BasePool := (.node gPool5p47_pool47_part_0332
    gPool5p47_pool47_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0349 : BasePool := (.leaf ⟨((-887, -6190, -1966), (-5090,
    1895, -3670), (4034, 1030,
    -5063)), 4, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0350 : BasePool := (.leaf ⟨((3817, -4810, -2294), (4810,
    1895, 4030), (-2294, -4030,
    4633)), 3, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0351 : BasePool := (.node gPool5p47_pool47_part_0349
    gPool5p47_pool47_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0352 : BasePool := (.leaf ⟨((6055, -1966, -1562), (-770,
    -5335, 3730), (-2390,
    -3262, -5159)), 3, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0353 : BasePool := (.leaf ⟨((1945, 4030, -4790), (4226,
    2855, 4118), (4618, -4310,
    -1751)), 1, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0354 : BasePool := (.node gPool5p47_pool47_part_0352
    gPool5p47_pool47_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0355 : BasePool := (.node gPool5p47_pool47_part_0351
    gPool5p47_pool47_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0356 : BasePool := (.leaf ⟨((-6265, -154, 1922), (470,
    6215,
    2030),
    (-1870, 2078, -5929)), 1, 6, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0357 : BasePool := (.leaf ⟨((5465, -2158, -2906), (-2770,
    -5881, -842),
    (-2330, 1930, -5815)), 2, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0358 : BasePool := (.node gPool5p47_pool47_part_0356
    gPool5p47_pool47_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0359 : BasePool := (.leaf ⟨((1591, 5762, 2690), (-4430,
    -985,
    4730), (4562, -2966, 3655)), 4, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0360 : BasePool := (.leaf ⟨((-5635, 2668, 2024), (-3220,
    -5405,
    -1840), (920, -2576, 5957)), 3, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0361 : BasePool := (.node gPool5p47_pool47_part_0359
    gPool5p47_pool47_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0362 : BasePool := (.node gPool5p47_pool47_part_0358
    gPool5p47_pool47_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0363 : BasePool := (.node gPool5p47_pool47_part_0355
    gPool5p47_pool47_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0364 : BasePool := (.leaf ⟨((1045, -4940,
    4180), (4180, -2717, -4256), (4940, 3344, 2717)), 1, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0365 : BasePool := (.leaf ⟨((-985, 2270, -6070),
    (6470, 695, -790), (370, -6110, -2345)), 1, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0366 : BasePool := (.node gPool5p47_pool47_part_0364
    gPool5p47_pool47_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0367 : BasePool := (.leaf ⟨((2345, -5110, -3370),
    (3010, 4105, -4130), (5330, -70, 3815)), 1, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0368 : BasePool := (.leaf ⟨((5705, 2170, 2390), (2030,
    -6185, 770), (2510, 70, -6055)), 3, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0369 : BasePool := (.node gPool5p47_pool47_part_0367
    gPool5p47_pool47_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0370 : BasePool := (.node gPool5p47_pool47_part_0366
    gPool5p47_pool47_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0371 : BasePool := (.leaf ⟨((6435, -1020, -720),
    (-1188, -6165, -1884), (-384, 1980, -6237)), 0, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0372 : BasePool := (.leaf ⟨((-3645, -36, -5448),
    (-5340, 1323, 3564), (1080, 6420, -765)), 0, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0373 : BasePool := (.node gPool5p47_pool47_part_0371
    gPool5p47_pool47_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0374 : BasePool := (.leaf ⟨((-2455, -2770,
    -5410), (-6070, 1415, 2030), (310, 5770, -3095)), 1, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0375 : BasePool := (.leaf ⟨((-4105, 4970, 1190),
    (2030, 185, 6230), (4690, 4270, -1655)), 1, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0376 : BasePool := (.node gPool5p47_pool47_part_0374
    gPool5p47_pool47_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0377 : BasePool := (.node gPool5p47_pool47_part_0373
    gPool5p47_pool47_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0378 : BasePool := (.node gPool5p47_pool47_part_0370
    gPool5p47_pool47_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0379 : BasePool := (.node gPool5p47_pool47_part_0363
    gPool5p47_pool47_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0380 : BasePool := (.node gPool5p47_pool47_part_0348
    gPool5p47_pool47_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0381 : BasePool := (.node gPool5p47_pool47_part_0317
    gPool5p47_pool47_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0382 : BasePool := (.leaf ⟨((-6215, 2030, -470), (1370,
    5095, 3890), (1570, 3590, -5255)), 3, 0,
    15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0383 : BasePool := (.leaf ⟨((-6505, -170, -790), (530,
    -5735, -3130), (-610, -3170, 5705)), 3, 0, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0384 : BasePool := (.node gPool5p47_pool47_part_0382
    gPool5p47_pool47_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0385 : BasePool := (.leaf ⟨((-2853, 5880, -504), (-504,
    315,
    6528), (5880, 2880, 315)), 0, 2, 12,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0386 : BasePool := (.leaf ⟨((-3909, 5040, 1512), (5040,
    3045, 2880), (1512, 2880, -5691)), 0, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0387 : BasePool := (.node gPool5p47_pool47_part_0385
    gPool5p47_pool47_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0388 : BasePool := (.node gPool5p47_pool47_part_0384
    gPool5p47_pool47_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0389 : BasePool := (.leaf ⟨((-765, 6120, -2220), (-5784,
    387, 3060), (2988, 2316, 5355)), 0, 4, 15,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0390 : BasePool := (.leaf ⟨((3045, -5760, 720), (5760,
    3099,
    432), (-720, 432, 6501)), 0, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0391 : BasePool := (.node gPool5p47_pool47_part_0389
    gPool5p47_pool47_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0392 : BasePool := (.leaf ⟨((-5335, -3530, 1430), (3730,
    -4345, 3190), (-770, 3410, 5545)), 3, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0393 : BasePool := (.leaf ⟨((-5283, -3744, -1020), (2640,
    -2205, -5580), (2844, -4908, 3285)), 0, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0394 : BasePool := (.node gPool5p47_pool47_part_0392
    gPool5p47_pool47_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0395 : BasePool := (.node gPool5p47_pool47_part_0391
    gPool5p47_pool47_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0396 : BasePool := (.node gPool5p47_pool47_part_0388
    gPool5p47_pool47_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0397 : BasePool := (.leaf ⟨((5859, 2412, -1680), (-588,
    -2709, -5940), (-2880, 5460, -2205)), 0, 1,
    18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0398 : BasePool := (.leaf ⟨((1323, -3564, 5340), (-6420,
    -765, 1080), (36, -5448, -3645)), 0, 4, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0399 : BasePool := (.node gPool5p47_pool47_part_0397
    gPool5p47_pool47_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0400 : BasePool := (.leaf ⟨((-6501, -432, -720), (-432,
    -3099, 5760), (-720, 5760, 3045)), 0, 4, 19,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0401 : BasePool := (.leaf ⟨((5205, 3780, -1260), (3780,
    -4029, 3528), (1260, -3528, -5379)), 0, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0402 : BasePool := (.node gPool5p47_pool47_part_0400
    gPool5p47_pool47_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0403 : BasePool := (.node gPool5p47_pool47_part_0399
    gPool5p47_pool47_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0404 : BasePool := (.leaf ⟨((5445, 3624, 432), (-3240,
    5157,
    -2424), (-1680, 1800, 6075)), 0, 5, 9,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0405 : BasePool := (.leaf ⟨((2695, -5230, 2890), (-3130,
    1465, 5570), (-5090, -3670, -1895)), 3, 0, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0406 : BasePool := (.node gPool5p47_pool47_part_0404
    gPool5p47_pool47_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0407 : BasePool := (.leaf ⟨((-505, 4510, -4730), (-6490,
    -905, -170), (-770, 4670, 4535)), 4, 0, 14,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0408 : BasePool := (.leaf ⟨((-5445, -2640, -2520),
    (-3600,
    3141, 4488), (-600, 5112, -4059)), 0, 5, 17,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0409 : BasePool := (.node gPool5p47_pool47_part_0407
    gPool5p47_pool47_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0410 : BasePool := (.node gPool5p47_pool47_part_0406
    gPool5p47_pool47_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0411 : BasePool := (.node gPool5p47_pool47_part_0403
    gPool5p47_pool47_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0412 : BasePool := (.node gPool5p47_pool47_part_0396
    gPool5p47_pool47_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0413 : BasePool := (.leaf ⟨((3047, 3446, 4670), (-5654,
    2953, 1510), (-1310,
    -4730, 4345)), 1, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0414 : BasePool := (.leaf ⟨((905, -4510, 4670), (3758,
    -3481, -4090), (5294, 3242,
    2105)), 1, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0415 : BasePool := (.node gPool5p47_pool47_part_0413
    gPool5p47_pool47_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0416 : BasePool := (.leaf ⟨((5161, -3302, -2330), (-1370,
    -4985, 4030), (-3802,
    -2686, -4615)), 1, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0417 : BasePool := (.leaf ⟨((1799, -3718, 5090), (2170,
    5335, 3130), (-5918, 826,
    2695)), 1, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0418 : BasePool := (.node gPool5p47_pool47_part_0416
    gPool5p47_pool47_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0419 : BasePool := (.node gPool5p47_pool47_part_0415
    gPool5p47_pool47_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0420 : BasePool := (.leaf ⟨((-407, 5074, -4130), (-5074,
    -2857, -3010),
    (-4130, 3010, 4105)), 1, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0421 : BasePool := (.leaf ⟨((-6185, 70, 2170), (-1162,
    -5641, -3130), (1834,
    -3338, 5335)), 1, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0422 : BasePool := (.node gPool5p47_pool47_part_0420
    gPool5p47_pool47_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0423 : BasePool := (.leaf ⟨((6439, -698, -1010), (-250,
    -6025, 2570),
    (-1202, -2486, -5945)), 1, 1, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0424 : BasePool := (.leaf ⟨((-1625, 1930, -6050), (3866,
    5255, 638), (5038,
    -3410, -2441)), 1, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0425 : BasePool := (.node gPool5p47_pool47_part_0423
    gPool5p47_pool47_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0426 : BasePool := (.node gPool5p47_pool47_part_0422
    gPool5p47_pool47_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0427 : BasePool := (.node gPool5p47_pool47_part_0419
    gPool5p47_pool47_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0428 : BasePool := (.leaf ⟨((-5753, -1070, -2954), (-770,
    -5495, 3490), (-3046, 3410, 4697)), 1, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0429 : BasePool := (.leaf ⟨((-6185, 70, 2170), (2086,
    -1625,
    5998), (602, 6350, 1511)), 1, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0430 : BasePool := (.node gPool5p47_pool47_part_0428
    gPool5p47_pool47_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0431 : BasePool := (.leaf ⟨((-3415, 5570, 530), (926,
    1175,
    -6382), (-5518, -3250, -1399)), 1, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0432 : BasePool := (.leaf ⟨((4615, -4430, -1430), (1826,
    3575,
    -5182), (4282, 3250, 3751)), 1, 2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0433 : BasePool := (.node gPool5p47_pool47_part_0431
    gPool5p47_pool47_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0434 : BasePool := (.node gPool5p47_pool47_part_0430
    gPool5p47_pool47_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0435 : BasePool := (.leaf ⟨((6169, -1370, -1742),
    (-842, -6215, 1906), (-2050, -1570, -6025)), 1, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0436 : BasePool := (.leaf ⟨((-599, -5390, 3682),
    (-6482, 55, -974), (770, -3730, -5335)), 1, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0437 : BasePool := (.node gPool5p47_pool47_part_0435
    gPool5p47_pool47_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0438 : BasePool := (.leaf ⟨((6055, -770, -2390),
    (-1966, -5335, -3262), (-1562, 3730, -5159)), 1, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0439 : BasePool := (.leaf ⟨((-5977, -1570, 2186),
    (-2690, 3655, -4730), (-86, -5210, -3977)), 1, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0440 : BasePool := (.node gPool5p47_pool47_part_0438
    gPool5p47_pool47_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0441 : BasePool := (.node gPool5p47_pool47_part_0437
    gPool5p47_pool47_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0442 : BasePool := (.node gPool5p47_pool47_part_0434
    gPool5p47_pool47_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0443 : BasePool := (.node gPool5p47_pool47_part_0427
    gPool5p47_pool47_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0444 : BasePool := (.node gPool5p47_pool47_part_0412
    gPool5p47_pool47_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0445 : BasePool := (.leaf ⟨((-6407, 1210, -674), (-1030,
    -6295, -1510), (-926, -1370, 6343)), 1, 3, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0446 : BasePool := (.leaf ⟨((-5161, 4010, -502), (-2998,
    -4345, -3886), (-2710, -2830, 5255)), 1, 3, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0447 : BasePool := (.node gPool5p47_pool47_part_0445
    gPool5p47_pool47_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0448 : BasePool := (.leaf ⟨((3481, -5258, -1790), (3050,
    3575, -4570), (4642, 1594, 4345)), 1, 4, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0449 : BasePool := (.leaf ⟨((5335, 2170, 3130), (-3718,
    1799, 5090), (826, -5918, 2695)), 1, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0450 : BasePool := (.node gPool5p47_pool47_part_0448
    gPool5p47_pool47_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0451 : BasePool := (.node gPool5p47_pool47_part_0447
    gPool5p47_pool47_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0452 : BasePool := (.leaf ⟨((5431, -1358, -3410), (2030,
    6185, 770), (3058, -1694, 5545)), 1, 4, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0453 : BasePool := (.leaf ⟨((-1129, 1622, -6250), (-2330,
    5815, 1930), (6022, 2554, -425)), 1, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0454 : BasePool := (.node gPool5p47_pool47_part_0452
    gPool5p47_pool47_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0455 : BasePool := (.leaf ⟨((775, -6266, 1762), (-1430,
    -1895, -6110), (6350, 338, -1591)), 1, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0456 : BasePool := (.leaf ⟨((4615, 3802, 2686), (-2330,
    5161, -3302), (-4030, 1370, 4985)), 1, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0457 : BasePool := (.node gPool5p47_pool47_part_0455
    gPool5p47_pool47_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0458 : BasePool := (.node gPool5p47_pool47_part_0454
    gPool5p47_pool47_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0459 : BasePool := (.node gPool5p47_pool47_part_0451
    gPool5p47_pool47_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0460 : BasePool := (.leaf ⟨((-5095, -3430, -2290), (3590,
    -1897, -5146), (2030, -5254,
    3353)), 1, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0461 : BasePool := (.leaf ⟨((-905, 1654, -6278), (1030,
    6295, 1510), (6410, -778, -1129)),
    1, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0462 : BasePool := (.node gPool5p47_pool47_part_0460
    gPool5p47_pool47_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0463 : BasePool := (.leaf ⟨((-5255, 2710, 2830), (-3590,
    -1433, -5294), (-1570, -5794,
    2633)), 1, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0464 : BasePool := (.leaf ⟨((6295, 1738, -566), (-1210,
    2441, -5962), (-1370, 5830, 2665)),
    1, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0465 : BasePool := (.node gPool5p47_pool47_part_0463
    gPool5p47_pool47_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0466 : BasePool := (.node gPool5p47_pool47_part_0462
    gPool5p47_pool47_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0467 : BasePool := (.leaf ⟨((1625, -6274, -982), (-5570,
    -1895, 2890), (-3050,
    118, -5801)), 1, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0468 : BasePool := (.leaf ⟨((3911, -2302, -4730), (-3170,
    -5735, 170), (-4198, 2186,
    -4535)), 2, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0469 : BasePool := (.node gPool5p47_pool47_part_0467
    gPool5p47_pool47_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0470 : BasePool := (.leaf ⟨((1735, -1070, 6230), (302,
    -6439, -1190), (6314, 602,
    -1655)), 2, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0471 : BasePool := (.leaf ⟨((3689, 302, 5410), (-2510,
    -5705, 2030), (4802, -3214,
    -3095)), 2, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0472 : BasePool := (.node gPool5p47_pool47_part_0470
    gPool5p47_pool47_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0473 : BasePool := (.node gPool5p47_pool47_part_0469
    gPool5p47_pool47_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0474 : BasePool := (.node gPool5p47_pool47_part_0466
    gPool5p47_pool47_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0475 : BasePool := (.node gPool5p47_pool47_part_0459
    gPool5p47_pool47_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0476 : BasePool := (.leaf ⟨((5753, -3046, -770), (-2954,
    -4697, -3490), (1070, 3410, -5495)), 2, 1, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0477 : BasePool := (.leaf ⟨((-2759, 5938, -310), (-2350,
    -775, 6070), (5462, 2666, 2455)), 2, 1, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0478 : BasePool := (.node gPool5p47_pool47_part_0476
    gPool5p47_pool47_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0479 : BasePool := (.leaf ⟨((-6185, -2030, 770), (1246,
    -1415, 6278), (-1778, 6070, 1721)), 2, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0480 : BasePool := (.leaf ⟨((1415, -6070, -2030), (-2954,
    1225,
    -5722), (5678, 2150, -2471)), 2, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0481 : BasePool := (.node gPool5p47_pool47_part_0479
    gPool5p47_pool47_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0482 : BasePool := (.node gPool5p47_pool47_part_0478
    gPool5p47_pool47_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0483 : BasePool := (.leaf ⟨((-2951, 5530, -1918),
    (2282, 3065, 5326), (5390, 1730, -3305)), 2, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0484 : BasePool := (.leaf ⟨((5495, -3370, -1190), (3254,
    3815, 4222), (-1478, -4130, 4871)), 2, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0485 : BasePool := (.node gPool5p47_pool47_part_0483
    gPool5p47_pool47_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0486 : BasePool := (.leaf ⟨((-1415, 5770, -2770),
    (6074, 2105, 1282), (2018, -2290, -5801)), 2, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0487 : BasePool := (.leaf ⟨((167, -5770, 3106), (-6550,
    -55, 250), (-194, -3110, -5767)), 2, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0488 : BasePool := (.node gPool5p47_pool47_part_0486
    gPool5p47_pool47_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0489 : BasePool := (.node gPool5p47_pool47_part_0485
    gPool5p47_pool47_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0490 : BasePool := (.node gPool5p47_pool47_part_0482
    gPool5p47_pool47_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0491 : BasePool := (.leaf ⟨((-1225,
    1070, -6350), (3566, 5495, 238), (5362, -3410, -1609)), 2, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0492 : BasePool := (.leaf ⟨((3767, -4606,
    -2750), (-1694, 2167, -5950), (5090, 4130, 55)), 2, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0493 : BasePool := (.node gPool5p47_pool47_part_0491
    gPool5p47_pool47_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0494 : BasePool := (.leaf ⟨((4919, -442,
    -4310), (4250, -775, 4930), (-842, -6494, -295)), 2, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0495 : BasePool := (.leaf ⟨((-2345, 5110, -3370),
    (-2458, 2519, 5530), (5606, 3242, 1015)), 2, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0496 : BasePool := (.node gPool5p47_pool47_part_0494
    gPool5p47_pool47_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0497 : BasePool := (.node gPool5p47_pool47_part_0493
    gPool5p47_pool47_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0498 : BasePool := (.leaf ⟨((-4103,
    3754, 3470), (-3946, 503, -5210), (-3250, -5350, 1945)), 2, 4, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0499 : BasePool := (.leaf ⟨((2455, 1030,
    5990), (-310, 6473, -986), (-6070, 86, 2473)), 2, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0500 : BasePool := (.node gPool5p47_pool47_part_0498
    gPool5p47_pool47_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0501 : BasePool := (.leaf ⟨((5255, 3410,
    1930), (3890, -4153, -3254), (-470, 3754, -5353)), 2, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0502 : BasePool := (.leaf ⟨((-6055, -1450,
    2050), (70, -5447, -3646), (2510, -3346, 5047)), 2, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0503 : BasePool := (.node gPool5p47_pool47_part_0501
    gPool5p47_pool47_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0504 : BasePool := (.node gPool5p47_pool47_part_0500
    gPool5p47_pool47_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0505 : BasePool := (.node gPool5p47_pool47_part_0497
    gPool5p47_pool47_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0506 : BasePool := (.node gPool5p47_pool47_part_0490
    gPool5p47_pool47_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0507 : BasePool := (.node gPool5p47_pool47_part_0475
    gPool5p47_pool47_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0508 : BasePool := (.node gPool5p47_pool47_part_0444
    gPool5p47_pool47_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0509 : BasePool := (.node gPool5p47_pool47_part_0381
    gPool5p47_pool47_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p47_pool47_part_0510 : BasePool := (.node gPool5p47_pool47_part_0254
    gPool5p47_pool47_part_0509)

/-- Generated certificate root. -/
noncomputable def pool47 : BasePool := gPool5p47_pool47_part_0510

theorem pool47_ok : poolValid 19 23 dirs19 dirs23 pool47 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
