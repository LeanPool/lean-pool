/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p7 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool7` for the quad geo pool3p7 case. -/
noncomputable abbrev gPool3p7_pool7_part_0000 : BasePool := (.leaf ⟨((-1245, -3960, -6120), (6120,
    2805, -3060), (3960, -5580, 2805)), 0, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0001 : BasePool := (.leaf ⟨((-6001, 4250, 782), (170,
    -1105,
    7310), (4318, 5950, 799)), 1, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0002 : BasePool := (.node gPool3p7_pool7_part_0000
    gPool3p7_pool7_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0003 : BasePool := (.leaf ⟨((-2465, 2030, 6670), (-6902,
    -1711,
    -2030), (986, -6902, 2465)), 3, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0004 : BasePool := (.leaf ⟨((-435, 5220, 5220), (-7380,
    -435,
    -180),
    (180, -5220, 5235)), 0, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0005 : BasePool := (.node gPool3p7_pool7_part_0003
    gPool3p7_pool7_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0006 : BasePool := (.node gPool3p7_pool7_part_0002
    gPool3p7_pool7_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0007 : BasePool := (.leaf ⟨((5355, -4620, -2160), (3060,
    405,
    6720), (-4080, -5760, 2205)), 0, 0, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0008 : BasePool := (.leaf ⟨((-4607, -5474, 1870), (4930,
    -2465,
    4930), (-3026, 4318, 5185)), 1, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0009 : BasePool := (.node gPool3p7_pool7_part_0007
    gPool3p7_pool7_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0010 : BasePool := (.leaf ⟨((2975, 4250, 5270), (6154,
    -4097,
    -170), (2822, 4454, -5185)), 1, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0011 : BasePool := (.leaf ⟨((1615, -782, -7174), (1870,
    -7055,
    1190),
    (-6970, -2074, -1343)), 2, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0012 : BasePool := (.node gPool3p7_pool7_part_0010
    gPool3p7_pool7_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0013 : BasePool := (.node gPool3p7_pool7_part_0009
    gPool3p7_pool7_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0014 : BasePool := (.node gPool3p7_pool7_part_0006
    gPool3p7_pool7_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0015 : BasePool := (.leaf ⟨((1343, 2074, 6970),
    (1190, -7055, 1870), (7174, 782, -1615)), 4, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0016 : BasePool := (.leaf ⟨((833, -7106, 1870), (-1870,
    1615, 6970), (-7106, -1258, -1615)), 4, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0017 : BasePool := (.node gPool3p7_pool7_part_0015
    gPool3p7_pool7_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0018 : BasePool := (.leaf ⟨((-7055, 170, 2210),
    (-2210, -1105, -6970), (170, -7310, 1105)), 4, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0019 : BasePool := (.leaf ⟨((1247, -6554, -3190), (-754,
    3103, -6670), (7250, 1450, -145)), 3, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0020 : BasePool := (.node gPool3p7_pool7_part_0018
    gPool3p7_pool7_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0021 : BasePool := (.node gPool3p7_pool7_part_0017
    gPool3p7_pool7_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0022 : BasePool := (.leaf ⟨((-5355, -2400,
    4500), (0, -6525, -3480), (5100, -2520, 4725)), 0, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0023 : BasePool := (.leaf ⟨((-765, -7320, 720),
    (6120, -1035, -4020), (4080, 180, 6165)), 0, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0024 : BasePool := (.node gPool3p7_pool7_part_0022
    gPool3p7_pool7_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0025 : BasePool := (.leaf ⟨((-2975, 5270,
    -4250), (6698, 1615, -2686), (-986, -4930, -5423)), 3, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0026 : BasePool := (.leaf ⟨((2465, 6970, 170),
    (6902, -2465, 986), (986, -170, -7327)), 3, 2, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0027 : BasePool := (.node gPool3p7_pool7_part_0025
    gPool3p7_pool7_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0028 : BasePool := (.node gPool3p7_pool7_part_0024
    gPool3p7_pool7_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0029 : BasePool := (.node gPool3p7_pool7_part_0021
    gPool3p7_pool7_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0030 : BasePool := (.node gPool3p7_pool7_part_0014
    gPool3p7_pool7_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0031 : BasePool := (.leaf ⟨((3281, 1870, 6358), (1870,
    6545,
    -2890), (-6358, 2890, 2431)), 4, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0032 : BasePool := (.leaf ⟨((-4097, 170, 6154), (4454,
    5185,
    2822), (-4250, 5270, -2975)), 3, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0033 : BasePool := (.node gPool3p7_pool7_part_0031
    gPool3p7_pool7_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0034 : BasePool := (.leaf ⟨((-2465, -4930, -4930), (-5678,
    -1615, 4454), (-4046, 5270, -3247)), 4, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0035 : BasePool := (.leaf ⟨((1055, 2470, 6890), (-4030,
    -5615,
    2630), (6110, -4130, 545)), 3, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0036 : BasePool := (.node gPool3p7_pool7_part_0034
    gPool3p7_pool7_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0037 : BasePool := (.node gPool3p7_pool7_part_0033
    gPool3p7_pool7_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0038 : BasePool := (.leaf ⟨((3745, 1610, -6170), (-290,
    -7105,
    -2030), (-6370, 1270, -3535)), 3, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0039 : BasePool := (.leaf ⟨((-785, 5630, -4730), (2870,
    -4145,
    -5410), (-6770, -2410, -1745)), 3, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0040 : BasePool := (.node gPool3p7_pool7_part_0038
    gPool3p7_pool7_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0041 : BasePool := (.leaf ⟨((2975, 2650, 6230), (3230,
    5425,
    -3850), (-5950, 4270, 1025)), 3, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0042 : BasePool := (.leaf ⟨((-3295, 1090, -6530), (-5510,
    -4495, 2030), (-3670, 5770, 2815)), 4, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0043 : BasePool := (.node gPool3p7_pool7_part_0041
    gPool3p7_pool7_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0044 : BasePool := (.node gPool3p7_pool7_part_0040
    gPool3p7_pool7_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0045 : BasePool := (.node gPool3p7_pool7_part_0037
    gPool3p7_pool7_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0046 : BasePool := (.leaf ⟨((-4465, -3170, -4970), (-1930,
    -5105, 4990), (-5570, 4310,
    2255)), 4, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0047 : BasePool := (.leaf ⟨((3723, -6120, -1836), (6120,
    2805,
    3060), (-1836, -3060,
    6477)), 0, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0048 : BasePool := (.node gPool3p7_pool7_part_0046
    gPool3p7_pool7_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0049 : BasePool := (.leaf ⟨((-765, -7344, 408), (4080,
    -765,
    -6120), (6120, -408,
    4131)), 0, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0050 : BasePool := (.leaf ⟨((5355, -2160, -4620), (4080,
    -2205, 5760), (-3060, -6720,
    -405)), 0, 0, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0051 : BasePool := (.node gPool3p7_pool7_part_0049
    gPool3p7_pool7_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0052 : BasePool := (.node gPool3p7_pool7_part_0048
    gPool3p7_pool7_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0053 : BasePool := (.leaf ⟨((2975, -5270, -4250), (-2822,
    -5185, 4454),
    (-6154, -170, -4097)), 4, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0054 : BasePool := (.leaf ⟨((7055, 1870, -1190), (2210,
    -6239,
    3298), (-170,
    -3502, -6511)), 4, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0055 : BasePool := (.node gPool3p7_pool7_part_0053
    gPool3p7_pool7_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0056 : BasePool := (.leaf ⟨((-2975, -5270, -4250), (-5650,
    -625, 4730),
    (-3730, 5150, -3775)), 1, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0057 : BasePool := (.leaf ⟨((-895, -670, -7310), (5270,
    -5185,
    -170),
    (-5110, -5230, 1105)), 2, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0058 : BasePool := (.node gPool3p7_pool7_part_0056
    gPool3p7_pool7_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0059 : BasePool := (.node gPool3p7_pool7_part_0055
    gPool3p7_pool7_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0060 : BasePool := (.node gPool3p7_pool7_part_0052
    gPool3p7_pool7_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0061 : BasePool := (.node gPool3p7_pool7_part_0045
    gPool3p7_pool7_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0062 : BasePool := (.node gPool3p7_pool7_part_0030
    gPool3p7_pool7_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0063 : BasePool := (.leaf ⟨((1745,
    4730, 5410), (6770, 785, -2870), (-2410, 5630, -4145)), 2, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0064 : BasePool := (.leaf ⟨((385, -470,
    7370), (-3170, 6655, 590), (-6670, -3190, 145)), 2, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0065 : BasePool := (.node gPool3p7_pool7_part_0063
    gPool3p7_pool7_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0066 : BasePool := (.leaf ⟨((-2465, 4930,
    -4930), (-3130, -5455, -3890), (-6230, 790, 3905)), 2, 0, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0067 : BasePool := (.leaf ⟨((1615, 1870,
    -6970), (2330, -6895, -1310), (-6830, -1910, -2095)), 2, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0068 : BasePool := (.node gPool3p7_pool7_part_0066
    gPool3p7_pool7_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0069 : BasePool := (.node gPool3p7_pool7_part_0065
    gPool3p7_pool7_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0070 : BasePool := (.leaf ⟨((-1855, -350, -7150), (-2650,
    6895, 350), (6650, 2650, -1855)), 3, 0, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0071 : BasePool := (.leaf ⟨((7055, -890, 2030), (2210,
    2305,
    -6670), (170, 6970, 2465)), 3, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0072 : BasePool := (.node gPool3p7_pool7_part_0070
    gPool3p7_pool7_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0073 : BasePool := (.leaf ⟨((-2255, -6790, -1870), (1010,
    -2255, 6970), (-6970, 1870, 1615)), 4, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0074 : BasePool := (.leaf ⟨((-1105, 6370, -3590), (-6970,
    -2015, -1430), (-2210, 3170, 6305)), 4, 0, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0075 : BasePool := (.node gPool3p7_pool7_part_0073
    gPool3p7_pool7_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0076 : BasePool := (.node gPool3p7_pool7_part_0072
    gPool3p7_pool7_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0077 : BasePool := (.node gPool3p7_pool7_part_0069
    gPool3p7_pool7_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0078 : BasePool := (.leaf ⟨((-3837, 1584, 6120), (5040,
    -3555,
    4080), (3816, 6288, 765)), 0, 1, 4,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0079 : BasePool := (.leaf ⟨((-5661, 4752, 240), (-2448,
    -2589,
    -6480), (-4080, -5040, 3555)), 0, 1, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0080 : BasePool := (.node gPool3p7_pool7_part_0078
    gPool3p7_pool7_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0081 : BasePool := (.leaf ⟨((51, 468, 7380), (-6732, -3051,
    240), (3060, -6720, 405)), 0, 1, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0082 : BasePool := (.leaf ⟨((-1035, 7320, -180), (6888,
    1035,
    2484), (2484, 180, -6963)), 0, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0083 : BasePool := (.node gPool3p7_pool7_part_0081
    gPool3p7_pool7_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0084 : BasePool := (.node gPool3p7_pool7_part_0080
    gPool3p7_pool7_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0085 : BasePool := (.leaf ⟨((-1245, 6120, 3960), (7272,
    765,
    1104), (504, 4080, -6147)), 0, 3, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0086 : BasePool := (.leaf ⟨((1245, -6984, -2088), (-6840,
    -387, -2784), (2520, 2400, -6525)), 0, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0087 : BasePool := (.node gPool3p7_pool7_part_0085
    gPool3p7_pool7_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0088 : BasePool := (.leaf ⟨((7125, 0, -1980), (0, 7395, 0),
    (1980, 0, 7125)), 0, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0089 : BasePool := (.leaf ⟨((4725,
    -2520, -5100), (3480, 6525, 0), (4500, -2400, 5355)), 0, 0, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0090 : BasePool := (.node gPool3p7_pool7_part_0088
    gPool3p7_pool7_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0091 : BasePool := (.node gPool3p7_pool7_part_0087
    gPool3p7_pool7_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0092 : BasePool := (.node gPool3p7_pool7_part_0084
    gPool3p7_pool7_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0093 : BasePool := (.node gPool3p7_pool7_part_0077
    gPool3p7_pool7_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0094 : BasePool := (.leaf ⟨((-6545, 3434, 238), (1190,
    2737,
    -6766), (-3230, -5950, -2975)), 3, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0095 : BasePool := (.leaf ⟨((1855, 2650, -6650), (-350,
    6895,
    2650), (7150, -350, 1855)), 1, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0096 : BasePool := (.node gPool3p7_pool7_part_0094
    gPool3p7_pool7_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0097 : BasePool := (.leaf ⟨((-4465, 3170, 4970), (1930,
    -5105,
    4990), (5570, 4310, 2255)), 1, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0098 : BasePool := (.leaf ⟨((5345, -70, -5110), (-2030,
    -6815,
    -2030), (-4690, 2870, -4945)), 1, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0099 : BasePool := (.node gPool3p7_pool7_part_0097
    gPool3p7_pool7_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0100 : BasePool := (.node gPool3p7_pool7_part_0096
    gPool3p7_pool7_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0101 : BasePool := (.leaf ⟨((6335, -3430, -1670), (-3230,
    -6545, 1190), (-2030, -290, -7105)), 2, 0, 7,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0102 : BasePool := (.leaf ⟨((-3425, -230, -6550), (-3950,
    -5825, 2270), (-5230, 4550, 2575)), 2, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0103 : BasePool := (.node gPool3p7_pool7_part_0101
    gPool3p7_pool7_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0104 : BasePool := (.leaf ⟨((-2465, -2030, -6670), (-6970,
    545, 2410), (-170, 7090, -2095)), 2, 0, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0105 : BasePool := (.leaf ⟨((-4705, 1870, 5390), (-4730,
    -5185, -2330), (3190, -4930, 4495)), 3, 0, 2,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0106 : BasePool := (.node gPool3p7_pool7_part_0104
    gPool3p7_pool7_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0107 : BasePool := (.node gPool3p7_pool7_part_0103
    gPool3p7_pool7_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0108 : BasePool := (.node gPool3p7_pool7_part_0100
    gPool3p7_pool7_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0109 : BasePool := (.leaf ⟨((5615, -4130, -2470), (2630,
    -545,
    6890), (-4030, -6110,
    1055)), 3, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0110 : BasePool := (.leaf ⟨((5185, -4570, -2630), (-1870,
    1855, -6910), (4930, 5510,
    145)), 3, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0111 : BasePool := (.node gPool3p7_pool7_part_0109
    gPool3p7_pool7_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0112 : BasePool := (.leaf ⟨((895, 6830, 2690), (-3430,
    2785,
    -5930), (-6490, -530,
    3505)), 4, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0113 : BasePool := (.leaf ⟨((-545, 2630, 6890), (-4130,
    5615,
    -2470), (-6110, -4030,
    1055)), 4, 0, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0114 : BasePool := (.node gPool3p7_pool7_part_0112
    gPool3p7_pool7_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0115 : BasePool := (.node gPool3p7_pool7_part_0111
    gPool3p7_pool7_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0116 : BasePool := (.leaf ⟨((1265, 6070, 4030), (4370,
    -3905,
    4510), (5830,
    1610, -4255)), 4, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0117 : BasePool := (.leaf ⟨((-2465, -4930, -4930), (-6230,
    3905, -790), (3130, 3890,
    -5455)), 4, 0, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0118 : BasePool := (.node gPool3p7_pool7_part_0116
    gPool3p7_pool7_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0119 : BasePool := (.leaf ⟨((7245, 1260, 780), (396, -5397,
    5040), (1428, -4896,
    -5355)), 0, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0120 : BasePool := (.leaf ⟨((-2325, -2700, -6480), (3564,
    5427, -3540), (6048, -4236,
    -405)), 0, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0121 : BasePool := (.node gPool3p7_pool7_part_0119
    gPool3p7_pool7_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0122 : BasePool := (.node gPool3p7_pool7_part_0118
    gPool3p7_pool7_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0123 : BasePool := (.node gPool3p7_pool7_part_0115
    gPool3p7_pool7_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0124 : BasePool := (.node gPool3p7_pool7_part_0108
    gPool3p7_pool7_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0125 : BasePool := (.node gPool3p7_pool7_part_0093
    gPool3p7_pool7_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0126 : BasePool := (.node gPool3p7_pool7_part_0062
    gPool3p7_pool7_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0127 : BasePool := (.leaf ⟨((1035, -7320,
    -180), (456, -117, 7380), (-7308, -1044, 435)), 0, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0128 : BasePool := (.leaf ⟨((-4779, 5328, 1860),
    (-5472, -4971, 180), (1380, -1260, 7155)), 0, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0129 : BasePool := (.node gPool3p7_pool7_part_0127
    gPool3p7_pool7_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0130 : BasePool := (.leaf ⟨((-3915, 1080, 6180),
    (6264, 1077, 3780), (-348, 7236, -1485)), 0, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0131 : BasePool := (.leaf ⟨((-3915, -5220, -3480),
    (-5724, 1293, 4500), (-2568, 5076, -4725)), 0, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0132 : BasePool := (.node gPool3p7_pool7_part_0130
    gPool3p7_pool7_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0133 : BasePool := (.node gPool3p7_pool7_part_0129
    gPool3p7_pool7_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0134 : BasePool := (.leaf ⟨((-765,
    6480, -3480), (7344, 867, 0), (408, -3456, -6525)), 0, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0135 : BasePool := (.leaf ⟨((-3789, 180, 6348),
    (-2700, 6645, -1800), (-5748, -3240, -3339)), 0, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0136 : BasePool := (.node gPool3p7_pool7_part_0134
    gPool3p7_pool7_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0137 : BasePool := (.leaf ⟨((3573, -2520,
    5964), (-4536, -5835, 252), (4620, -3780, -4365)), 0, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0138 : BasePool := (.leaf ⟨((-1995, 1980, 6840),
    (6012, 4275, 516), (-3816, 5700, -2763)), 0, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0139 : BasePool := (.node gPool3p7_pool7_part_0137
    gPool3p7_pool7_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0140 : BasePool := (.node gPool3p7_pool7_part_0136
    gPool3p7_pool7_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0141 : BasePool := (.node gPool3p7_pool7_part_0133
    gPool3p7_pool7_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0142 : BasePool := (.leaf ⟨((693, -6840, 2724), (1224,
    2805,
    6732), (-7260, -180, 1395)), 0, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0143 : BasePool := (.leaf ⟨((7293,
    0, 1224), (576, -6525, -3432), (1080, 3480, -6435)), 0, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0144 : BasePool := (.node gPool3p7_pool7_part_0142
    gPool3p7_pool7_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0145 : BasePool := (.leaf ⟨((3213,
    -3780, 5484), (-4284, -5835, -1512), (5100, -2520, -4725)), 0, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0146 : BasePool := (.leaf ⟨((-1035,
    -7320, 180), (-6888, 1035, 2484), (-2484, 180, -6963)), 0, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0147 : BasePool := (.node gPool3p7_pool7_part_0145
    gPool3p7_pool7_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0148 : BasePool := (.node gPool3p7_pool7_part_0144
    gPool3p7_pool7_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0149 : BasePool := (.leaf ⟨((-5661, -240, -4752), (4080,
    3555,
    -5040), (2448, -6480, -2589)), 0, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0150 : BasePool := (.leaf ⟨((-405, 6048, -4236), (-6480,
    -2325, -2700), (-3540, 3564, 5427)), 0, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0151 : BasePool := (.node gPool3p7_pool7_part_0149
    gPool3p7_pool7_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0152 : BasePool := (.leaf ⟨((405, 7152, -1836), (-6720,
    -405,
    -3060), (-3060, 1836, 6477)), 0, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0153 : BasePool := (.leaf ⟨((6645, -1080, -3060), (1800,
    7029,
    1428), (2700, -2028, 6579)), 0, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0154 : BasePool := (.node gPool3p7_pool7_part_0152
    gPool3p7_pool7_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0155 : BasePool := (.node gPool3p7_pool7_part_0151
    gPool3p7_pool7_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0156 : BasePool := (.node gPool3p7_pool7_part_0148
    gPool3p7_pool7_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0157 : BasePool := (.node gPool3p7_pool7_part_0141
    gPool3p7_pool7_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0158 : BasePool := (.leaf ⟨((405, 240, 7380), (6720, 3051,
    -468), (-3060, 6732, -51)), 0, 6,
    8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0159 : BasePool := (.leaf ⟨((2805, -6732, -1224), (-5580,
    -1485, -4620), (3960, 2676, -5643)), 0, 6, 10,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0160 : BasePool := (.node gPool3p7_pool7_part_0158
    gPool3p7_pool7_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0161 : BasePool := (.leaf ⟨((5355, 0, -5100), (5040, 1131,
    5292), (780, -7308, 819)), 0, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0162 : BasePool := (.leaf ⟨((1995, 6660, 2520), (1980,
    1995,
    -6840), (-6840, 2520, -1245)), 0, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0163 : BasePool := (.node gPool3p7_pool7_part_0161
    gPool3p7_pool7_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0164 : BasePool := (.node gPool3p7_pool7_part_0160
    gPool3p7_pool7_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0165 : BasePool := (.leaf ⟨((2975, 6562, -1666), (3230,
    -2975,
    -5950), (-5950, 1666, -4063)), 3, 6,
    0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0166 : BasePool := (.leaf ⟨((6655, -1430, -2890), (-2270,
    -6785, -1870), (-2290, 2570, -6545)), 2, 0, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0167 : BasePool := (.node gPool3p7_pool7_part_0165
    gPool3p7_pool7_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0168 : BasePool := (.leaf ⟨((145, -4930, -5510), (2630,
    5185,
    -4570), (6910, -1870, 1855)), 3, 0, 2,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0169 : BasePool := (.leaf ⟨((4625, 2350, 5270), (5770,
    -1825,
    -4250), (-50, 6770, -2975)), 3, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0170 : BasePool := (.node gPool3p7_pool7_part_0168
    gPool3p7_pool7_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0171 : BasePool := (.node gPool3p7_pool7_part_0167
    gPool3p7_pool7_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0172 : BasePool := (.node gPool3p7_pool7_part_0164
    gPool3p7_pool7_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0173 : BasePool := (.leaf ⟨((-1135, -5930, -4270), (5570,
    2095, -4390), (4730, -3890,
    4145)), 3, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0174 : BasePool := (.leaf ⟨((-145, 6670, -3190), (-230,
    3185,
    6670), (7390, 230, 145)), 3,
    0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0175 : BasePool := (.node gPool3p7_pool7_part_0173
    gPool3p7_pool7_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0176 : BasePool := (.leaf ⟨((895, 2690, -6830), (-6490,
    3505,
    530), (3430, 5930, 2785)), 3, 0,
    8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0177 : BasePool := (.leaf ⟨((-2465, -6670, -2030), (170,
    2095,
    -7090), (6970, -2410, -545)), 3, 0, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0178 : BasePool := (.node gPool3p7_pool7_part_0176
    gPool3p7_pool7_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0179 : BasePool := (.node gPool3p7_pool7_part_0175
    gPool3p7_pool7_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0180 : BasePool := (.leaf ⟨((-7055, 2210, 170), (890, 2305,
    6970), (2030, 6670, -2465)), 4,
    0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0181 : BasePool := (.leaf ⟨((4495, -4930, -3190), (-5270,
    -1615, -4930), (2590, 5270, -4495)), 4, 0,
    2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0182 : BasePool := (.node gPool3p7_pool7_part_0180
    gPool3p7_pool7_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0183 : BasePool := (.leaf ⟨((6655, -2890, 1430), (-2290,
    -6545, -2570), (2270, 1870, -6785)), 4,
    0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0184 : BasePool := (.leaf ⟨((-3775, -4730, -4250), (-5150,
    -625, 5270), (-3730, 5650, -2975)), 4, 0,
    4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0185 : BasePool := (.node gPool3p7_pool7_part_0183
    gPool3p7_pool7_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0186 : BasePool := (.node gPool3p7_pool7_part_0182
    gPool3p7_pool7_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0187 : BasePool := (.node gPool3p7_pool7_part_0179
    gPool3p7_pool7_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0188 : BasePool := (.node gPool3p7_pool7_part_0172
    gPool3p7_pool7_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0189 : BasePool := (.node gPool3p7_pool7_part_0157
    gPool3p7_pool7_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0190 : BasePool := (.leaf ⟨((6545, -3230, -1190), (-3430,
    -6335,
    -1670), (-290, 2030, -7105)), 4, 0, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0191 : BasePool := (.leaf ⟨((6545, -3230, -1190), (1670,
    5215,
    -4970), (3010, 4130, 5345)), 4, 0, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0192 : BasePool := (.node gPool3p7_pool7_part_0190
    gPool3p7_pool7_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0193 : BasePool := (.leaf ⟨((7055, -1190, 1870), (2210,
    4255,
    -5630), (-170, 5930, 4415)), 4, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0194 : BasePool := (.leaf ⟨((2205, -5760, 4080), (2304,
    -3453,
    -6120), (6672, 3096, 765)), 0, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0195 : BasePool := (.node gPool3p7_pool7_part_0193
    gPool3p7_pool7_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0196 : BasePool := (.node gPool3p7_pool7_part_0192
    gPool3p7_pool7_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0197 : BasePool := (.leaf ⟨((-405, -240, -7380), (1056,
    -7317, 180), (-7308, -1044, 435)), 0, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0198 : BasePool := (.leaf ⟨((-867, -3456, 6480), (0, -6525,
    -3480), (7344, -408, 765)), 0, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0199 : BasePool := (.node gPool3p7_pool7_part_0197
    gPool3p7_pool7_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0200 : BasePool := (.leaf ⟨((-765, -720, -7320), (-7344,
    483,
    720), (408, 7344, -765)), 0, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0201 : BasePool := (.leaf ⟨((2325, 7020, 0), (-4212, 1395,
    -5916),
    (-5616, 1860, 4437)), 0, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0202 : BasePool := (.node gPool3p7_pool7_part_0200
    gPool3p7_pool7_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0203 : BasePool := (.node gPool3p7_pool7_part_0199
    gPool3p7_pool7_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0204 : BasePool := (.node gPool3p7_pool7_part_0196
    gPool3p7_pool7_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0205 : BasePool := (.leaf ⟨((-1827, -3480, 6264),
    (-6936, -765, -2448), (1800, -6480, -3075)), 0, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0206 : BasePool := (.leaf ⟨((765, -6120, -4080),
    (4968, -2595, 4824), (-5424, -3240, 3843)), 0, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0207 : BasePool := (.node gPool3p7_pool7_part_0205
    gPool3p7_pool7_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0208 : BasePool := (.leaf ⟨((765, -6120,
    -4080), (-7272, -1245, 504), (-1104, 3960, -6147)), 0, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0209 : BasePool := (.leaf ⟨((3339, 780, 6552),
    (-780, -7245, 1260), (6552, -1260, -3189)), 0, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0210 : BasePool := (.node gPool3p7_pool7_part_0208
    gPool3p7_pool7_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0211 : BasePool := (.node gPool3p7_pool7_part_0207
    gPool3p7_pool7_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0212 : BasePool := (.leaf ⟨((-1827,
    3480, 6264), (2136, 6435, -2952), (-6840, 1080, -2595)), 0, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0213 : BasePool := (.leaf ⟨((3723, -1260,
    6264), (-1836, -7155, -348), (6120, -1380, -3915)), 0, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0214 : BasePool := (.node gPool3p7_pool7_part_0212
    gPool3p7_pool7_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0215 : BasePool := (.leaf ⟨((-765,
    7320, -720), (-408, -765, -7344), (-7344, -720, 483)), 0, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0216 : BasePool := (.leaf ⟨((-867, 0,
    -7344), (-3456, -6525, 408), (-6480, 3480, 765)), 0, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0217 : BasePool := (.node gPool3p7_pool7_part_0215
    gPool3p7_pool7_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0218 : BasePool := (.node gPool3p7_pool7_part_0214
    gPool3p7_pool7_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0219 : BasePool := (.node gPool3p7_pool7_part_0211
    gPool3p7_pool7_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0220 : BasePool := (.node gPool3p7_pool7_part_0204
    gPool3p7_pool7_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0221 : BasePool := (.leaf ⟨((7245, -780, -1260), (1428,
    5355,
    4896), (396, -5040, 5397)), 0, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0222 : BasePool := (.leaf ⟨((-477, -7320, 936), (6936,
    -765,
    -2448), (2520, 720, 6915)), 0, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0223 : BasePool := (.node gPool3p7_pool7_part_0221
    gPool3p7_pool7_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0224 : BasePool := (.leaf ⟨((-3555, -6480, 240), (5328,
    -3075,
    -4104), (3696, -1800, 6147)), 0, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0225 : BasePool := (.leaf ⟨((51, 6732, -3060), (5868,
    -1899,
    -4080), (-4500, -2400, -5355)), 0, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0226 : BasePool := (.node gPool3p7_pool7_part_0224
    gPool3p7_pool7_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0227 : BasePool := (.node gPool3p7_pool7_part_0223
    gPool3p7_pool7_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0228 : BasePool := (.leaf ⟨((-1293, 5724, 4500), (5220,
    3915,
    -3480), (-5076, 2568, -4725)), 0, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0229 : BasePool := (.leaf ⟨((-765, 720, 7320), (7344, 483,
    720), (-408, 7344, -765)), 0, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0230 : BasePool := (.node gPool3p7_pool7_part_0228
    gPool3p7_pool7_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0231 : BasePool := (.leaf ⟨((-1395, 2724, 6732), (-7260,
    -693,
    -1224), (180, -6840, 2805)), 0, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0232 : BasePool := (.leaf ⟨((-4365, 252, -5964), (-3780,
    -5835, 2520), (-4620, 4536, 3573)), 0, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0233 : BasePool := (.node gPool3p7_pool7_part_0231
    gPool3p7_pool7_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0234 : BasePool := (.node gPool3p7_pool7_part_0230
    gPool3p7_pool7_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0235 : BasePool := (.node gPool3p7_pool7_part_0227
    gPool3p7_pool7_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0236 : BasePool := (.leaf ⟨((-765, -6936, 2448), (7320,
    -477,
    936), (-720, 2520, 6915)), 0, 6, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0237 : BasePool := (.leaf ⟨((-3915, -6264, -348), (1080,
    -1077, 7236), (-6180, 3780, 1485)), 0, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0238 : BasePool := (.node gPool3p7_pool7_part_0236
    gPool3p7_pool7_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0239 : BasePool := (.leaf ⟨((2805, -6120, 3060), (-3960,
    -4149, -4668), (5580, 132, -4851)), 0, 6, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0240 : BasePool := (.leaf ⟨((-1485, -348, -7236), (6180,
    -3915, -1080), (-3780, -6264, 1077)), 0, 6, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0241 : BasePool := (.node gPool3p7_pool7_part_0239
    gPool3p7_pool7_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0242 : BasePool := (.node gPool3p7_pool7_part_0238
    gPool3p7_pool7_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0243 : BasePool := (.leaf ⟨((6645, -2700, -1800), (-3060,
    -6579, -1428), (-1080, 2028,
    -7029)), 0, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0244 : BasePool := (.leaf ⟨((-1601, 1882, 6970), (5930,
    4415,
    170), (-4118, 5626,
    -2465)), 1, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0245 : BasePool := (.node gPool3p7_pool7_part_0243
    gPool3p7_pool7_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0246 : BasePool := (.leaf ⟨((-175, 6650, 3230), (7258, 769,
    -1190), (-1406, 3142,
    -6545)), 1, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0247 : BasePool := (.leaf ⟨((-7183, -1294, 1190), (-1694,
    6433, -3230), (-470, -3410,
    -6545)), 1, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0248 : BasePool := (.node gPool3p7_pool7_part_0246
    gPool3p7_pool7_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0249 : BasePool := (.node gPool3p7_pool7_part_0245
    gPool3p7_pool7_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0250 : BasePool := (.node gPool3p7_pool7_part_0242
    gPool3p7_pool7_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0251 : BasePool := (.node gPool3p7_pool7_part_0235
    gPool3p7_pool7_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0252 : BasePool := (.node gPool3p7_pool7_part_0220
    gPool3p7_pool7_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0253 : BasePool := (.node gPool3p7_pool7_part_0189
    gPool3p7_pool7_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0254 : BasePool := (.node gPool3p7_pool7_part_0126
    gPool3p7_pool7_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0255 : BasePool := (.leaf ⟨((6545,
    -2890, -1870), (-2422, -6721, 1910), (-2446, -1078, -6895)), 1, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0256 : BasePool := (.leaf ⟨((-4607,
    -3026, 4930), (926, -6607, -3190), (5710, -1370, 4495)), 1, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0257 : BasePool := (.node gPool3p7_pool7_part_0255
    gPool3p7_pool7_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0258 : BasePool := (.leaf ⟨((1265,
    -5830, 4370), (2438, -3841, -5830), (6866, 2438, 1265)), 1, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0259 : BasePool := (.leaf ⟨((-1217, 7294,
    -50), (-7006, -1183, -2050), (-2030, -290, 7105)), 1, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0260 : BasePool := (.node gPool3p7_pool7_part_0258
    gPool3p7_pool7_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0261 : BasePool := (.node gPool3p7_pool7_part_0257
    gPool3p7_pool7_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0262 : BasePool := (.leaf ⟨((929,
    -4390, -5878), (7078, 2095, -446), (1930, -5570, 4465)), 1, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0263 : BasePool := (.leaf ⟨((-6655, 470,
    -3190), (-2374, -5665, 4118), (-2182, 4730, 5249)), 1, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0264 : BasePool := (.node gPool3p7_pool7_part_0262
    gPool3p7_pool7_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0265 : BasePool := (.leaf ⟨((7295, -670,
    1010), (926, -895, -7282), (782, 7310, -799)), 1, 2, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0266 : BasePool := (.leaf ⟨((65, 6530, 3470),
    (-2206, -3295, 6242), (7058, -1090, 1919)), 1, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0267 : BasePool := (.node gPool3p7_pool7_part_0265
    gPool3p7_pool7_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0268 : BasePool := (.node gPool3p7_pool7_part_0264
    gPool3p7_pool7_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0269 : BasePool := (.node gPool3p7_pool7_part_0261
    gPool3p7_pool7_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0270 : BasePool := (.leaf ⟨((1727, -4090, -5914), (7190,
    1055,
    1370), (86, -6070, 4223)), 1, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0271 : BasePool := (.leaf ⟨((545,
    4130, 6110), (-3934, 5345, -3262), (-6238, -3010, 2591)), 1, 2, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0272 : BasePool := (.node gPool3p7_pool7_part_0270
    gPool3p7_pool7_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0273 : BasePool := (.leaf ⟨((2095, 5230, -4790), (3746,
    3425,
    5378), (6022, -3950, -1679)), 1, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0274 : BasePool := (.leaf ⟨((1105, -170, -7310), (4954,
    5455,
    622), (5378, -4990, 929)), 1, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0275 : BasePool := (.node gPool3p7_pool7_part_0273
    gPool3p7_pool7_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0276 : BasePool := (.node gPool3p7_pool7_part_0272
    gPool3p7_pool7_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0277 : BasePool := (.leaf ⟨((1393, -6110, -3926), (7150,
    1855,
    -350), (1274, -3730, 6257)), 1, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0278 : BasePool := (.leaf ⟨((4321, -2378, -5510), (5930,
    2735,
    3470), (922, -6446, 3505)), 1, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0279 : BasePool := (.node gPool3p7_pool7_part_0277
    gPool3p7_pool7_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0280 : BasePool := (.leaf ⟨((-5665, 470, 4730), (-4618,
    1199,
    -5650), (-1126, -7282, -625)), 1, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0281 : BasePool := (.leaf ⟨((3535, -2030, -6170), (-5858,
    -4031, -2030), (-2806, 5858, -3535)), 1, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0282 : BasePool := (.node gPool3p7_pool7_part_0280
    gPool3p7_pool7_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0283 : BasePool := (.node gPool3p7_pool7_part_0279
    gPool3p7_pool7_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0284 : BasePool := (.node gPool3p7_pool7_part_0276
    gPool3p7_pool7_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0285 : BasePool := (.node gPool3p7_pool7_part_0269
    gPool3p7_pool7_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0286 : BasePool := (.leaf ⟨((145, 6670, 3190), (-3950,
    2767,
    -5606), (-6250, -1594, 3617)),
    1, 6, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0287 : BasePool := (.leaf ⟨((-6895, 2330, 1310), (-2650,
    -6433, -2506), (350, -2806, 6833)), 1, 6,
    8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0288 : BasePool := (.node gPool3p7_pool7_part_0286
    gPool3p7_pool7_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0289 : BasePool := (.leaf ⟨((-6895, -2650, 350), (2330,
    -6433,
    -2806), (1310, -2506, 6833)), 1,
    6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0290 : BasePool := (.leaf ⟨((-1105, -5746, -4522), (-5230,
    -2575, 4550), (-5110, 3878, -3679)), 1, 6,
    10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0291 : BasePool := (.node gPool3p7_pool7_part_0289
    gPool3p7_pool7_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0292 : BasePool := (.node gPool3p7_pool7_part_0288
    gPool3p7_pool7_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0293 : BasePool := (.leaf ⟨((1055, 1370, 7190), (-6070,
    4223,
    86), (-4090, -5914,
    1727)), 1, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0294 : BasePool := (.leaf ⟨((-5759, 2938, 3590), (-2570,
    -6785, 1430), (3862, -134,
    6305)), 2, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0295 : BasePool := (.node gPool3p7_pool7_part_0293
    gPool3p7_pool7_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0296 : BasePool := (.leaf ⟨((-2975, -4250, 5270), (2282,
    -6049, -3590), (6374, 182,
    3745)), 2, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0297 : BasePool := (.leaf ⟨((-2975, -6650, -1270), (-2822,
    2479, -6370), (6154, -2078,
    -3535)), 2, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0298 : BasePool := (.node gPool3p7_pool7_part_0296
    gPool3p7_pool7_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0299 : BasePool := (.node gPool3p7_pool7_part_0295
    gPool3p7_pool7_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0300 : BasePool := (.node gPool3p7_pool7_part_0292
    gPool3p7_pool7_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0301 : BasePool := (.leaf ⟨((-335, -6230, -3970), (-6986,
    -1025,
    2198), (-2402, 3850, -5839)), 2, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0302 : BasePool := (.leaf ⟨((3425, -5230, -3950), (3746,
    -2095,
    6022), (-5378, -4790, 1679)), 2, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0303 : BasePool := (.node gPool3p7_pool7_part_0301
    gPool3p7_pool7_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0304 : BasePool := (.leaf ⟨((4705, -5390, -1870), (-5698,
    -4561, -1190), (-286, 2198, -7055)), 2, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0305 : BasePool := (.leaf ⟨((5375, 362, -5066), (-1850,
    7009,
    -1462), (4730, 2330, 5185)), 2, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0306 : BasePool := (.node gPool3p7_pool7_part_0304
    gPool3p7_pool7_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0307 : BasePool := (.node gPool3p7_pool7_part_0303
    gPool3p7_pool7_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0308 : BasePool := (.leaf ⟨((1855, 7150, 350), (-6110,
    1393, 3926), (3730, -1274, 6257)), 2, 6, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0309 : BasePool := (.leaf ⟨((-4625, 2806, 5042), (5770,
    2305,
    4010), (-50, 6442, -3631)), 2, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0310 : BasePool := (.node gPool3p7_pool7_part_0308
    gPool3p7_pool7_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0311 : BasePool := (.leaf ⟨((-145, 638, 7366), (-2290,
    -7009,
    562), (7030, -2270, 335)), 2, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0312 : BasePool := (.leaf ⟨((4415, -5630, -1870), (-3422,
    -4321, 4930),
    (-4846, -2078, -5185)), 3, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0313 : BasePool := (.node gPool3p7_pool7_part_0311
    gPool3p7_pool7_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0314 : BasePool := (.node gPool3p7_pool7_part_0310
    gPool3p7_pool7_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0315 : BasePool := (.node gPool3p7_pool7_part_0307
    gPool3p7_pool7_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0316 : BasePool := (.node gPool3p7_pool7_part_0300
    gPool3p7_pool7_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0317 : BasePool := (.node gPool3p7_pool7_part_0285
    gPool3p7_pool7_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0318 : BasePool := (.leaf ⟨((-2095,
    7090, 170), (-6782, -1951, -2210), (-2074, -782, 7055)), 3, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0319 : BasePool := (.leaf ⟨((4433, 5794,
    -1210), (4706, -4367, -3670), (-3590, 1430, -6305)), 3, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0320 : BasePool := (.node gPool3p7_pool7_part_0318
    gPool3p7_pool7_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0321 : BasePool := (.leaf ⟨((881,
    -6770, -2842), (7342, 785, 406), (-70, -2870, 6815)), 3, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0322 : BasePool := (.leaf ⟨((-1919, 6242,
    -3470), (1090, -3295, -6530), (-7058, -2206, -65)), 3, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0323 : BasePool := (.node gPool3p7_pool7_part_0321
    gPool3p7_pool7_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0324 : BasePool := (.node gPool3p7_pool7_part_0320
    gPool3p7_pool7_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0325 : BasePool := (.leaf ⟨((7105, -2050, -50), (2030,
    7057,
    -874), (290, 826, 7343)), 3, 5, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0326 : BasePool := (.leaf ⟨((3295,
    4790, 4570), (3670, 2927, -5714), (-5510, 4814, -1073)), 3, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0327 : BasePool := (.node gPool3p7_pool7_part_0325
    gPool3p7_pool7_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0328 : BasePool := (.leaf ⟨((6655, -2290, -2270), (590,
    5983,
    -4306), (3170, 3694, 5567)), 3, 5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0329 : BasePool := (.leaf ⟨((1615, -7174, -782), (5270,
    625,
    5150), (-4930, -1682, 5249)), 3, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0330 : BasePool := (.node gPool3p7_pool7_part_0328
    gPool3p7_pool7_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0331 : BasePool := (.node gPool3p7_pool7_part_0327
    gPool3p7_pool7_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0332 : BasePool := (.node gPool3p7_pool7_part_0324
    gPool3p7_pool7_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0333 : BasePool := (.leaf ⟨((-895, 1150, 7250), (-7310,
    527,
    -986), (-670, -7286, 1073)), 3, 6, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0334 : BasePool := (.leaf ⟨((-5665, 1126, -4618), (-4730,
    -625, 5650), (470, 7282, 1199)), 3, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0335 : BasePool := (.node gPool3p7_pool7_part_0333
    gPool3p7_pool7_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0336 : BasePool := (.leaf ⟨((1745, 3970, 5990), (5410,
    -4783,
    1594), (4730, 4006, -4033)), 3, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0337 : BasePool := (.leaf ⟨((-4415, 5930, 170), (1882,
    1601,
    -6970), (-5626, -4118, -2465)), 4, 1, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0338 : BasePool := (.node gPool3p7_pool7_part_0336
    gPool3p7_pool7_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0339 : BasePool := (.node gPool3p7_pool7_part_0335
    gPool3p7_pool7_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0340 : BasePool := (.leaf ⟨((-6415, 1330, 3430), (-3122,
    1679,
    -6490), (-1946, -7078, -895)), 4, 1,
    7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0341 : BasePool := (.leaf ⟨((4321, 2378, 5510), (-5930,
    2735,
    3470), (-922, -6446, 3505)), 4, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0342 : BasePool := (.node gPool3p7_pool7_part_0340
    gPool3p7_pool7_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0343 : BasePool := (.leaf ⟨((-2975, 50, 6770), (6562, 1841,
    2870), (-1666, 7162, -785)), 4, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0344 : BasePool := (.leaf ⟨((7057, 2030, -874), (-2050,
    7105,
    -50), (826, 290, 7343)), 4, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0345 : BasePool := (.node gPool3p7_pool7_part_0343
    gPool3p7_pool7_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0346 : BasePool := (.node gPool3p7_pool7_part_0342
    gPool3p7_pool7_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0347 : BasePool := (.node gPool3p7_pool7_part_0339
    gPool3p7_pool7_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0348 : BasePool := (.node gPool3p7_pool7_part_0332
    gPool3p7_pool7_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0349 : BasePool := (.leaf ⟨((4321, 5510, 2378), (922,
    -3505,
    6446), (5930, -3470, -2735)),
    4, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0350 : BasePool := (.leaf ⟨((-6415, 3430, 1330), (-1946,
    -895,
    -7078), (-3122, -6490, 1679)), 4, 2,
    6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0351 : BasePool := (.node gPool3p7_pool7_part_0349
    gPool3p7_pool7_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0352 : BasePool := (.leaf ⟨((335, 7030, -2270), (-7366,
    145,
    -638), (-562, 2290, 7009)), 4, 2, 7,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0353 : BasePool := (.leaf ⟨((-4369, -2210, 5542), (5458,
    -4255, 2606), (2410, 5630, 4145)), 4, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0354 : BasePool := (.node gPool3p7_pool7_part_0352
    gPool3p7_pool7_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0355 : BasePool := (.node gPool3p7_pool7_part_0351
    gPool3p7_pool7_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0356 : BasePool := (.leaf ⟨((-1679, -1330, -7078), (-3122,
    -6415, 1946), (-6490, 3430, 895)), 4, 3,
    14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0357 : BasePool := (.leaf ⟨((-2431, 3670, -5942), (5542,
    -2815, -4006), (-4250, -5770, -1825)), 4, 3,
    17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0358 : BasePool := (.node gPool3p7_pool7_part_0356
    gPool3p7_pool7_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0359 : BasePool := (.leaf ⟨((2431, -2890, -6358), (-442,
    6655,
    -3194), (6970, 1430, 2015)), 4,
    3, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0360 : BasePool := (.leaf ⟨((-2975, 6698, 986), (2650, 161,
    6902), (6230, 3130, -2465)), 4, 6, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0361 : BasePool := (.node gPool3p7_pool7_part_0359
    gPool3p7_pool7_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0362 : BasePool := (.node gPool3p7_pool7_part_0358
    gPool3p7_pool7_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0363 : BasePool := (.node gPool3p7_pool7_part_0355
    gPool3p7_pool7_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0364 : BasePool := (.leaf ⟨((-1105, -4250, 5950), (7190,
    463,
    1666), (-1330, 6034,
    4063)), 4, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0365 : BasePool := (.leaf ⟨((-545, -2254, 7022), (-2030,
    6815,
    2030), (-7090, -1778,
    -1121)), 4, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0366 : BasePool := (.node gPool3p7_pool7_part_0364
    gPool3p7_pool7_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0367 : BasePool := (.leaf ⟨((435, 5220, -5220), (5220,
    -3915,
    -3480), (-5220,
    -3480, -3915)), 0, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0368 : BasePool := (.leaf ⟨((-4437, 0, -5916), (-2784,
    -6525,
    2088), (-5220, 3480,
    3915)), 0, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0369 : BasePool := (.node gPool3p7_pool7_part_0367
    gPool3p7_pool7_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0370 : BasePool := (.node gPool3p7_pool7_part_0366
    gPool3p7_pool7_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0371 : BasePool := (.leaf ⟨((-1615, 5270, 4930), (-1870,
    -5185, 4930),
    (6970, -170, 2465)), 2, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0372 : BasePool := (.leaf ⟨((2805, -1224, 6732), (6120,
    -2805,
    -3060), (3060,
    6732, -51)), 0, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0373 : BasePool := (.node gPool3p7_pool7_part_0371
    gPool3p7_pool7_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0374 : BasePool := (.leaf ⟨((-1395, -5700, 4500), (4500,
    -4275, -4020), (5700,
    1980, 4275)), 0, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0375 : BasePool := (.leaf ⟨((1105, 4250, 5950), (5950,
    2975,
    -3230), (-4250, 5270,
    -2975)), 3, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0376 : BasePool := (.node gPool3p7_pool7_part_0374
    gPool3p7_pool7_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0377 : BasePool := (.node gPool3p7_pool7_part_0373
    gPool3p7_pool7_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0378 : BasePool := (.node gPool3p7_pool7_part_0370
    gPool3p7_pool7_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0379 : BasePool := (.node gPool3p7_pool7_part_0363
    gPool3p7_pool7_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0380 : BasePool := (.node gPool3p7_pool7_part_0348
    gPool3p7_pool7_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0381 : BasePool := (.node gPool3p7_pool7_part_0317
    gPool3p7_pool7_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0382 : BasePool := (.leaf ⟨((-867, 7344,
    0), (-7344, -867, 0), (0, 0, 7395)), 0, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0383 : BasePool := (.leaf ⟨((-5713, -1450, 4466), (-2030,
    7105,
    -290), (-4234, -1450, -5887)), 1, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0384 : BasePool := (.node gPool3p7_pool7_part_0382
    gPool3p7_pool7_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0385 : BasePool := (.leaf ⟨((-2805, 6120, -3060), (-1224,
    2805, 6732), (6732, 3060, -51)), 0, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0386 : BasePool := (.leaf ⟨((-2325, -2700, 6480), (2700,
    -6645,
    -1800), (6480, 1800, 3075)), 0, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0387 : BasePool := (.node gPool3p7_pool7_part_0385
    gPool3p7_pool7_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0388 : BasePool := (.node gPool3p7_pool7_part_0384
    gPool3p7_pool7_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0389 : BasePool := (.leaf ⟨((4495, 5510, -2030),
    (2030, -3857, -5974), (-5510, 3074, -3857)), 3, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0390 : BasePool := (.leaf ⟨((2975, 4250, -5270),
    (6154, -4097, 170), (-2822, -4454, -5185)), 2, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0391 : BasePool := (.node gPool3p7_pool7_part_0389
    gPool3p7_pool7_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0392 : BasePool := (.leaf ⟨((-4851, -4668,
    -3060), (-132, 4149, -6120), (5580, -3960, -2805)), 0, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0393 : BasePool := (.leaf ⟨((6315, 720, -3780),
    (-3456, -2133, -6180), (-1692, 7044, -1485)), 0, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0394 : BasePool := (.node gPool3p7_pool7_part_0392
    gPool3p7_pool7_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0395 : BasePool := (.node gPool3p7_pool7_part_0391
    gPool3p7_pool7_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0396 : BasePool := (.node gPool3p7_pool7_part_0388
    gPool3p7_pool7_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0397 : BasePool := (.leaf ⟨((765, 6120, -4080), (-6936,
    -765,
    -2448), (-2448, 4080, 5661)), 0, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0398 : BasePool := (.leaf ⟨((3213,
    3060, 5916), (-5100, 5355, 0), (-4284, -4080, 4437)), 0, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0399 : BasePool := (.node gPool3p7_pool7_part_0397
    gPool3p7_pool7_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0400 : BasePool := (.leaf ⟨((-7155,
    180, -1860), (1860, 1395, -7020), (180, -7260, -1395)), 0, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0401 : BasePool := (.leaf ⟨((2737, -1190,
    6766), (-3434, -6545, 238), (5950, -3230, -2975)), 1, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0402 : BasePool := (.node gPool3p7_pool7_part_0400
    gPool3p7_pool7_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0403 : BasePool := (.node gPool3p7_pool7_part_0399
    gPool3p7_pool7_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0404 : BasePool := (.leaf ⟨((1105, -2210, -6970), (5746,
    -4097, 2210), (-4522, -5746, 1105)), 2, 1, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0405 : BasePool := (.leaf ⟨((-1615, -5678, 4454), (-4930,
    -2465, -4930), (5270, -4046, -3247)), 3, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0406 : BasePool := (.node gPool3p7_pool7_part_0404
    gPool3p7_pool7_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0407 : BasePool := (.leaf ⟨((6305, 2210, 3170), (3590,
    -1105,
    -6370), (-1430, 6970, -2015)), 1, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0408 : BasePool := (.leaf ⟨((-5455, -3130, 3890), (4930,
    -2465, 4930), (-790, 6230, 3905)), 1, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0409 : BasePool := (.node gPool3p7_pool7_part_0407
    gPool3p7_pool7_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0410 : BasePool := (.node gPool3p7_pool7_part_0406
    gPool3p7_pool7_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0411 : BasePool := (.node gPool3p7_pool7_part_0403
    gPool3p7_pool7_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0412 : BasePool := (.node gPool3p7_pool7_part_0396
    gPool3p7_pool7_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0413 : BasePool := (.leaf ⟨((1105, -7190, 1330), (7310,
    1055,
    -370), (170, 1370, 7265)), 1,
    0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0414 : BasePool := (.leaf ⟨((-5427, -4236, -2700), (3540,
    -405, -6480), (3564, -6048, 2325)), 0, 1,
    7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0415 : BasePool := (.node gPool3p7_pool7_part_0413
    gPool3p7_pool7_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0416 : BasePool := (.leaf ⟨((-4131, -408, 6120), (5592,
    2781,
    3960), (-2520, 6840, -1245)), 0, 1,
    15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0417 : BasePool := (.leaf ⟨((3453, -5760, -3096), (2304,
    -2205, 6672), (-6120, -4080, 765)), 0, 2, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0418 : BasePool := (.node gPool3p7_pool7_part_0416
    gPool3p7_pool7_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0419 : BasePool := (.node gPool3p7_pool7_part_0415
    gPool3p7_pool7_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0420 : BasePool := (.leaf ⟨((-1539, 1080, -7152), (6840,
    2595,
    -1080), (2352, -6840,
    -1539)), 0, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0421 : BasePool := (.leaf ⟨((-6477, -3060, -1836), (1836,
    405,
    -7152), (3060, -6720,
    405)), 0, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0422 : BasePool := (.node gPool3p7_pool7_part_0420
    gPool3p7_pool7_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0423 : BasePool := (.leaf ⟨((405, 7380, -240), (3060, 51,
    6732), (6720, -468,
    -3051)), 0, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0424 : BasePool := (.leaf ⟨((5441, -1462, 4790), (2630,
    -5185,
    -4570), (4262, 5066,
    -3295)), 1, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0425 : BasePool := (.node gPool3p7_pool7_part_0423
    gPool3p7_pool7_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0426 : BasePool := (.node gPool3p7_pool7_part_0422
    gPool3p7_pool7_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0427 : BasePool := (.node gPool3p7_pool7_part_0419
    gPool3p7_pool7_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0428 : BasePool := (.leaf ⟨((5599, 982, -4730), (-4310,
    -2255,
    -5570), (-2182, 6974, -1135)), 1, 1, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0429 : BasePool := (.leaf ⟨((1055, 6110, -4030), (-2158,
    -3631,
    -6070), (-6994, 2042, 1265)), 1, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0430 : BasePool := (.node gPool3p7_pool7_part_0428
    gPool3p7_pool7_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0431 : BasePool := (.leaf ⟨((1777, 5350, -4786), (-1930,
    5105, 4990), (6914, 50, 2623)), 2, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0432 : BasePool := (.leaf ⟨((2209, 3038, 6370), (6370,
    2015,
    -3170), (-3038, 6434, -2015)), 3, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0433 : BasePool := (.node gPool3p7_pool7_part_0431
    gPool3p7_pool7_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0434 : BasePool := (.node gPool3p7_pool7_part_0430
    gPool3p7_pool7_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0435 : BasePool := (.leaf ⟨((2735, -6854, 478),
    (5930, 2095, -3890), (3470, 1822, 6271)), 4, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0436 : BasePool := (.leaf ⟨((-5423, -4930, -986), (986,
    -2465, 6902), (-4930, 4930, 2465)), 3, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0437 : BasePool := (.node gPool3p7_pool7_part_0435
    gPool3p7_pool7_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0438 : BasePool := (.leaf ⟨((765, -6120, -4080), (-6120,
    -2805, 3060), (-4080, 3060, -5355)), 0, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0439 : BasePool := (.leaf ⟨((-5355, -3060, -4080), (-3060,
    -2805, 6120), (-4080, 6120, 765)), 0, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0440 : BasePool := (.node gPool3p7_pool7_part_0438
    gPool3p7_pool7_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0441 : BasePool := (.node gPool3p7_pool7_part_0437
    gPool3p7_pool7_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0442 : BasePool := (.node gPool3p7_pool7_part_0434
    gPool3p7_pool7_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0443 : BasePool := (.node gPool3p7_pool7_part_0427
    gPool3p7_pool7_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0444 : BasePool := (.node gPool3p7_pool7_part_0412
    gPool3p7_pool7_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0445 : BasePool := (.leaf ⟨((-4495, -3190, -4930), (5510,
    -145, -4930), (2030, -6670, 2465)), 1, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0446 : BasePool := (.leaf ⟨((2639, 6902, 290), (-6670,
    2465,
    2030), (1798, -986, 7105)), 1, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0447 : BasePool := (.node gPool3p7_pool7_part_0445
    gPool3p7_pool7_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0448 : BasePool := (.leaf ⟨((145, -1450, -7250), (1450,
    -7105,
    1450), (-7250, -1450, 145)), 3, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0449 : BasePool := (.leaf ⟨((435,
    -5220, -5220), (7308, -435, 1044), (-1044, -5220, 5133)), 0, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0450 : BasePool := (.node gPool3p7_pool7_part_0448
    gPool3p7_pool7_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0451 : BasePool := (.node gPool3p7_pool7_part_0447
    gPool3p7_pool7_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0452 : BasePool := (.leaf ⟨((-4131, 6120, -408), (-408,
    -765,
    -7344), (-6120, -4080, 765)), 0, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0453 : BasePool := (.leaf ⟨((-145, 5510, -4930), (7250,
    1073,
    986), (1450, -4814, -5423)), 1, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0454 : BasePool := (.node gPool3p7_pool7_part_0452
    gPool3p7_pool7_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0455 : BasePool := (.leaf ⟨((4321, 4930, 3422), (-2378,
    -2465,
    6554), (5510, -4930, 145)), 2, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0456 : BasePool := (.leaf ⟨((2431,
    6358, -2890), (-6358, 3281, 1870), (2890, 1870, 6545)), 2, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0457 : BasePool := (.node gPool3p7_pool7_part_0455
    gPool3p7_pool7_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0458 : BasePool := (.node gPool3p7_pool7_part_0454
    gPool3p7_pool7_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0459 : BasePool := (.node gPool3p7_pool7_part_0451
    gPool3p7_pool7_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0460 : BasePool := (.leaf ⟨((1247, -7250, -754), (3190,
    -145,
    6670), (-6554, -1450, 3103)), 3, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0461 : BasePool := (.leaf ⟨((-5185, 5270, -170), (5066,
    4913,
    -2210), (-1462, -1666, -7055)), 2, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0462 : BasePool := (.node gPool3p7_pool7_part_0460
    gPool3p7_pool7_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0463 : BasePool := (.leaf ⟨((-3075, -4104, -5328), (1800,
    -6147, 3696), (-6480, 240, 3555)), 0, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0464 : BasePool := (.leaf ⟨((-5661, 4080, 2448), (2448,
    -765,
    6936), (4080, 6120, -765)), 0, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0465 : BasePool := (.node gPool3p7_pool7_part_0463
    gPool3p7_pool7_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0466 : BasePool := (.node gPool3p7_pool7_part_0462
    gPool3p7_pool7_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0467 : BasePool := (.leaf ⟨((-4369, 5542, 2210), (442,
    -2431,
    6970), (5950, 4250, 1105)), 3, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0468 : BasePool := (.leaf ⟨((-3775, 4730, 4250), (5150,
    -625,
    5270), (3730, 5650, -2975)), 1, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0469 : BasePool := (.node gPool3p7_pool7_part_0467
    gPool3p7_pool7_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0470 : BasePool := (.leaf ⟨((895, -6830, -2690), (3430,
    2785,
    -5930), (6490, -530, 3505)), 1, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0471 : BasePool := (.leaf ⟨((-5105, -3170, -4310), (-1930,
    -4465, 5570), (-4990, 4970, 2255)), 1, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0472 : BasePool := (.node gPool3p7_pool7_part_0470
    gPool3p7_pool7_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0473 : BasePool := (.node gPool3p7_pool7_part_0469
    gPool3p7_pool7_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0474 : BasePool := (.node gPool3p7_pool7_part_0466
    gPool3p7_pool7_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0475 : BasePool := (.node gPool3p7_pool7_part_0459
    gPool3p7_pool7_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0476 : BasePool := (.leaf ⟨((-1105, 6970, 2210), (-6370,
    -2015, 3170), (3590, -1430, 6305)),
    3, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0477 : BasePool := (.leaf ⟨((4725, 4500, 3480), (5076,
    -1293,
    -5220), (-2568, 5724, -3915)), 0, 4,
    8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0478 : BasePool := (.node gPool3p7_pool7_part_0476
    gPool3p7_pool7_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0479 : BasePool := (.leaf ⟨((-1395, -6732, 2724), (180,
    -2805,
    -6840), (7260, -1224, 693)), 0, 5,
    2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0480 : BasePool := (.leaf ⟨((-4725, 5076, -2568), (4500,
    1293,
    -5724), (-3480, -5220, -3915)), 0, 6, 10,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0481 : BasePool := (.node gPool3p7_pool7_part_0479
    gPool3p7_pool7_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0482 : BasePool := (.node gPool3p7_pool7_part_0478
    gPool3p7_pool7_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0483 : BasePool := (.leaf ⟨((-405, -4620, 5760), (3540,
    4941,
    4212), (-6480, 2988, 1941)), 0,
    6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0484 : BasePool := (.leaf ⟨((-1055, -6890, 2470), (-442,
    -2431, -6970), (7306, -1142, -65)), 1, 1, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0485 : BasePool := (.node gPool3p7_pool7_part_0483
    gPool3p7_pool7_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0486 : BasePool := (.leaf ⟨((-6655, 590, 3170), (-1538,
    5809,
    -4310), (-2834, -4538, -5105)), 1, 4,
    16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0487 : BasePool := (.leaf ⟨((65, 6530, -3470), (-2206,
    -3295,
    -6242), (-7058, 1090, 1919)), 2, 3, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0488 : BasePool := (.node gPool3p7_pool7_part_0486
    gPool3p7_pool7_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0489 : BasePool := (.node gPool3p7_pool7_part_0485
    gPool3p7_pool7_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0490 : BasePool := (.node gPool3p7_pool7_part_0482
    gPool3p7_pool7_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0491 : BasePool := (.leaf ⟨((-2255, -1010, -6970), (5570,
    4223, -2414), (4310,
    -5986, -527)), 2, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0492 : BasePool := (.leaf ⟨((-4495, 3190, 4930), (-5510,
    -145,
    -4930), (-2030,
    -6670, 2465)), 4, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0493 : BasePool := (.node gPool3p7_pool7_part_0491
    gPool3p7_pool7_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0494 : BasePool := (.leaf ⟨((5355, -1428, -4896), (-3060,
    -6579, -1428),
    (-4080, 3060, -5355)), 0, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0495 : BasePool := (.leaf ⟨((-5133, -1044, -5220), (-5220,
    -435, 5220),
    (-1044, 7308, -435)), 0, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0496 : BasePool := (.node gPool3p7_pool7_part_0494
    gPool3p7_pool7_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0497 : BasePool := (.node gPool3p7_pool7_part_0493
    gPool3p7_pool7_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0498 : BasePool := (.leaf ⟨((-4131, -408, 6120), (-6120,
    765,
    -4080), (-408, -7344, -765)), 0, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0499 : BasePool := (.leaf ⟨((51, -6732, -3060), (3060,
    2805,
    -6120),
    (6732, -1224, 2805)), 0, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0500 : BasePool := (.node gPool3p7_pool7_part_0498
    gPool3p7_pool7_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0501 : BasePool := (.leaf ⟨((2805, 3060, 6120), (3060,
    -6477,
    1836),
    (6120, 1836, -3723)), 0, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0502 : BasePool := (.leaf ⟨((-765, 408, -7344), (-6120,
    -4131,
    408), (-4080,
    6120, 765)), 0, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0503 : BasePool := (.node gPool3p7_pool7_part_0501
    gPool3p7_pool7_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0504 : BasePool := (.node gPool3p7_pool7_part_0500
    gPool3p7_pool7_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0505 : BasePool := (.node gPool3p7_pool7_part_0497
    gPool3p7_pool7_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0506 : BasePool := (.node gPool3p7_pool7_part_0490
    gPool3p7_pool7_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0507 : BasePool := (.node gPool3p7_pool7_part_0475
    gPool3p7_pool7_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0508 : BasePool := (.node gPool3p7_pool7_part_0444
    gPool3p7_pool7_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0509 : BasePool := (.node gPool3p7_pool7_part_0381
    gPool3p7_pool7_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7_part_0510 : BasePool := (.node gPool3p7_pool7_part_0254
    gPool3p7_pool7_part_0509)

/-- Generated certificate root. -/
noncomputable def pool7 : BasePool := gPool3p7_pool7_part_0510

theorem pool7_ok : poolValid 17 29 dirs17 dirs29 pool7 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
