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
noncomputable abbrev gPool3p7_pool7Part0000 : BasePool := (.leaf ⟨((-1245, -3960, -6120), (6120,
    2805, -3060), (3960, -5580, 2805)), 0, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0001 : BasePool := (.leaf ⟨((-6001, 4250, 782), (170,
    -1105,
    7310), (4318, 5950, 799)), 1, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0002 : BasePool := (.node gPool3p7_pool7Part0000
    gPool3p7_pool7Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0003 : BasePool := (.leaf ⟨((-2465, 2030, 6670), (-6902,
    -1711,
    -2030), (986, -6902, 2465)), 3, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0004 : BasePool := (.leaf ⟨((-435, 5220, 5220), (-7380,
    -435,
    -180),
    (180, -5220, 5235)), 0, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0005 : BasePool := (.node gPool3p7_pool7Part0003
    gPool3p7_pool7Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0006 : BasePool := (.node gPool3p7_pool7Part0002
    gPool3p7_pool7Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0007 : BasePool := (.leaf ⟨((5355, -4620, -2160), (3060,
    405,
    6720), (-4080, -5760, 2205)), 0, 0, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0008 : BasePool := (.leaf ⟨((-4607, -5474, 1870), (4930,
    -2465,
    4930), (-3026, 4318, 5185)), 1, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0009 : BasePool := (.node gPool3p7_pool7Part0007
    gPool3p7_pool7Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0010 : BasePool := (.leaf ⟨((2975, 4250, 5270), (6154,
    -4097,
    -170), (2822, 4454, -5185)), 1, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0011 : BasePool := (.leaf ⟨((1615, -782, -7174), (1870,
    -7055,
    1190),
    (-6970, -2074, -1343)), 2, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0012 : BasePool := (.node gPool3p7_pool7Part0010
    gPool3p7_pool7Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0013 : BasePool := (.node gPool3p7_pool7Part0009
    gPool3p7_pool7Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0014 : BasePool := (.node gPool3p7_pool7Part0006
    gPool3p7_pool7Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0015 : BasePool := (.leaf ⟨((1343, 2074, 6970),
    (1190, -7055, 1870), (7174, 782, -1615)), 4, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0016 : BasePool := (.leaf ⟨((833, -7106, 1870), (-1870,
    1615, 6970), (-7106, -1258, -1615)), 4, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0017 : BasePool := (.node gPool3p7_pool7Part0015
    gPool3p7_pool7Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0018 : BasePool := (.leaf ⟨((-7055, 170, 2210),
    (-2210, -1105, -6970), (170, -7310, 1105)), 4, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0019 : BasePool := (.leaf ⟨((1247, -6554, -3190), (-754,
    3103, -6670), (7250, 1450, -145)), 3, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0020 : BasePool := (.node gPool3p7_pool7Part0018
    gPool3p7_pool7Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0021 : BasePool := (.node gPool3p7_pool7Part0017
    gPool3p7_pool7Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0022 : BasePool := (.leaf ⟨((-5355, -2400,
    4500), (0, -6525, -3480), (5100, -2520, 4725)), 0, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0023 : BasePool := (.leaf ⟨((-765, -7320, 720),
    (6120, -1035, -4020), (4080, 180, 6165)), 0, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0024 : BasePool := (.node gPool3p7_pool7Part0022
    gPool3p7_pool7Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0025 : BasePool := (.leaf ⟨((-2975, 5270,
    -4250), (6698, 1615, -2686), (-986, -4930, -5423)), 3, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0026 : BasePool := (.leaf ⟨((2465, 6970, 170),
    (6902, -2465, 986), (986, -170, -7327)), 3, 2, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0027 : BasePool := (.node gPool3p7_pool7Part0025
    gPool3p7_pool7Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0028 : BasePool := (.node gPool3p7_pool7Part0024
    gPool3p7_pool7Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0029 : BasePool := (.node gPool3p7_pool7Part0021
    gPool3p7_pool7Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0030 : BasePool := (.node gPool3p7_pool7Part0014
    gPool3p7_pool7Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0031 : BasePool := (.leaf ⟨((3281, 1870, 6358), (1870,
    6545,
    -2890), (-6358, 2890, 2431)), 4, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0032 : BasePool := (.leaf ⟨((-4097, 170, 6154), (4454,
    5185,
    2822), (-4250, 5270, -2975)), 3, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0033 : BasePool := (.node gPool3p7_pool7Part0031
    gPool3p7_pool7Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0034 : BasePool := (.leaf ⟨((-2465, -4930, -4930), (-5678,
    -1615, 4454), (-4046, 5270, -3247)), 4, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0035 : BasePool := (.leaf ⟨((1055, 2470, 6890), (-4030,
    -5615,
    2630), (6110, -4130, 545)), 3, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0036 : BasePool := (.node gPool3p7_pool7Part0034
    gPool3p7_pool7Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0037 : BasePool := (.node gPool3p7_pool7Part0033
    gPool3p7_pool7Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0038 : BasePool := (.leaf ⟨((3745, 1610, -6170), (-290,
    -7105,
    -2030), (-6370, 1270, -3535)), 3, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0039 : BasePool := (.leaf ⟨((-785, 5630, -4730), (2870,
    -4145,
    -5410), (-6770, -2410, -1745)), 3, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0040 : BasePool := (.node gPool3p7_pool7Part0038
    gPool3p7_pool7Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0041 : BasePool := (.leaf ⟨((2975, 2650, 6230), (3230,
    5425,
    -3850), (-5950, 4270, 1025)), 3, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0042 : BasePool := (.leaf ⟨((-3295, 1090, -6530), (-5510,
    -4495, 2030), (-3670, 5770, 2815)), 4, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0043 : BasePool := (.node gPool3p7_pool7Part0041
    gPool3p7_pool7Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0044 : BasePool := (.node gPool3p7_pool7Part0040
    gPool3p7_pool7Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0045 : BasePool := (.node gPool3p7_pool7Part0037
    gPool3p7_pool7Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0046 : BasePool := (.leaf ⟨((-4465, -3170, -4970), (-1930,
    -5105, 4990), (-5570, 4310,
    2255)), 4, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0047 : BasePool := (.leaf ⟨((3723, -6120, -1836), (6120,
    2805,
    3060), (-1836, -3060,
    6477)), 0, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0048 : BasePool := (.node gPool3p7_pool7Part0046
    gPool3p7_pool7Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0049 : BasePool := (.leaf ⟨((-765, -7344, 408), (4080,
    -765,
    -6120), (6120, -408,
    4131)), 0, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0050 : BasePool := (.leaf ⟨((5355, -2160, -4620), (4080,
    -2205, 5760), (-3060, -6720,
    -405)), 0, 0, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0051 : BasePool := (.node gPool3p7_pool7Part0049
    gPool3p7_pool7Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0052 : BasePool := (.node gPool3p7_pool7Part0048
    gPool3p7_pool7Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0053 : BasePool := (.leaf ⟨((2975, -5270, -4250), (-2822,
    -5185, 4454),
    (-6154, -170, -4097)), 4, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0054 : BasePool := (.leaf ⟨((7055, 1870, -1190), (2210,
    -6239,
    3298), (-170,
    -3502, -6511)), 4, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0055 : BasePool := (.node gPool3p7_pool7Part0053
    gPool3p7_pool7Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0056 : BasePool := (.leaf ⟨((-2975, -5270, -4250), (-5650,
    -625, 4730),
    (-3730, 5150, -3775)), 1, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0057 : BasePool := (.leaf ⟨((-895, -670, -7310), (5270,
    -5185,
    -170),
    (-5110, -5230, 1105)), 2, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0058 : BasePool := (.node gPool3p7_pool7Part0056
    gPool3p7_pool7Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0059 : BasePool := (.node gPool3p7_pool7Part0055
    gPool3p7_pool7Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0060 : BasePool := (.node gPool3p7_pool7Part0052
    gPool3p7_pool7Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0061 : BasePool := (.node gPool3p7_pool7Part0045
    gPool3p7_pool7Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0062 : BasePool := (.node gPool3p7_pool7Part0030
    gPool3p7_pool7Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0063 : BasePool := (.leaf ⟨((1745,
    4730, 5410), (6770, 785, -2870), (-2410, 5630, -4145)), 2, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0064 : BasePool := (.leaf ⟨((385, -470,
    7370), (-3170, 6655, 590), (-6670, -3190, 145)), 2, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0065 : BasePool := (.node gPool3p7_pool7Part0063
    gPool3p7_pool7Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0066 : BasePool := (.leaf ⟨((-2465, 4930,
    -4930), (-3130, -5455, -3890), (-6230, 790, 3905)), 2, 0, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0067 : BasePool := (.leaf ⟨((1615, 1870,
    -6970), (2330, -6895, -1310), (-6830, -1910, -2095)), 2, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0068 : BasePool := (.node gPool3p7_pool7Part0066
    gPool3p7_pool7Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0069 : BasePool := (.node gPool3p7_pool7Part0065
    gPool3p7_pool7Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0070 : BasePool := (.leaf ⟨((-1855, -350, -7150), (-2650,
    6895, 350), (6650, 2650, -1855)), 3, 0, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0071 : BasePool := (.leaf ⟨((7055, -890, 2030), (2210,
    2305,
    -6670), (170, 6970, 2465)), 3, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0072 : BasePool := (.node gPool3p7_pool7Part0070
    gPool3p7_pool7Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0073 : BasePool := (.leaf ⟨((-2255, -6790, -1870), (1010,
    -2255, 6970), (-6970, 1870, 1615)), 4, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0074 : BasePool := (.leaf ⟨((-1105, 6370, -3590), (-6970,
    -2015, -1430), (-2210, 3170, 6305)), 4, 0, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0075 : BasePool := (.node gPool3p7_pool7Part0073
    gPool3p7_pool7Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0076 : BasePool := (.node gPool3p7_pool7Part0072
    gPool3p7_pool7Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0077 : BasePool := (.node gPool3p7_pool7Part0069
    gPool3p7_pool7Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0078 : BasePool := (.leaf ⟨((-3837, 1584, 6120), (5040,
    -3555,
    4080), (3816, 6288, 765)), 0, 1, 4,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0079 : BasePool := (.leaf ⟨((-5661, 4752, 240), (-2448,
    -2589,
    -6480), (-4080, -5040, 3555)), 0, 1, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0080 : BasePool := (.node gPool3p7_pool7Part0078
    gPool3p7_pool7Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0081 : BasePool := (.leaf ⟨((51, 468, 7380), (-6732, -3051,
    240), (3060, -6720, 405)), 0, 1, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0082 : BasePool := (.leaf ⟨((-1035, 7320, -180), (6888,
    1035,
    2484), (2484, 180, -6963)), 0, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0083 : BasePool := (.node gPool3p7_pool7Part0081
    gPool3p7_pool7Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0084 : BasePool := (.node gPool3p7_pool7Part0080
    gPool3p7_pool7Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0085 : BasePool := (.leaf ⟨((-1245, 6120, 3960), (7272,
    765,
    1104), (504, 4080, -6147)), 0, 3, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0086 : BasePool := (.leaf ⟨((1245, -6984, -2088), (-6840,
    -387, -2784), (2520, 2400, -6525)), 0, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0087 : BasePool := (.node gPool3p7_pool7Part0085
    gPool3p7_pool7Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0088 : BasePool := (.leaf ⟨((7125, 0, -1980), (0, 7395, 0),
    (1980, 0, 7125)), 0, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0089 : BasePool := (.leaf ⟨((4725,
    -2520, -5100), (3480, 6525, 0), (4500, -2400, 5355)), 0, 0, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0090 : BasePool := (.node gPool3p7_pool7Part0088
    gPool3p7_pool7Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0091 : BasePool := (.node gPool3p7_pool7Part0087
    gPool3p7_pool7Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0092 : BasePool := (.node gPool3p7_pool7Part0084
    gPool3p7_pool7Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0093 : BasePool := (.node gPool3p7_pool7Part0077
    gPool3p7_pool7Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0094 : BasePool := (.leaf ⟨((-6545, 3434, 238), (1190,
    2737,
    -6766), (-3230, -5950, -2975)), 3, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0095 : BasePool := (.leaf ⟨((1855, 2650, -6650), (-350,
    6895,
    2650), (7150, -350, 1855)), 1, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0096 : BasePool := (.node gPool3p7_pool7Part0094
    gPool3p7_pool7Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0097 : BasePool := (.leaf ⟨((-4465, 3170, 4970), (1930,
    -5105,
    4990), (5570, 4310, 2255)), 1, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0098 : BasePool := (.leaf ⟨((5345, -70, -5110), (-2030,
    -6815,
    -2030), (-4690, 2870, -4945)), 1, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0099 : BasePool := (.node gPool3p7_pool7Part0097
    gPool3p7_pool7Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0100 : BasePool := (.node gPool3p7_pool7Part0096
    gPool3p7_pool7Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0101 : BasePool := (.leaf ⟨((6335, -3430, -1670), (-3230,
    -6545, 1190), (-2030, -290, -7105)), 2, 0, 7,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0102 : BasePool := (.leaf ⟨((-3425, -230, -6550), (-3950,
    -5825, 2270), (-5230, 4550, 2575)), 2, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0103 : BasePool := (.node gPool3p7_pool7Part0101
    gPool3p7_pool7Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0104 : BasePool := (.leaf ⟨((-2465, -2030, -6670), (-6970,
    545, 2410), (-170, 7090, -2095)), 2, 0, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0105 : BasePool := (.leaf ⟨((-4705, 1870, 5390), (-4730,
    -5185, -2330), (3190, -4930, 4495)), 3, 0, 2,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0106 : BasePool := (.node gPool3p7_pool7Part0104
    gPool3p7_pool7Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0107 : BasePool := (.node gPool3p7_pool7Part0103
    gPool3p7_pool7Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0108 : BasePool := (.node gPool3p7_pool7Part0100
    gPool3p7_pool7Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0109 : BasePool := (.leaf ⟨((5615, -4130, -2470), (2630,
    -545,
    6890), (-4030, -6110,
    1055)), 3, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0110 : BasePool := (.leaf ⟨((5185, -4570, -2630), (-1870,
    1855, -6910), (4930, 5510,
    145)), 3, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0111 : BasePool := (.node gPool3p7_pool7Part0109
    gPool3p7_pool7Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0112 : BasePool := (.leaf ⟨((895, 6830, 2690), (-3430,
    2785,
    -5930), (-6490, -530,
    3505)), 4, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0113 : BasePool := (.leaf ⟨((-545, 2630, 6890), (-4130,
    5615,
    -2470), (-6110, -4030,
    1055)), 4, 0, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0114 : BasePool := (.node gPool3p7_pool7Part0112
    gPool3p7_pool7Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0115 : BasePool := (.node gPool3p7_pool7Part0111
    gPool3p7_pool7Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0116 : BasePool := (.leaf ⟨((1265, 6070, 4030), (4370,
    -3905,
    4510), (5830,
    1610, -4255)), 4, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0117 : BasePool := (.leaf ⟨((-2465, -4930, -4930), (-6230,
    3905, -790), (3130, 3890,
    -5455)), 4, 0, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0118 : BasePool := (.node gPool3p7_pool7Part0116
    gPool3p7_pool7Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0119 : BasePool := (.leaf ⟨((7245, 1260, 780), (396, -5397,
    5040), (1428, -4896,
    -5355)), 0, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0120 : BasePool := (.leaf ⟨((-2325, -2700, -6480), (3564,
    5427, -3540), (6048, -4236,
    -405)), 0, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0121 : BasePool := (.node gPool3p7_pool7Part0119
    gPool3p7_pool7Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0122 : BasePool := (.node gPool3p7_pool7Part0118
    gPool3p7_pool7Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0123 : BasePool := (.node gPool3p7_pool7Part0115
    gPool3p7_pool7Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0124 : BasePool := (.node gPool3p7_pool7Part0108
    gPool3p7_pool7Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0125 : BasePool := (.node gPool3p7_pool7Part0093
    gPool3p7_pool7Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0126 : BasePool := (.node gPool3p7_pool7Part0062
    gPool3p7_pool7Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0127 : BasePool := (.leaf ⟨((1035, -7320,
    -180), (456, -117, 7380), (-7308, -1044, 435)), 0, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0128 : BasePool := (.leaf ⟨((-4779, 5328, 1860),
    (-5472, -4971, 180), (1380, -1260, 7155)), 0, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0129 : BasePool := (.node gPool3p7_pool7Part0127
    gPool3p7_pool7Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0130 : BasePool := (.leaf ⟨((-3915, 1080, 6180),
    (6264, 1077, 3780), (-348, 7236, -1485)), 0, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0131 : BasePool := (.leaf ⟨((-3915, -5220, -3480),
    (-5724, 1293, 4500), (-2568, 5076, -4725)), 0, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0132 : BasePool := (.node gPool3p7_pool7Part0130
    gPool3p7_pool7Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0133 : BasePool := (.node gPool3p7_pool7Part0129
    gPool3p7_pool7Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0134 : BasePool := (.leaf ⟨((-765,
    6480, -3480), (7344, 867, 0), (408, -3456, -6525)), 0, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0135 : BasePool := (.leaf ⟨((-3789, 180, 6348),
    (-2700, 6645, -1800), (-5748, -3240, -3339)), 0, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0136 : BasePool := (.node gPool3p7_pool7Part0134
    gPool3p7_pool7Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0137 : BasePool := (.leaf ⟨((3573, -2520,
    5964), (-4536, -5835, 252), (4620, -3780, -4365)), 0, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0138 : BasePool := (.leaf ⟨((-1995, 1980, 6840),
    (6012, 4275, 516), (-3816, 5700, -2763)), 0, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0139 : BasePool := (.node gPool3p7_pool7Part0137
    gPool3p7_pool7Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0140 : BasePool := (.node gPool3p7_pool7Part0136
    gPool3p7_pool7Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0141 : BasePool := (.node gPool3p7_pool7Part0133
    gPool3p7_pool7Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0142 : BasePool := (.leaf ⟨((693, -6840, 2724), (1224,
    2805,
    6732), (-7260, -180, 1395)), 0, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0143 : BasePool := (.leaf ⟨((7293,
    0, 1224), (576, -6525, -3432), (1080, 3480, -6435)), 0, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0144 : BasePool := (.node gPool3p7_pool7Part0142
    gPool3p7_pool7Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0145 : BasePool := (.leaf ⟨((3213,
    -3780, 5484), (-4284, -5835, -1512), (5100, -2520, -4725)), 0, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0146 : BasePool := (.leaf ⟨((-1035,
    -7320, 180), (-6888, 1035, 2484), (-2484, 180, -6963)), 0, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0147 : BasePool := (.node gPool3p7_pool7Part0145
    gPool3p7_pool7Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0148 : BasePool := (.node gPool3p7_pool7Part0144
    gPool3p7_pool7Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0149 : BasePool := (.leaf ⟨((-5661, -240, -4752), (4080,
    3555,
    -5040), (2448, -6480, -2589)), 0, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0150 : BasePool := (.leaf ⟨((-405, 6048, -4236), (-6480,
    -2325, -2700), (-3540, 3564, 5427)), 0, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0151 : BasePool := (.node gPool3p7_pool7Part0149
    gPool3p7_pool7Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0152 : BasePool := (.leaf ⟨((405, 7152, -1836), (-6720,
    -405,
    -3060), (-3060, 1836, 6477)), 0, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0153 : BasePool := (.leaf ⟨((6645, -1080, -3060), (1800,
    7029,
    1428), (2700, -2028, 6579)), 0, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0154 : BasePool := (.node gPool3p7_pool7Part0152
    gPool3p7_pool7Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0155 : BasePool := (.node gPool3p7_pool7Part0151
    gPool3p7_pool7Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0156 : BasePool := (.node gPool3p7_pool7Part0148
    gPool3p7_pool7Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0157 : BasePool := (.node gPool3p7_pool7Part0141
    gPool3p7_pool7Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0158 : BasePool := (.leaf ⟨((405, 240, 7380), (6720, 3051,
    -468), (-3060, 6732, -51)), 0, 6,
    8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0159 : BasePool := (.leaf ⟨((2805, -6732, -1224), (-5580,
    -1485, -4620), (3960, 2676, -5643)), 0, 6, 10,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0160 : BasePool := (.node gPool3p7_pool7Part0158
    gPool3p7_pool7Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0161 : BasePool := (.leaf ⟨((5355, 0, -5100), (5040, 1131,
    5292), (780, -7308, 819)), 0, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0162 : BasePool := (.leaf ⟨((1995, 6660, 2520), (1980,
    1995,
    -6840), (-6840, 2520, -1245)), 0, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0163 : BasePool := (.node gPool3p7_pool7Part0161
    gPool3p7_pool7Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0164 : BasePool := (.node gPool3p7_pool7Part0160
    gPool3p7_pool7Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0165 : BasePool := (.leaf ⟨((2975, 6562, -1666), (3230,
    -2975,
    -5950), (-5950, 1666, -4063)), 3, 6,
    0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0166 : BasePool := (.leaf ⟨((6655, -1430, -2890), (-2270,
    -6785, -1870), (-2290, 2570, -6545)), 2, 0, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0167 : BasePool := (.node gPool3p7_pool7Part0165
    gPool3p7_pool7Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0168 : BasePool := (.leaf ⟨((145, -4930, -5510), (2630,
    5185,
    -4570), (6910, -1870, 1855)), 3, 0, 2,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0169 : BasePool := (.leaf ⟨((4625, 2350, 5270), (5770,
    -1825,
    -4250), (-50, 6770, -2975)), 3, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0170 : BasePool := (.node gPool3p7_pool7Part0168
    gPool3p7_pool7Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0171 : BasePool := (.node gPool3p7_pool7Part0167
    gPool3p7_pool7Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0172 : BasePool := (.node gPool3p7_pool7Part0164
    gPool3p7_pool7Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0173 : BasePool := (.leaf ⟨((-1135, -5930, -4270), (5570,
    2095, -4390), (4730, -3890,
    4145)), 3, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0174 : BasePool := (.leaf ⟨((-145, 6670, -3190), (-230,
    3185,
    6670), (7390, 230, 145)), 3,
    0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0175 : BasePool := (.node gPool3p7_pool7Part0173
    gPool3p7_pool7Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0176 : BasePool := (.leaf ⟨((895, 2690, -6830), (-6490,
    3505,
    530), (3430, 5930, 2785)), 3, 0,
    8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0177 : BasePool := (.leaf ⟨((-2465, -6670, -2030), (170,
    2095,
    -7090), (6970, -2410, -545)), 3, 0, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0178 : BasePool := (.node gPool3p7_pool7Part0176
    gPool3p7_pool7Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0179 : BasePool := (.node gPool3p7_pool7Part0175
    gPool3p7_pool7Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0180 : BasePool := (.leaf ⟨((-7055, 2210, 170), (890, 2305,
    6970), (2030, 6670, -2465)), 4,
    0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0181 : BasePool := (.leaf ⟨((4495, -4930, -3190), (-5270,
    -1615, -4930), (2590, 5270, -4495)), 4, 0,
    2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0182 : BasePool := (.node gPool3p7_pool7Part0180
    gPool3p7_pool7Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0183 : BasePool := (.leaf ⟨((6655, -2890, 1430), (-2290,
    -6545, -2570), (2270, 1870, -6785)), 4,
    0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0184 : BasePool := (.leaf ⟨((-3775, -4730, -4250), (-5150,
    -625, 5270), (-3730, 5650, -2975)), 4, 0,
    4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0185 : BasePool := (.node gPool3p7_pool7Part0183
    gPool3p7_pool7Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0186 : BasePool := (.node gPool3p7_pool7Part0182
    gPool3p7_pool7Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0187 : BasePool := (.node gPool3p7_pool7Part0179
    gPool3p7_pool7Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0188 : BasePool := (.node gPool3p7_pool7Part0172
    gPool3p7_pool7Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0189 : BasePool := (.node gPool3p7_pool7Part0157
    gPool3p7_pool7Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0190 : BasePool := (.leaf ⟨((6545, -3230, -1190), (-3430,
    -6335,
    -1670), (-290, 2030, -7105)), 4, 0, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0191 : BasePool := (.leaf ⟨((6545, -3230, -1190), (1670,
    5215,
    -4970), (3010, 4130, 5345)), 4, 0, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0192 : BasePool := (.node gPool3p7_pool7Part0190
    gPool3p7_pool7Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0193 : BasePool := (.leaf ⟨((7055, -1190, 1870), (2210,
    4255,
    -5630), (-170, 5930, 4415)), 4, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0194 : BasePool := (.leaf ⟨((2205, -5760, 4080), (2304,
    -3453,
    -6120), (6672, 3096, 765)), 0, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0195 : BasePool := (.node gPool3p7_pool7Part0193
    gPool3p7_pool7Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0196 : BasePool := (.node gPool3p7_pool7Part0192
    gPool3p7_pool7Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0197 : BasePool := (.leaf ⟨((-405, -240, -7380), (1056,
    -7317, 180), (-7308, -1044, 435)), 0, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0198 : BasePool := (.leaf ⟨((-867, -3456, 6480), (0, -6525,
    -3480), (7344, -408, 765)), 0, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0199 : BasePool := (.node gPool3p7_pool7Part0197
    gPool3p7_pool7Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0200 : BasePool := (.leaf ⟨((-765, -720, -7320), (-7344,
    483,
    720), (408, 7344, -765)), 0, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0201 : BasePool := (.leaf ⟨((2325, 7020, 0), (-4212, 1395,
    -5916),
    (-5616, 1860, 4437)), 0, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0202 : BasePool := (.node gPool3p7_pool7Part0200
    gPool3p7_pool7Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0203 : BasePool := (.node gPool3p7_pool7Part0199
    gPool3p7_pool7Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0204 : BasePool := (.node gPool3p7_pool7Part0196
    gPool3p7_pool7Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0205 : BasePool := (.leaf ⟨((-1827, -3480, 6264),
    (-6936, -765, -2448), (1800, -6480, -3075)), 0, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0206 : BasePool := (.leaf ⟨((765, -6120, -4080),
    (4968, -2595, 4824), (-5424, -3240, 3843)), 0, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0207 : BasePool := (.node gPool3p7_pool7Part0205
    gPool3p7_pool7Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0208 : BasePool := (.leaf ⟨((765, -6120,
    -4080), (-7272, -1245, 504), (-1104, 3960, -6147)), 0, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0209 : BasePool := (.leaf ⟨((3339, 780, 6552),
    (-780, -7245, 1260), (6552, -1260, -3189)), 0, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0210 : BasePool := (.node gPool3p7_pool7Part0208
    gPool3p7_pool7Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0211 : BasePool := (.node gPool3p7_pool7Part0207
    gPool3p7_pool7Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0212 : BasePool := (.leaf ⟨((-1827,
    3480, 6264), (2136, 6435, -2952), (-6840, 1080, -2595)), 0, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0213 : BasePool := (.leaf ⟨((3723, -1260,
    6264), (-1836, -7155, -348), (6120, -1380, -3915)), 0, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0214 : BasePool := (.node gPool3p7_pool7Part0212
    gPool3p7_pool7Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0215 : BasePool := (.leaf ⟨((-765,
    7320, -720), (-408, -765, -7344), (-7344, -720, 483)), 0, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0216 : BasePool := (.leaf ⟨((-867, 0,
    -7344), (-3456, -6525, 408), (-6480, 3480, 765)), 0, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0217 : BasePool := (.node gPool3p7_pool7Part0215
    gPool3p7_pool7Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0218 : BasePool := (.node gPool3p7_pool7Part0214
    gPool3p7_pool7Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0219 : BasePool := (.node gPool3p7_pool7Part0211
    gPool3p7_pool7Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0220 : BasePool := (.node gPool3p7_pool7Part0204
    gPool3p7_pool7Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0221 : BasePool := (.leaf ⟨((7245, -780, -1260), (1428,
    5355,
    4896), (396, -5040, 5397)), 0, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0222 : BasePool := (.leaf ⟨((-477, -7320, 936), (6936,
    -765,
    -2448), (2520, 720, 6915)), 0, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0223 : BasePool := (.node gPool3p7_pool7Part0221
    gPool3p7_pool7Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0224 : BasePool := (.leaf ⟨((-3555, -6480, 240), (5328,
    -3075,
    -4104), (3696, -1800, 6147)), 0, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0225 : BasePool := (.leaf ⟨((51, 6732, -3060), (5868,
    -1899,
    -4080), (-4500, -2400, -5355)), 0, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0226 : BasePool := (.node gPool3p7_pool7Part0224
    gPool3p7_pool7Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0227 : BasePool := (.node gPool3p7_pool7Part0223
    gPool3p7_pool7Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0228 : BasePool := (.leaf ⟨((-1293, 5724, 4500), (5220,
    3915,
    -3480), (-5076, 2568, -4725)), 0, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0229 : BasePool := (.leaf ⟨((-765, 720, 7320), (7344, 483,
    720), (-408, 7344, -765)), 0, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0230 : BasePool := (.node gPool3p7_pool7Part0228
    gPool3p7_pool7Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0231 : BasePool := (.leaf ⟨((-1395, 2724, 6732), (-7260,
    -693,
    -1224), (180, -6840, 2805)), 0, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0232 : BasePool := (.leaf ⟨((-4365, 252, -5964), (-3780,
    -5835, 2520), (-4620, 4536, 3573)), 0, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0233 : BasePool := (.node gPool3p7_pool7Part0231
    gPool3p7_pool7Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0234 : BasePool := (.node gPool3p7_pool7Part0230
    gPool3p7_pool7Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0235 : BasePool := (.node gPool3p7_pool7Part0227
    gPool3p7_pool7Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0236 : BasePool := (.leaf ⟨((-765, -6936, 2448), (7320,
    -477,
    936), (-720, 2520, 6915)), 0, 6, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0237 : BasePool := (.leaf ⟨((-3915, -6264, -348), (1080,
    -1077, 7236), (-6180, 3780, 1485)), 0, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0238 : BasePool := (.node gPool3p7_pool7Part0236
    gPool3p7_pool7Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0239 : BasePool := (.leaf ⟨((2805, -6120, 3060), (-3960,
    -4149, -4668), (5580, 132, -4851)), 0, 6, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0240 : BasePool := (.leaf ⟨((-1485, -348, -7236), (6180,
    -3915, -1080), (-3780, -6264, 1077)), 0, 6, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0241 : BasePool := (.node gPool3p7_pool7Part0239
    gPool3p7_pool7Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0242 : BasePool := (.node gPool3p7_pool7Part0238
    gPool3p7_pool7Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0243 : BasePool := (.leaf ⟨((6645, -2700, -1800), (-3060,
    -6579, -1428), (-1080, 2028,
    -7029)), 0, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0244 : BasePool := (.leaf ⟨((-1601, 1882, 6970), (5930,
    4415,
    170), (-4118, 5626,
    -2465)), 1, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0245 : BasePool := (.node gPool3p7_pool7Part0243
    gPool3p7_pool7Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0246 : BasePool := (.leaf ⟨((-175, 6650, 3230), (7258, 769,
    -1190), (-1406, 3142,
    -6545)), 1, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0247 : BasePool := (.leaf ⟨((-7183, -1294, 1190), (-1694,
    6433, -3230), (-470, -3410,
    -6545)), 1, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0248 : BasePool := (.node gPool3p7_pool7Part0246
    gPool3p7_pool7Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0249 : BasePool := (.node gPool3p7_pool7Part0245
    gPool3p7_pool7Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0250 : BasePool := (.node gPool3p7_pool7Part0242
    gPool3p7_pool7Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0251 : BasePool := (.node gPool3p7_pool7Part0235
    gPool3p7_pool7Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0252 : BasePool := (.node gPool3p7_pool7Part0220
    gPool3p7_pool7Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0253 : BasePool := (.node gPool3p7_pool7Part0189
    gPool3p7_pool7Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0254 : BasePool := (.node gPool3p7_pool7Part0126
    gPool3p7_pool7Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0255 : BasePool := (.leaf ⟨((6545,
    -2890, -1870), (-2422, -6721, 1910), (-2446, -1078, -6895)), 1, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0256 : BasePool := (.leaf ⟨((-4607,
    -3026, 4930), (926, -6607, -3190), (5710, -1370, 4495)), 1, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0257 : BasePool := (.node gPool3p7_pool7Part0255
    gPool3p7_pool7Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0258 : BasePool := (.leaf ⟨((1265,
    -5830, 4370), (2438, -3841, -5830), (6866, 2438, 1265)), 1, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0259 : BasePool := (.leaf ⟨((-1217, 7294,
    -50), (-7006, -1183, -2050), (-2030, -290, 7105)), 1, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0260 : BasePool := (.node gPool3p7_pool7Part0258
    gPool3p7_pool7Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0261 : BasePool := (.node gPool3p7_pool7Part0257
    gPool3p7_pool7Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0262 : BasePool := (.leaf ⟨((929,
    -4390, -5878), (7078, 2095, -446), (1930, -5570, 4465)), 1, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0263 : BasePool := (.leaf ⟨((-6655, 470,
    -3190), (-2374, -5665, 4118), (-2182, 4730, 5249)), 1, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0264 : BasePool := (.node gPool3p7_pool7Part0262
    gPool3p7_pool7Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0265 : BasePool := (.leaf ⟨((7295, -670,
    1010), (926, -895, -7282), (782, 7310, -799)), 1, 2, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0266 : BasePool := (.leaf ⟨((65, 6530, 3470),
    (-2206, -3295, 6242), (7058, -1090, 1919)), 1, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0267 : BasePool := (.node gPool3p7_pool7Part0265
    gPool3p7_pool7Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0268 : BasePool := (.node gPool3p7_pool7Part0264
    gPool3p7_pool7Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0269 : BasePool := (.node gPool3p7_pool7Part0261
    gPool3p7_pool7Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0270 : BasePool := (.leaf ⟨((1727, -4090, -5914), (7190,
    1055,
    1370), (86, -6070, 4223)), 1, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0271 : BasePool := (.leaf ⟨((545,
    4130, 6110), (-3934, 5345, -3262), (-6238, -3010, 2591)), 1, 2, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0272 : BasePool := (.node gPool3p7_pool7Part0270
    gPool3p7_pool7Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0273 : BasePool := (.leaf ⟨((2095, 5230, -4790), (3746,
    3425,
    5378), (6022, -3950, -1679)), 1, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0274 : BasePool := (.leaf ⟨((1105, -170, -7310), (4954,
    5455,
    622), (5378, -4990, 929)), 1, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0275 : BasePool := (.node gPool3p7_pool7Part0273
    gPool3p7_pool7Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0276 : BasePool := (.node gPool3p7_pool7Part0272
    gPool3p7_pool7Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0277 : BasePool := (.leaf ⟨((1393, -6110, -3926), (7150,
    1855,
    -350), (1274, -3730, 6257)), 1, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0278 : BasePool := (.leaf ⟨((4321, -2378, -5510), (5930,
    2735,
    3470), (922, -6446, 3505)), 1, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0279 : BasePool := (.node gPool3p7_pool7Part0277
    gPool3p7_pool7Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0280 : BasePool := (.leaf ⟨((-5665, 470, 4730), (-4618,
    1199,
    -5650), (-1126, -7282, -625)), 1, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0281 : BasePool := (.leaf ⟨((3535, -2030, -6170), (-5858,
    -4031, -2030), (-2806, 5858, -3535)), 1, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0282 : BasePool := (.node gPool3p7_pool7Part0280
    gPool3p7_pool7Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0283 : BasePool := (.node gPool3p7_pool7Part0279
    gPool3p7_pool7Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0284 : BasePool := (.node gPool3p7_pool7Part0276
    gPool3p7_pool7Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0285 : BasePool := (.node gPool3p7_pool7Part0269
    gPool3p7_pool7Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0286 : BasePool := (.leaf ⟨((145, 6670, 3190), (-3950,
    2767,
    -5606), (-6250, -1594, 3617)),
    1, 6, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0287 : BasePool := (.leaf ⟨((-6895, 2330, 1310), (-2650,
    -6433, -2506), (350, -2806, 6833)), 1, 6,
    8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0288 : BasePool := (.node gPool3p7_pool7Part0286
    gPool3p7_pool7Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0289 : BasePool := (.leaf ⟨((-6895, -2650, 350), (2330,
    -6433,
    -2806), (1310, -2506, 6833)), 1,
    6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0290 : BasePool := (.leaf ⟨((-1105, -5746, -4522), (-5230,
    -2575, 4550), (-5110, 3878, -3679)), 1, 6,
    10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0291 : BasePool := (.node gPool3p7_pool7Part0289
    gPool3p7_pool7Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0292 : BasePool := (.node gPool3p7_pool7Part0288
    gPool3p7_pool7Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0293 : BasePool := (.leaf ⟨((1055, 1370, 7190), (-6070,
    4223,
    86), (-4090, -5914,
    1727)), 1, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0294 : BasePool := (.leaf ⟨((-5759, 2938, 3590), (-2570,
    -6785, 1430), (3862, -134,
    6305)), 2, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0295 : BasePool := (.node gPool3p7_pool7Part0293
    gPool3p7_pool7Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0296 : BasePool := (.leaf ⟨((-2975, -4250, 5270), (2282,
    -6049, -3590), (6374, 182,
    3745)), 2, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0297 : BasePool := (.leaf ⟨((-2975, -6650, -1270), (-2822,
    2479, -6370), (6154, -2078,
    -3535)), 2, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0298 : BasePool := (.node gPool3p7_pool7Part0296
    gPool3p7_pool7Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0299 : BasePool := (.node gPool3p7_pool7Part0295
    gPool3p7_pool7Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0300 : BasePool := (.node gPool3p7_pool7Part0292
    gPool3p7_pool7Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0301 : BasePool := (.leaf ⟨((-335, -6230, -3970), (-6986,
    -1025,
    2198), (-2402, 3850, -5839)), 2, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0302 : BasePool := (.leaf ⟨((3425, -5230, -3950), (3746,
    -2095,
    6022), (-5378, -4790, 1679)), 2, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0303 : BasePool := (.node gPool3p7_pool7Part0301
    gPool3p7_pool7Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0304 : BasePool := (.leaf ⟨((4705, -5390, -1870), (-5698,
    -4561, -1190), (-286, 2198, -7055)), 2, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0305 : BasePool := (.leaf ⟨((5375, 362, -5066), (-1850,
    7009,
    -1462), (4730, 2330, 5185)), 2, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0306 : BasePool := (.node gPool3p7_pool7Part0304
    gPool3p7_pool7Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0307 : BasePool := (.node gPool3p7_pool7Part0303
    gPool3p7_pool7Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0308 : BasePool := (.leaf ⟨((1855, 7150, 350), (-6110,
    1393, 3926), (3730, -1274, 6257)), 2, 6, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0309 : BasePool := (.leaf ⟨((-4625, 2806, 5042), (5770,
    2305,
    4010), (-50, 6442, -3631)), 2, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0310 : BasePool := (.node gPool3p7_pool7Part0308
    gPool3p7_pool7Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0311 : BasePool := (.leaf ⟨((-145, 638, 7366), (-2290,
    -7009,
    562), (7030, -2270, 335)), 2, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0312 : BasePool := (.leaf ⟨((4415, -5630, -1870), (-3422,
    -4321, 4930),
    (-4846, -2078, -5185)), 3, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0313 : BasePool := (.node gPool3p7_pool7Part0311
    gPool3p7_pool7Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0314 : BasePool := (.node gPool3p7_pool7Part0310
    gPool3p7_pool7Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0315 : BasePool := (.node gPool3p7_pool7Part0307
    gPool3p7_pool7Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0316 : BasePool := (.node gPool3p7_pool7Part0300
    gPool3p7_pool7Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0317 : BasePool := (.node gPool3p7_pool7Part0285
    gPool3p7_pool7Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0318 : BasePool := (.leaf ⟨((-2095,
    7090, 170), (-6782, -1951, -2210), (-2074, -782, 7055)), 3, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0319 : BasePool := (.leaf ⟨((4433, 5794,
    -1210), (4706, -4367, -3670), (-3590, 1430, -6305)), 3, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0320 : BasePool := (.node gPool3p7_pool7Part0318
    gPool3p7_pool7Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0321 : BasePool := (.leaf ⟨((881,
    -6770, -2842), (7342, 785, 406), (-70, -2870, 6815)), 3, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0322 : BasePool := (.leaf ⟨((-1919, 6242,
    -3470), (1090, -3295, -6530), (-7058, -2206, -65)), 3, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0323 : BasePool := (.node gPool3p7_pool7Part0321
    gPool3p7_pool7Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0324 : BasePool := (.node gPool3p7_pool7Part0320
    gPool3p7_pool7Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0325 : BasePool := (.leaf ⟨((7105, -2050, -50), (2030,
    7057,
    -874), (290, 826, 7343)), 3, 5, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0326 : BasePool := (.leaf ⟨((3295,
    4790, 4570), (3670, 2927, -5714), (-5510, 4814, -1073)), 3, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0327 : BasePool := (.node gPool3p7_pool7Part0325
    gPool3p7_pool7Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0328 : BasePool := (.leaf ⟨((6655, -2290, -2270), (590,
    5983,
    -4306), (3170, 3694, 5567)), 3, 5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0329 : BasePool := (.leaf ⟨((1615, -7174, -782), (5270,
    625,
    5150), (-4930, -1682, 5249)), 3, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0330 : BasePool := (.node gPool3p7_pool7Part0328
    gPool3p7_pool7Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0331 : BasePool := (.node gPool3p7_pool7Part0327
    gPool3p7_pool7Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0332 : BasePool := (.node gPool3p7_pool7Part0324
    gPool3p7_pool7Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0333 : BasePool := (.leaf ⟨((-895, 1150, 7250), (-7310,
    527,
    -986), (-670, -7286, 1073)), 3, 6, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0334 : BasePool := (.leaf ⟨((-5665, 1126, -4618), (-4730,
    -625, 5650), (470, 7282, 1199)), 3, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0335 : BasePool := (.node gPool3p7_pool7Part0333
    gPool3p7_pool7Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0336 : BasePool := (.leaf ⟨((1745, 3970, 5990), (5410,
    -4783,
    1594), (4730, 4006, -4033)), 3, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0337 : BasePool := (.leaf ⟨((-4415, 5930, 170), (1882,
    1601,
    -6970), (-5626, -4118, -2465)), 4, 1, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0338 : BasePool := (.node gPool3p7_pool7Part0336
    gPool3p7_pool7Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0339 : BasePool := (.node gPool3p7_pool7Part0335
    gPool3p7_pool7Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0340 : BasePool := (.leaf ⟨((-6415, 1330, 3430), (-3122,
    1679,
    -6490), (-1946, -7078, -895)), 4, 1,
    7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0341 : BasePool := (.leaf ⟨((4321, 2378, 5510), (-5930,
    2735,
    3470), (-922, -6446, 3505)), 4, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0342 : BasePool := (.node gPool3p7_pool7Part0340
    gPool3p7_pool7Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0343 : BasePool := (.leaf ⟨((-2975, 50, 6770), (6562, 1841,
    2870), (-1666, 7162, -785)), 4, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0344 : BasePool := (.leaf ⟨((7057, 2030, -874), (-2050,
    7105,
    -50), (826, 290, 7343)), 4, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0345 : BasePool := (.node gPool3p7_pool7Part0343
    gPool3p7_pool7Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0346 : BasePool := (.node gPool3p7_pool7Part0342
    gPool3p7_pool7Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0347 : BasePool := (.node gPool3p7_pool7Part0339
    gPool3p7_pool7Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0348 : BasePool := (.node gPool3p7_pool7Part0332
    gPool3p7_pool7Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0349 : BasePool := (.leaf ⟨((4321, 5510, 2378), (922,
    -3505,
    6446), (5930, -3470, -2735)),
    4, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0350 : BasePool := (.leaf ⟨((-6415, 3430, 1330), (-1946,
    -895,
    -7078), (-3122, -6490, 1679)), 4, 2,
    6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0351 : BasePool := (.node gPool3p7_pool7Part0349
    gPool3p7_pool7Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0352 : BasePool := (.leaf ⟨((335, 7030, -2270), (-7366,
    145,
    -638), (-562, 2290, 7009)), 4, 2, 7,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0353 : BasePool := (.leaf ⟨((-4369, -2210, 5542), (5458,
    -4255, 2606), (2410, 5630, 4145)), 4, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0354 : BasePool := (.node gPool3p7_pool7Part0352
    gPool3p7_pool7Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0355 : BasePool := (.node gPool3p7_pool7Part0351
    gPool3p7_pool7Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0356 : BasePool := (.leaf ⟨((-1679, -1330, -7078), (-3122,
    -6415, 1946), (-6490, 3430, 895)), 4, 3,
    14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0357 : BasePool := (.leaf ⟨((-2431, 3670, -5942), (5542,
    -2815, -4006), (-4250, -5770, -1825)), 4, 3,
    17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0358 : BasePool := (.node gPool3p7_pool7Part0356
    gPool3p7_pool7Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0359 : BasePool := (.leaf ⟨((2431, -2890, -6358), (-442,
    6655,
    -3194), (6970, 1430, 2015)), 4,
    3, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0360 : BasePool := (.leaf ⟨((-2975, 6698, 986), (2650, 161,
    6902), (6230, 3130, -2465)), 4, 6, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0361 : BasePool := (.node gPool3p7_pool7Part0359
    gPool3p7_pool7Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0362 : BasePool := (.node gPool3p7_pool7Part0358
    gPool3p7_pool7Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0363 : BasePool := (.node gPool3p7_pool7Part0355
    gPool3p7_pool7Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0364 : BasePool := (.leaf ⟨((-1105, -4250, 5950), (7190,
    463,
    1666), (-1330, 6034,
    4063)), 4, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0365 : BasePool := (.leaf ⟨((-545, -2254, 7022), (-2030,
    6815,
    2030), (-7090, -1778,
    -1121)), 4, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0366 : BasePool := (.node gPool3p7_pool7Part0364
    gPool3p7_pool7Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0367 : BasePool := (.leaf ⟨((435, 5220, -5220), (5220,
    -3915,
    -3480), (-5220,
    -3480, -3915)), 0, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0368 : BasePool := (.leaf ⟨((-4437, 0, -5916), (-2784,
    -6525,
    2088), (-5220, 3480,
    3915)), 0, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0369 : BasePool := (.node gPool3p7_pool7Part0367
    gPool3p7_pool7Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0370 : BasePool := (.node gPool3p7_pool7Part0366
    gPool3p7_pool7Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0371 : BasePool := (.leaf ⟨((-1615, 5270, 4930), (-1870,
    -5185, 4930),
    (6970, -170, 2465)), 2, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0372 : BasePool := (.leaf ⟨((2805, -1224, 6732), (6120,
    -2805,
    -3060), (3060,
    6732, -51)), 0, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0373 : BasePool := (.node gPool3p7_pool7Part0371
    gPool3p7_pool7Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0374 : BasePool := (.leaf ⟨((-1395, -5700, 4500), (4500,
    -4275, -4020), (5700,
    1980, 4275)), 0, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0375 : BasePool := (.leaf ⟨((1105, 4250, 5950), (5950,
    2975,
    -3230), (-4250, 5270,
    -2975)), 3, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0376 : BasePool := (.node gPool3p7_pool7Part0374
    gPool3p7_pool7Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0377 : BasePool := (.node gPool3p7_pool7Part0373
    gPool3p7_pool7Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0378 : BasePool := (.node gPool3p7_pool7Part0370
    gPool3p7_pool7Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0379 : BasePool := (.node gPool3p7_pool7Part0363
    gPool3p7_pool7Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0380 : BasePool := (.node gPool3p7_pool7Part0348
    gPool3p7_pool7Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0381 : BasePool := (.node gPool3p7_pool7Part0317
    gPool3p7_pool7Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0382 : BasePool := (.leaf ⟨((-867, 7344,
    0), (-7344, -867, 0), (0, 0, 7395)), 0, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0383 : BasePool := (.leaf ⟨((-5713, -1450, 4466), (-2030,
    7105,
    -290), (-4234, -1450, -5887)), 1, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0384 : BasePool := (.node gPool3p7_pool7Part0382
    gPool3p7_pool7Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0385 : BasePool := (.leaf ⟨((-2805, 6120, -3060), (-1224,
    2805, 6732), (6732, 3060, -51)), 0, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0386 : BasePool := (.leaf ⟨((-2325, -2700, 6480), (2700,
    -6645,
    -1800), (6480, 1800, 3075)), 0, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0387 : BasePool := (.node gPool3p7_pool7Part0385
    gPool3p7_pool7Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0388 : BasePool := (.node gPool3p7_pool7Part0384
    gPool3p7_pool7Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0389 : BasePool := (.leaf ⟨((4495, 5510, -2030),
    (2030, -3857, -5974), (-5510, 3074, -3857)), 3, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0390 : BasePool := (.leaf ⟨((2975, 4250, -5270),
    (6154, -4097, 170), (-2822, -4454, -5185)), 2, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0391 : BasePool := (.node gPool3p7_pool7Part0389
    gPool3p7_pool7Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0392 : BasePool := (.leaf ⟨((-4851, -4668,
    -3060), (-132, 4149, -6120), (5580, -3960, -2805)), 0, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0393 : BasePool := (.leaf ⟨((6315, 720, -3780),
    (-3456, -2133, -6180), (-1692, 7044, -1485)), 0, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0394 : BasePool := (.node gPool3p7_pool7Part0392
    gPool3p7_pool7Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0395 : BasePool := (.node gPool3p7_pool7Part0391
    gPool3p7_pool7Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0396 : BasePool := (.node gPool3p7_pool7Part0388
    gPool3p7_pool7Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0397 : BasePool := (.leaf ⟨((765, 6120, -4080), (-6936,
    -765,
    -2448), (-2448, 4080, 5661)), 0, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0398 : BasePool := (.leaf ⟨((3213,
    3060, 5916), (-5100, 5355, 0), (-4284, -4080, 4437)), 0, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0399 : BasePool := (.node gPool3p7_pool7Part0397
    gPool3p7_pool7Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0400 : BasePool := (.leaf ⟨((-7155,
    180, -1860), (1860, 1395, -7020), (180, -7260, -1395)), 0, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0401 : BasePool := (.leaf ⟨((2737, -1190,
    6766), (-3434, -6545, 238), (5950, -3230, -2975)), 1, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0402 : BasePool := (.node gPool3p7_pool7Part0400
    gPool3p7_pool7Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0403 : BasePool := (.node gPool3p7_pool7Part0399
    gPool3p7_pool7Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0404 : BasePool := (.leaf ⟨((1105, -2210, -6970), (5746,
    -4097, 2210), (-4522, -5746, 1105)), 2, 1, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0405 : BasePool := (.leaf ⟨((-1615, -5678, 4454), (-4930,
    -2465, -4930), (5270, -4046, -3247)), 3, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0406 : BasePool := (.node gPool3p7_pool7Part0404
    gPool3p7_pool7Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0407 : BasePool := (.leaf ⟨((6305, 2210, 3170), (3590,
    -1105,
    -6370), (-1430, 6970, -2015)), 1, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0408 : BasePool := (.leaf ⟨((-5455, -3130, 3890), (4930,
    -2465, 4930), (-790, 6230, 3905)), 1, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0409 : BasePool := (.node gPool3p7_pool7Part0407
    gPool3p7_pool7Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0410 : BasePool := (.node gPool3p7_pool7Part0406
    gPool3p7_pool7Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0411 : BasePool := (.node gPool3p7_pool7Part0403
    gPool3p7_pool7Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0412 : BasePool := (.node gPool3p7_pool7Part0396
    gPool3p7_pool7Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0413 : BasePool := (.leaf ⟨((1105, -7190, 1330), (7310,
    1055,
    -370), (170, 1370, 7265)), 1,
    0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0414 : BasePool := (.leaf ⟨((-5427, -4236, -2700), (3540,
    -405, -6480), (3564, -6048, 2325)), 0, 1,
    7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0415 : BasePool := (.node gPool3p7_pool7Part0413
    gPool3p7_pool7Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0416 : BasePool := (.leaf ⟨((-4131, -408, 6120), (5592,
    2781,
    3960), (-2520, 6840, -1245)), 0, 1,
    15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0417 : BasePool := (.leaf ⟨((3453, -5760, -3096), (2304,
    -2205, 6672), (-6120, -4080, 765)), 0, 2, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0418 : BasePool := (.node gPool3p7_pool7Part0416
    gPool3p7_pool7Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0419 : BasePool := (.node gPool3p7_pool7Part0415
    gPool3p7_pool7Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0420 : BasePool := (.leaf ⟨((-1539, 1080, -7152), (6840,
    2595,
    -1080), (2352, -6840,
    -1539)), 0, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0421 : BasePool := (.leaf ⟨((-6477, -3060, -1836), (1836,
    405,
    -7152), (3060, -6720,
    405)), 0, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0422 : BasePool := (.node gPool3p7_pool7Part0420
    gPool3p7_pool7Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0423 : BasePool := (.leaf ⟨((405, 7380, -240), (3060, 51,
    6732), (6720, -468,
    -3051)), 0, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0424 : BasePool := (.leaf ⟨((5441, -1462, 4790), (2630,
    -5185,
    -4570), (4262, 5066,
    -3295)), 1, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0425 : BasePool := (.node gPool3p7_pool7Part0423
    gPool3p7_pool7Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0426 : BasePool := (.node gPool3p7_pool7Part0422
    gPool3p7_pool7Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0427 : BasePool := (.node gPool3p7_pool7Part0419
    gPool3p7_pool7Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0428 : BasePool := (.leaf ⟨((5599, 982, -4730), (-4310,
    -2255,
    -5570), (-2182, 6974, -1135)), 1, 1, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0429 : BasePool := (.leaf ⟨((1055, 6110, -4030), (-2158,
    -3631,
    -6070), (-6994, 2042, 1265)), 1, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0430 : BasePool := (.node gPool3p7_pool7Part0428
    gPool3p7_pool7Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0431 : BasePool := (.leaf ⟨((1777, 5350, -4786), (-1930,
    5105, 4990), (6914, 50, 2623)), 2, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0432 : BasePool := (.leaf ⟨((2209, 3038, 6370), (6370,
    2015,
    -3170), (-3038, 6434, -2015)), 3, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0433 : BasePool := (.node gPool3p7_pool7Part0431
    gPool3p7_pool7Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0434 : BasePool := (.node gPool3p7_pool7Part0430
    gPool3p7_pool7Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0435 : BasePool := (.leaf ⟨((2735, -6854, 478),
    (5930, 2095, -3890), (3470, 1822, 6271)), 4, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0436 : BasePool := (.leaf ⟨((-5423, -4930, -986), (986,
    -2465, 6902), (-4930, 4930, 2465)), 3, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0437 : BasePool := (.node gPool3p7_pool7Part0435
    gPool3p7_pool7Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0438 : BasePool := (.leaf ⟨((765, -6120, -4080), (-6120,
    -2805, 3060), (-4080, 3060, -5355)), 0, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0439 : BasePool := (.leaf ⟨((-5355, -3060, -4080), (-3060,
    -2805, 6120), (-4080, 6120, 765)), 0, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0440 : BasePool := (.node gPool3p7_pool7Part0438
    gPool3p7_pool7Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0441 : BasePool := (.node gPool3p7_pool7Part0437
    gPool3p7_pool7Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0442 : BasePool := (.node gPool3p7_pool7Part0434
    gPool3p7_pool7Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0443 : BasePool := (.node gPool3p7_pool7Part0427
    gPool3p7_pool7Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0444 : BasePool := (.node gPool3p7_pool7Part0412
    gPool3p7_pool7Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0445 : BasePool := (.leaf ⟨((-4495, -3190, -4930), (5510,
    -145, -4930), (2030, -6670, 2465)), 1, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0446 : BasePool := (.leaf ⟨((2639, 6902, 290), (-6670,
    2465,
    2030), (1798, -986, 7105)), 1, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0447 : BasePool := (.node gPool3p7_pool7Part0445
    gPool3p7_pool7Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0448 : BasePool := (.leaf ⟨((145, -1450, -7250), (1450,
    -7105,
    1450), (-7250, -1450, 145)), 3, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0449 : BasePool := (.leaf ⟨((435,
    -5220, -5220), (7308, -435, 1044), (-1044, -5220, 5133)), 0, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0450 : BasePool := (.node gPool3p7_pool7Part0448
    gPool3p7_pool7Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0451 : BasePool := (.node gPool3p7_pool7Part0447
    gPool3p7_pool7Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0452 : BasePool := (.leaf ⟨((-4131, 6120, -408), (-408,
    -765,
    -7344), (-6120, -4080, 765)), 0, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0453 : BasePool := (.leaf ⟨((-145, 5510, -4930), (7250,
    1073,
    986), (1450, -4814, -5423)), 1, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0454 : BasePool := (.node gPool3p7_pool7Part0452
    gPool3p7_pool7Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0455 : BasePool := (.leaf ⟨((4321, 4930, 3422), (-2378,
    -2465,
    6554), (5510, -4930, 145)), 2, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0456 : BasePool := (.leaf ⟨((2431,
    6358, -2890), (-6358, 3281, 1870), (2890, 1870, 6545)), 2, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0457 : BasePool := (.node gPool3p7_pool7Part0455
    gPool3p7_pool7Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0458 : BasePool := (.node gPool3p7_pool7Part0454
    gPool3p7_pool7Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0459 : BasePool := (.node gPool3p7_pool7Part0451
    gPool3p7_pool7Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0460 : BasePool := (.leaf ⟨((1247, -7250, -754), (3190,
    -145,
    6670), (-6554, -1450, 3103)), 3, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0461 : BasePool := (.leaf ⟨((-5185, 5270, -170), (5066,
    4913,
    -2210), (-1462, -1666, -7055)), 2, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0462 : BasePool := (.node gPool3p7_pool7Part0460
    gPool3p7_pool7Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0463 : BasePool := (.leaf ⟨((-3075, -4104, -5328), (1800,
    -6147, 3696), (-6480, 240, 3555)), 0, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0464 : BasePool := (.leaf ⟨((-5661, 4080, 2448), (2448,
    -765,
    6936), (4080, 6120, -765)), 0, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0465 : BasePool := (.node gPool3p7_pool7Part0463
    gPool3p7_pool7Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0466 : BasePool := (.node gPool3p7_pool7Part0462
    gPool3p7_pool7Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0467 : BasePool := (.leaf ⟨((-4369, 5542, 2210), (442,
    -2431,
    6970), (5950, 4250, 1105)), 3, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0468 : BasePool := (.leaf ⟨((-3775, 4730, 4250), (5150,
    -625,
    5270), (3730, 5650, -2975)), 1, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0469 : BasePool := (.node gPool3p7_pool7Part0467
    gPool3p7_pool7Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0470 : BasePool := (.leaf ⟨((895, -6830, -2690), (3430,
    2785,
    -5930), (6490, -530, 3505)), 1, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0471 : BasePool := (.leaf ⟨((-5105, -3170, -4310), (-1930,
    -4465, 5570), (-4990, 4970, 2255)), 1, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0472 : BasePool := (.node gPool3p7_pool7Part0470
    gPool3p7_pool7Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0473 : BasePool := (.node gPool3p7_pool7Part0469
    gPool3p7_pool7Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0474 : BasePool := (.node gPool3p7_pool7Part0466
    gPool3p7_pool7Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0475 : BasePool := (.node gPool3p7_pool7Part0459
    gPool3p7_pool7Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0476 : BasePool := (.leaf ⟨((-1105, 6970, 2210), (-6370,
    -2015, 3170), (3590, -1430, 6305)),
    3, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0477 : BasePool := (.leaf ⟨((4725, 4500, 3480), (5076,
    -1293,
    -5220), (-2568, 5724, -3915)), 0, 4,
    8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0478 : BasePool := (.node gPool3p7_pool7Part0476
    gPool3p7_pool7Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0479 : BasePool := (.leaf ⟨((-1395, -6732, 2724), (180,
    -2805,
    -6840), (7260, -1224, 693)), 0, 5,
    2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0480 : BasePool := (.leaf ⟨((-4725, 5076, -2568), (4500,
    1293,
    -5724), (-3480, -5220, -3915)), 0, 6, 10,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0481 : BasePool := (.node gPool3p7_pool7Part0479
    gPool3p7_pool7Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0482 : BasePool := (.node gPool3p7_pool7Part0478
    gPool3p7_pool7Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0483 : BasePool := (.leaf ⟨((-405, -4620, 5760), (3540,
    4941,
    4212), (-6480, 2988, 1941)), 0,
    6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0484 : BasePool := (.leaf ⟨((-1055, -6890, 2470), (-442,
    -2431, -6970), (7306, -1142, -65)), 1, 1, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0485 : BasePool := (.node gPool3p7_pool7Part0483
    gPool3p7_pool7Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0486 : BasePool := (.leaf ⟨((-6655, 590, 3170), (-1538,
    5809,
    -4310), (-2834, -4538, -5105)), 1, 4,
    16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0487 : BasePool := (.leaf ⟨((65, 6530, -3470), (-2206,
    -3295,
    -6242), (-7058, 1090, 1919)), 2, 3, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0488 : BasePool := (.node gPool3p7_pool7Part0486
    gPool3p7_pool7Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0489 : BasePool := (.node gPool3p7_pool7Part0485
    gPool3p7_pool7Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0490 : BasePool := (.node gPool3p7_pool7Part0482
    gPool3p7_pool7Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0491 : BasePool := (.leaf ⟨((-2255, -1010, -6970), (5570,
    4223, -2414), (4310,
    -5986, -527)), 2, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0492 : BasePool := (.leaf ⟨((-4495, 3190, 4930), (-5510,
    -145,
    -4930), (-2030,
    -6670, 2465)), 4, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0493 : BasePool := (.node gPool3p7_pool7Part0491
    gPool3p7_pool7Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0494 : BasePool := (.leaf ⟨((5355, -1428, -4896), (-3060,
    -6579, -1428),
    (-4080, 3060, -5355)), 0, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0495 : BasePool := (.leaf ⟨((-5133, -1044, -5220), (-5220,
    -435, 5220),
    (-1044, 7308, -435)), 0, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0496 : BasePool := (.node gPool3p7_pool7Part0494
    gPool3p7_pool7Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0497 : BasePool := (.node gPool3p7_pool7Part0493
    gPool3p7_pool7Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0498 : BasePool := (.leaf ⟨((-4131, -408, 6120), (-6120,
    765,
    -4080), (-408, -7344, -765)), 0, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0499 : BasePool := (.leaf ⟨((51, -6732, -3060), (3060,
    2805,
    -6120),
    (6732, -1224, 2805)), 0, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0500 : BasePool := (.node gPool3p7_pool7Part0498
    gPool3p7_pool7Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0501 : BasePool := (.leaf ⟨((2805, 3060, 6120), (3060,
    -6477,
    1836),
    (6120, 1836, -3723)), 0, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0502 : BasePool := (.leaf ⟨((-765, 408, -7344), (-6120,
    -4131,
    408), (-4080,
    6120, 765)), 0, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0503 : BasePool := (.node gPool3p7_pool7Part0501
    gPool3p7_pool7Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0504 : BasePool := (.node gPool3p7_pool7Part0500
    gPool3p7_pool7Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0505 : BasePool := (.node gPool3p7_pool7Part0497
    gPool3p7_pool7Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0506 : BasePool := (.node gPool3p7_pool7Part0490
    gPool3p7_pool7Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0507 : BasePool := (.node gPool3p7_pool7Part0475
    gPool3p7_pool7Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0508 : BasePool := (.node gPool3p7_pool7Part0444
    gPool3p7_pool7Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0509 : BasePool := (.node gPool3p7_pool7Part0381
    gPool3p7_pool7Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p7_pool7Part0510 : BasePool := (.node gPool3p7_pool7Part0254
    gPool3p7_pool7Part0509)

/-- Generated certificate root. -/
noncomputable def pool7 : BasePool := gPool3p7_pool7Part0510

theorem pool7_ok : poolValid 17 29 dirs17 dirs29 pool7 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
