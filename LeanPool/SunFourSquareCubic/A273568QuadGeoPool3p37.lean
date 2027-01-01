/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p37 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool37` for the quad geo pool3p37 case. -/
noncomputable abbrev gPool3p37_pool37Part0000 : BasePool := (.leaf ⟨((385, 7370, -470), (6670,
    -145,
    3190), (3170, -590, -6655)), 3, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0001 : BasePool := (.leaf ⟨((7295, 1210, 70), (1010,
    -6305,
    3730),
    (670, -3670, -6385)), 4, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0002 : BasePool := (.node gPool3p37_pool37Part0000
    gPool3p37_pool37Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0003 : BasePool := (.leaf ⟨((1615, -6970, -1870), (-6830,
    -2095,
    1910), (-2330, 1310, -6895)), 4, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0004 : BasePool := (.leaf ⟨((-5835, -3780, -2520), (252,
    -4365,
    5964), (-4536, 4620, 3573)), 0, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0005 : BasePool := (.node gPool3p37_pool37Part0003
    gPool3p37_pool37Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0006 : BasePool := (.node gPool3p37_pool37Part0002
    gPool3p37_pool37Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0007 : BasePool := (.leaf ⟨((3285, 5220, 4080), (4356,
    -5133, 3060), (4992, 1044, -5355)), 0, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0008 : BasePool := (.leaf ⟨((4149, 4668, 3960), (132,
    -4851,
    5580), (6120, -3060, -2805)), 0, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0009 : BasePool := (.node gPool3p37_pool37Part0007
    gPool3p37_pool37Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0010 : BasePool := (.leaf ⟨((5235, 5220, 180), (-4284,
    4437,
    -4080), (-2988, 2784, 6165)), 0, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0011 : BasePool := (.leaf ⟨((-7155, -1260, -1380),
    (-1836,
    3723,
    6120), (-348, 6264, -3915)), 0, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0012 : BasePool := (.node gPool3p37_pool37Part0010
    gPool3p37_pool37Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0013 : BasePool := (.node gPool3p37_pool37Part0009
    gPool3p37_pool37Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0014 : BasePool := (.node gPool3p37_pool37Part0006
    gPool3p37_pool37Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0015 : BasePool := (.leaf ⟨((-4275, 1836,
    5748), (-4500, 3723, -4536), (-4020, -6120, -1035)), 0, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0016 : BasePool := (.leaf ⟨((-3075, 5328,
    4104), (-6480, -3555, -240), (1800, -3696, 6147)), 0, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0017 : BasePool := (.node gPool3p37_pool37Part0015
    gPool3p37_pool37Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0018 : BasePool := (.leaf ⟨((6645, 2088,
    2484), (-1080, -3915, 6180), (3060, -5916, -3213)), 0, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0019 : BasePool := (.leaf ⟨((7155, -972,
    -1596), (-180, -6645, 3240), (-1860, -3096, -6453)), 0, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0020 : BasePool := (.node gPool3p37_pool37Part0018
    gPool3p37_pool37Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0021 : BasePool := (.node gPool3p37_pool37Part0017
    gPool3p37_pool37Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0022 : BasePool := (.leaf ⟨((-1995, 3816, -6012), (-6840,
    -2763, 516), (-1980, 5700, 4275)), 0, 5, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0023 : BasePool := (.leaf ⟨((-3915, 2844, 5592), (5220,
    5133, 1044), (-3480, 4500, -4725)), 0, 5, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0024 : BasePool := (.node gPool3p37_pool37Part0022
    gPool3p37_pool37Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0025 : BasePool := (.leaf ⟨((-765, 720, -7320), (-4080,
    -6165, -180), (-6120, 4020, 1035)), 0, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0026 : BasePool := (.leaf ⟨((1025, -4270, -5950), (3850,
    5425, -3230), (6230, -2650, 2975)), 1, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0027 : BasePool := (.node gPool3p37_pool37Part0025
    gPool3p37_pool37Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0028 : BasePool := (.node gPool3p37_pool37Part0024
    gPool3p37_pool37Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0029 : BasePool := (.node gPool3p37_pool37Part0021
    gPool3p37_pool37Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0030 : BasePool := (.node gPool3p37_pool37Part0014
    gPool3p37_pool37Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0031 : BasePool := (.leaf ⟨((7135, -230, 1930), (-530,
    -7295, 1090), (1870, -1190, -7055)),
    1, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0032 : BasePool := (.leaf ⟨((-2095, 5930, 3890), (5570,
    -1135, 4730), (4390, 4270, -4145)), 1, 0,
    8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0033 : BasePool := (.node gPool3p37_pool37Part0031
    gPool3p37_pool37Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0034 : BasePool := (.leaf ⟨((-145, -1450, 7250), (-6050,
    -4145, -950), (4250, -5950, -1105)), 1,
    0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0035 : BasePool := (.leaf ⟨((2815, -2030, -6530), (5770,
    4495, 1090), (3670, -5510, 3295)), 1, 0, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0036 : BasePool := (.node gPool3p37_pool37Part0034
    gPool3p37_pool37Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0037 : BasePool := (.node gPool3p37_pool37Part0033
    gPool3p37_pool37Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0038 : BasePool := (.leaf ⟨((-2785, -3430, 5930), (6830,
    -895, 2690), (-530, 6490, 3505)), 1,
    0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0039 : BasePool := (.leaf ⟨((4655, -1330, -5590), (3430,
    6415, 1330), (4610, -3430, 4655)), 1, 0, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0040 : BasePool := (.node gPool3p37_pool37Part0038
    gPool3p37_pool37Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0041 : BasePool := (.leaf ⟨((545, -2410, 6970), (-7090,
    -2095, -170), (2030, -6670, -2465)), 2, 0, 4,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0042 : BasePool := (.leaf ⟨((-2015, -1430, -6970), (3170,
    6305, -2210), (6370, -3590, -1105)), 2, 0, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0043 : BasePool := (.node gPool3p37_pool37Part0041
    gPool3p37_pool37Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0044 : BasePool := (.node gPool3p37_pool37Part0040
    gPool3p37_pool37Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0045 : BasePool := (.node gPool3p37_pool37Part0037
    gPool3p37_pool37Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0046 : BasePool := (.leaf ⟨((-4655, 1630, 5510), (5270,
    -1615, 4930), (2290, 7030,
    -145)), 2, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0047 : BasePool := (.leaf ⟨((3505, 5710, -3130), (5510,
    -4495, -2030), (-3470, -1370,
    -6385)), 2, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0048 : BasePool := (.node gPool3p37_pool37Part0046
    gPool3p37_pool37Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0049 : BasePool := (.leaf ⟨((-1855, -7150, -350), (6650,
    -1855, 2650), (-2650, 350,
    6895)), 2, 0, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0050 : BasePool := (.leaf ⟨((385, -7370, 470), (-6670,
    -145,
    3190), (-3170, -590, -6655)),
    2, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0051 : BasePool := (.node gPool3p37_pool37Part0049
    gPool3p37_pool37Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0052 : BasePool := (.node gPool3p37_pool37Part0048
    gPool3p37_pool37Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0053 : BasePool := (.leaf ⟨((145, -230, -7390), (6670,
    -3185, 230), (-3190, -6670,
    145)), 2, 0, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0054 : BasePool := (.leaf ⟨((4465, 1930, 5570), (3170,
    5105,
    -4310), (-4970, 4990, 2255)),
    2, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0055 : BasePool := (.node gPool3p37_pool37Part0053
    gPool3p37_pool37Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0056 : BasePool := (.leaf ⟨((5425, 3230, 3850), (2650,
    2975,
    -6230), (-4270, 5950, 1025)),
    3, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0057 : BasePool := (.leaf ⟨((2095, 2570, 6610), (-5230,
    5215, -370), (-4790, -4570, 3295)), 3, 0,
    7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0058 : BasePool := (.node gPool3p37_pool37Part0056
    gPool3p37_pool37Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0059 : BasePool := (.node gPool3p37_pool37Part0055
    gPool3p37_pool37Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0060 : BasePool := (.node gPool3p37_pool37Part0052
    gPool3p37_pool37Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0061 : BasePool := (.node gPool3p37_pool37Part0045
    gPool3p37_pool37Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0062 : BasePool := (.node gPool3p37_pool37Part0030
    gPool3p37_pool37Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0063 : BasePool := (.leaf ⟨((-145, 6670, -3190), (7370,
    385,
    470),
    (590, -3170, -6655)), 3, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0064 : BasePool := (.leaf ⟨((-3775, -5150, -3730),
    (-4730,
    -625, 5650),
    (-4250, 5270, -2975)), 3, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0065 : BasePool := (.node gPool3p37_pool37Part0063
    gPool3p37_pool37Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0066 : BasePool := (.leaf ⟨((-1105, -3590, -6370),
    (-2210,
    6305,
    -3170), (6970, 1430, -2015)), 3, 0, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0067 : BasePool := (.leaf ⟨((-5185, -5270, -170), (670,
    -895, 7310),
    (-5230, 5110, 1105)), 4, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0068 : BasePool := (.node gPool3p37_pool37Part0066
    gPool3p37_pool37Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0069 : BasePool := (.node gPool3p37_pool37Part0065
    gPool3p37_pool37Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0070 : BasePool := (.leaf ⟨((-895, -7310, 670), (-5110,
    1105,
    5230), (-5270, 170, -5185)), 4, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0071 : BasePool := (.leaf ⟨((-2095, -5930, -3890),
    (-5570,
    -1135,
    4730), (-4390, 4270, -4145)), 4, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0072 : BasePool := (.node gPool3p37_pool37Part0070
    gPool3p37_pool37Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0073 : BasePool := (.leaf ⟨((3505, 530, -6490), (-5930,
    -2785, -3430), (-2690, 6830, -895)), 4, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0074 : BasePool := (.leaf ⟨((-3295, 6610, 370), (4790,
    2095,
    5230), (4570, 2570, -5215)), 4, 0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0075 : BasePool := (.node gPool3p37_pool37Part0073
    gPool3p37_pool37Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0076 : BasePool := (.node gPool3p37_pool37Part0072
    gPool3p37_pool37Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0077 : BasePool := (.node gPool3p37_pool37Part0069
    gPool3p37_pool37Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0078 : BasePool := (.leaf ⟨((-145, -7250,
    1450), (6250, -895, -3850), (3950, 1150, 6145)), 4, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0079 : BasePool := (.leaf ⟨((-2305, -6110, -3470),
    (-4010, -1855, 5930), (-5770, 3730, -2735)), 4, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0080 : BasePool := (.node gPool3p37_pool37Part0078
    gPool3p37_pool37Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0081 : BasePool := (.leaf ⟨((2589, 5040,
    -4752), (6480, -3555, -240), (-2448, -4080, -5661)), 0, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0082 : BasePool := (.leaf ⟨((-117, -7380,
    456), (1044, 435, 7308), (-7320, 180, 1035)), 0, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0083 : BasePool := (.node gPool3p37_pool37Part0081
    gPool3p37_pool37Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0084 : BasePool := (.node gPool3p37_pool37Part0080
    gPool3p37_pool37Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0085 : BasePool := (.leaf ⟨((3213,
    -3780, -5484), (-4284, -5835, 1512), (-5100, 2520, -4725)), 0, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0086 : BasePool := (.leaf ⟨((3213,
    1380, 6516), (5916, -3915, -2088), (3060, 6120, -2805)), 0, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0087 : BasePool := (.node gPool3p37_pool37Part0085
    gPool3p37_pool37Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0088 : BasePool := (.leaf ⟨((2421, 3372, -6120), (1428,
    -6579, -3060), (-6840, -180, -2805)), 0, 4, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0089 : BasePool := (.leaf ⟨((-3939, -2448, -5760), (2448,
    5661, -4080), (5760, -4080, -2205)), 0, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0090 : BasePool := (.node gPool3p37_pool37Part0088
    gPool3p37_pool37Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0091 : BasePool := (.node gPool3p37_pool37Part0087
    gPool3p37_pool37Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0092 : BasePool := (.node gPool3p37_pool37Part0084
    gPool3p37_pool37Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0093 : BasePool := (.node gPool3p37_pool37Part0077
    gPool3p37_pool37Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0094 : BasePool := (.leaf ⟨((3915, -6120, 1380), (-6264,
    -3723, 1260), (-348, -1836,
    -7155)), 0, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0095 : BasePool := (.leaf ⟨((2595, 3240, 6120), (-4824,
    -3843, 4080), (4968, -5424, 765)),
    0, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0096 : BasePool := (.node gPool3p37_pool37Part0094
    gPool3p37_pool37Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0097 : BasePool := (.leaf ⟨((-819, -7308, 780), (-5292,
    1131, 5040), (-5100, 0, -5355)), 0,
    4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0098 : BasePool := (.leaf ⟨((-3243, -1476, -6480), (-540,
    7245, -1380), (6624, -132, -3285)), 0, 4, 7,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0099 : BasePool := (.node gPool3p37_pool37Part0097
    gPool3p37_pool37Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0100 : BasePool := (.node gPool3p37_pool37Part0096
    gPool3p37_pool37Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0101 : BasePool := (.leaf ⟨((3837, -3816, -5040), (6120,
    765, 4080), (-1584, -6288, 3555)),
    0, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0102 : BasePool := (.leaf ⟨((-6435, 3480, 1080), (-2136,
    -1827, -6840), (-2952, -6264, 2595)), 0,
    4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0103 : BasePool := (.node gPool3p37_pool37Part0101
    gPool3p37_pool37Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0104 : BasePool := (.leaf ⟨((765, 4080, 6120), (5424,
    3843,
    -3240), (-4968, 4824, -2595)), 0,
    4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0105 : BasePool := (.leaf ⟨((3189, -6552, 1260), (-6552,
    -3339, -780), (1260, -780, -7245)), 0, 4, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0106 : BasePool := (.node gPool3p37_pool37Part0104
    gPool3p37_pool37Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0107 : BasePool := (.node gPool3p37_pool37Part0103
    gPool3p37_pool37Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0108 : BasePool := (.node gPool3p37_pool37Part0100
    gPool3p37_pool37Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0109 : BasePool := (.leaf ⟨((6165, -4020, -720), (-3156,
    -5517, 3780), (-2592,
    -2844, -6315)), 0, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0110 : BasePool := (.leaf ⟨((1269, 2508, -6840), (2508,
    -6669, -1980), (-6840,
    -1980, -1995)), 0, 4, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0111 : BasePool := (.node gPool3p37_pool37Part0109
    gPool3p37_pool37Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0112 : BasePool := (.leaf ⟨((5133, -1044, 5220), (4500,
    4725, -3480),
    (-2844, 5592, 3915)), 0, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0113 : BasePool := (.leaf ⟨((405, -7152, -1836), (6720,
    -405, 3060), (-3060,
    -1836, 6477)), 0, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0114 : BasePool := (.node gPool3p37_pool37Part0112
    gPool3p37_pool37Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0115 : BasePool := (.node gPool3p37_pool37Part0111
    gPool3p37_pool37Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0116 : BasePool := (.leaf ⟨((6435, -2952, -2136), (-1080,
    2595,
    -6840), (3480, 6264, 1827)), 0, 5, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0117 : BasePool := (.leaf ⟨((-5835, 4536, -252), (2520,
    3573, 5964),
    (3780, 4620, -4365)), 0, 5, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0118 : BasePool := (.node gPool3p37_pool37Part0116
    gPool3p37_pool37Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0119 : BasePool := (.leaf ⟨((-4725, -1044, -5592),
    (-4500,
    5133,
    2844), (3480, 5220, -3915)), 0, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0120 : BasePool := (.leaf ⟨((-405, 4236, 6048), (-3540,
    -5427, 3564),
    (6480, -2700, 2325)), 0, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0121 : BasePool := (.node gPool3p37_pool37Part0119
    gPool3p37_pool37Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0122 : BasePool := (.node gPool3p37_pool37Part0118
    gPool3p37_pool37Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0123 : BasePool := (.node gPool3p37_pool37Part0115
    gPool3p37_pool37Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0124 : BasePool := (.node gPool3p37_pool37Part0108
    gPool3p37_pool37Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0125 : BasePool := (.node gPool3p37_pool37Part0093
    gPool3p37_pool37Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0126 : BasePool := (.node gPool3p37_pool37Part0062
    gPool3p37_pool37Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0127 : BasePool := (.leaf ⟨((-4725, -2568, 5076), (3480,
    3915, 5220), (-4500, 5724, -1293)), 0, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0128 : BasePool := (.leaf ⟨((-2595, -1080, -6840),
    (-6840,
    1539, 2352), (1080, 7152, -1539)), 0, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0129 : BasePool := (.node gPool3p37_pool37Part0127
    gPool3p37_pool37Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0130 : BasePool := (.leaf ⟨((5355, -1428, 4896), (780,
    7245,
    1260), (-5040, -396, 5397)), 0, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0131 : BasePool := (.leaf ⟨((435, -4572, 5796), (-5220,
    3915, 3480), (-5220, -4296, -2997)), 0, 6, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0132 : BasePool := (.node gPool3p37_pool37Part0130
    gPool3p37_pool37Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0133 : BasePool := (.node gPool3p37_pool37Part0129
    gPool3p37_pool37Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0134 : BasePool := (.leaf ⟨((-3915, -348, 6264), (-6180,
    1485, -3780), (-1080, -7236, -1077)), 0, 6, 7,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0135 : BasePool := (.leaf ⟨((2325, 3564, 6048), (-2700,
    -5427, 4236), (6480, -3540, -405)), 0, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0136 : BasePool := (.node gPool3p37_pool37Part0134
    gPool3p37_pool37Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0137 : BasePool := (.leaf ⟨((435, 7308, -1044), (180,
    1035,
    7320), (7380, -456, -117)), 0, 6, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0138 : BasePool := (.leaf ⟨((-3555, -6480, 240), (-5040,
    2589, -4752), (4080, -2448, -5661)), 0, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0139 : BasePool := (.node gPool3p37_pool37Part0137
    gPool3p37_pool37Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0140 : BasePool := (.node gPool3p37_pool37Part0136
    gPool3p37_pool37Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0141 : BasePool := (.node gPool3p37_pool37Part0133
    gPool3p37_pool37Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0142 : BasePool := (.leaf ⟨((-405, -5760, -4620), (-6480,
    -1941, 2988), (-3540, 4212,
    -4941)), 0, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0143 : BasePool := (.leaf ⟨((5355, -1428, -4896), (780,
    7245, -1260), (5040, 396, 5397)),
    0, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0144 : BasePool := (.node gPool3p37_pool37Part0142
    gPool3p37_pool37Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0145 : BasePool := (.leaf ⟨((435, -7308, 1044), (-180,
    1035,
    7320), (-7380, -456, -117)),
    0, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0146 : BasePool := (.leaf ⟨((5599, -1190, -4682), (-2918,
    -6545, -1826), (-3850, 3230, -5425)), 1,
    3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0147 : BasePool := (.node gPool3p37_pool37Part0145
    gPool3p37_pool37Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0148 : BasePool := (.node gPool3p37_pool37Part0144
    gPool3p37_pool37Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0149 : BasePool := (.leaf ⟨((-3695, -2270, -5990),
    (-2546,
    -5825, 3778), (-5878, 3950,
    2129)), 1, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0150 : BasePool := (.leaf ⟨((719, 5150, 5258), (7358,
    -625,
    -394), (170, 5270, -5185)), 1,
    3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0151 : BasePool := (.node gPool3p37_pool37Part0149
    gPool3p37_pool37Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0152 : BasePool := (.leaf ⟨((-2207, 6490, -2774), (-3130,
    -3505, -5710), (-6326, -530, 3793)),
    1, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0153 : BasePool := (.leaf ⟨((-5455, 3470, 3590), (-4094,
    -65, -6158), (-2858, -6530, 1969)), 1, 3,
    11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0154 : BasePool := (.node gPool3p37_pool37Part0152
    gPool3p37_pool37Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0155 : BasePool := (.node gPool3p37_pool37Part0151
    gPool3p37_pool37Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0156 : BasePool := (.node gPool3p37_pool37Part0148
    gPool3p37_pool37Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0157 : BasePool := (.node gPool3p37_pool37Part0141
    gPool3p37_pool37Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0158 : BasePool := (.leaf ⟨((3361, 6550, -698), (6298,
    -3425, -1814),
    (-1930, 230, -7135)), 1, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0159 : BasePool := (.leaf ⟨((2975, 3230, -5950), (3394,
    -6335, -1742),
    (-5858, -2030, -4031)), 1, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0160 : BasePool := (.node gPool3p37_pool37Part0158
    gPool3p37_pool37Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0161 : BasePool := (.leaf ⟨((2737, -230, -6866), (-1190,
    -7295,
    -230), (-6766, 1190, -2737)), 1, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0162 : BasePool := (.leaf ⟨((4655, 5510, -1630), (-2842,
    4031,
    5510), (4994, -2842, 4655)), 1, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0163 : BasePool := (.node gPool3p37_pool37Part0161
    gPool3p37_pool37Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0164 : BasePool := (.node gPool3p37_pool37Part0160
    gPool3p37_pool37Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0165 : BasePool := (.leaf ⟨((-3983, 94, -6230), (1406,
    7217, -790), (6070, -1610, -3905)), 1, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0166 : BasePool := (.leaf ⟨((-6239, -398, -3950), (-1870,
    6785,
    2270), (3502, 2914, -5825)), 1, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0167 : BasePool := (.node gPool3p37_pool37Part0165
    gPool3p37_pool37Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0168 : BasePool := (.leaf ⟨((4145, -1450, -5950), (2870,
    -5887, 3434), (-5410, -4234, -2737)), 1, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0169 : BasePool := (.leaf ⟨((2815, -6398, -2414), (2030,
    -1711, 6902), (-6530, -3290, 1105)), 1, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0170 : BasePool := (.node gPool3p37_pool37Part0168
    gPool3p37_pool37Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0171 : BasePool := (.node gPool3p37_pool37Part0167
    gPool3p37_pool37Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0172 : BasePool := (.node gPool3p37_pool37Part0164
    gPool3p37_pool37Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0173 : BasePool := (.leaf ⟨((-3185,
    -3818, -5474), (-230, -5999, 4318), (-6670, 2030, 2465)), 1, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0174 : BasePool := (.leaf ⟨((1745, -2134,
    -6862), (4730, -4975, 2750), (-5410, -5038, 191)), 1, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0175 : BasePool := (.node gPool3p37_pool37Part0173
    gPool3p37_pool37Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0176 : BasePool := (.leaf ⟨((4655,
    -2002, -5386), (2290, -5711, 4102), (-5270, -4250, -2975)), 1, 5, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0177 : BasePool := (.leaf ⟨((6655,
    -1538, -2834), (-590, 5809, -4538), (3170, 4310, 5105)), 1, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0178 : BasePool := (.node gPool3p37_pool37Part0176
    gPool3p37_pool37Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0179 : BasePool := (.node gPool3p37_pool37Part0175
    gPool3p37_pool37Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0180 : BasePool := (.leaf ⟨((-895, 6638, 3134), (-2690,
    2641, -6362), (-6830, -1910, 2095)), 1, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0181 : BasePool := (.leaf ⟨((-4895, 106, 5542), (-4730,
    3775, -4250), (-2890, -6358, -2431)), 1, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0182 : BasePool := (.node gPool3p37_pool37Part0180
    gPool3p37_pool37Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0183 : BasePool := (.leaf ⟨((-2095, -4390, 5570), (-2410,
    5903, 3746), (-6670, -754, -3103)), 1, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0184 : BasePool := (.leaf ⟨((-4495, -406, 5858), (-5270,
    -2975, -4250), (2590, -6758, 1519)), 1, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0185 : BasePool := (.node gPool3p37_pool37Part0183
    gPool3p37_pool37Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0186 : BasePool := (.node gPool3p37_pool37Part0182
    gPool3p37_pool37Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0187 : BasePool := (.node gPool3p37_pool37Part0179
    gPool3p37_pool37Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0188 : BasePool := (.node gPool3p37_pool37Part0172
    gPool3p37_pool37Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0189 : BasePool := (.node gPool3p37_pool37Part0157
    gPool3p37_pool37Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0190 : BasePool := (.leaf ⟨((1855, 6910, -1870), (6962,
    -2191, -1190), (-1666,
    -1462, -7055)), 2, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0191 : BasePool := (.leaf ⟨((-6815, -2030, 2030), (1778,
    1121, 7090), (-2254, 7022,
    -545)), 2, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0192 : BasePool := (.node gPool3p37_pool37Part0190
    gPool3p37_pool37Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0193 : BasePool := (.leaf ⟨((1615, 4930, 5270), (5522,
    -4321, 2350), (4646, 3422,
    -4625)), 2, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0194 : BasePool := (.leaf ⟨((4591, -2738, -5110), (3730,
    6385, -70), (4438, -2534, 5345)),
    2, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0195 : BasePool := (.node gPool3p37_pool37Part0193
    gPool3p37_pool37Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0196 : BasePool := (.node gPool3p37_pool37Part0192
    gPool3p37_pool37Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0197 : BasePool := (.leaf ⟨((-1615, 5270, 4930), (-6602,
    961, -3190), (-2914,
    -5098, 4495)), 2, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0198 : BasePool := (.leaf ⟨((-5887, -4234, 1450), (3434,
    -2737, 5950), (-2870, 5410,
    4145)), 2, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0199 : BasePool := (.node gPool3p37_pool37Part0197
    gPool3p37_pool37Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0200 : BasePool := (.leaf ⟨((3905, -6202, -986), (-1610,
    -2111, 6902), (-6070,
    -3430, -2465)), 2, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0201 : BasePool := (.leaf ⟨((-3695, -1778, -6154),
    (-1490,
    -6671, 2822), (-6230,
    2650, 2975)), 2, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0202 : BasePool := (.node gPool3p37_pool37Part0200
    gPool3p37_pool37Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0203 : BasePool := (.node gPool3p37_pool37Part0199
    gPool3p37_pool37Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0204 : BasePool := (.node gPool3p37_pool37Part0196
    gPool3p37_pool37Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0205 : BasePool := (.leaf ⟨((145, -5510, -4930), (6250,
    -2543,
    3026), (-3950, -4226, 4607)), 2, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0206 : BasePool := (.leaf ⟨((-5105, 3250, 4250), (-5150,
    -4577,
    -2686), (1450, -4814, 5423)), 2, 5, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0207 : BasePool := (.node gPool3p37_pool37Part0205
    gPool3p37_pool37Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0208 : BasePool := (.leaf ⟨((-2095, -6970, -1310),
    (-2570,
    -527, 6914), (-6610, 2414, -2273)), 2, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0209 : BasePool := (.leaf ⟨((-2095, 6854, 1822), (-5930,
    -2735,
    3470), (3890, -478, 6271)), 2, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0210 : BasePool := (.node gPool3p37_pool37Part0208
    gPool3p37_pool37Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0211 : BasePool := (.node gPool3p37_pool37Part0207
    gPool3p37_pool37Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0212 : BasePool := (.leaf ⟨((1055, 698, -7286), (-4090,
    6161, -2), (6070, 4030, 1265)), 2, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0213 : BasePool := (.leaf ⟨((2095, 2410, -6670), (-4390,
    5903,
    754), (5570, 3746, 3103)), 2, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0214 : BasePool := (.node gPool3p37_pool37Part0212
    gPool3p37_pool37Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0215 : BasePool := (.leaf ⟨((3425, -6298, -1814), (-6550,
    -3361,
    -698), (-230, 1930, -7135)), 2, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0216 : BasePool := (.leaf ⟨((-5425, 5018, 274), (2650,
    3199,
    -6118),
    (-4270, -4390, -4145)), 2, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0217 : BasePool := (.node gPool3p37_pool37Part0215
    gPool3p37_pool37Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0218 : BasePool := (.node gPool3p37_pool37Part0214
    gPool3p37_pool37Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0219 : BasePool := (.node gPool3p37_pool37Part0211
    gPool3p37_pool37Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0220 : BasePool := (.node gPool3p37_pool37Part0204
    gPool3p37_pool37Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0221 : BasePool := (.leaf ⟨((625, 958,
    -7306), (-5650, 4769, 142), (4730, 5570, 1135)), 2, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0222 : BasePool := (.leaf ⟨((2977, 6110, 2914),
    (6110, -1055, -4030), (-2914, 4030, -5473)), 3, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0223 : BasePool := (.node gPool3p37_pool37Part0221
    gPool3p37_pool37Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0224 : BasePool := (.leaf ⟨((4927, 3470,
    -4286), (-2690, -3505, -5930), (-4814, 5510, -1073)), 3, 3, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0225 : BasePool := (.leaf ⟨((385, 3170,
    6670), (5614, -4465, 1798), (4798, 4970, -2639)), 3, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0226 : BasePool := (.node gPool3p37_pool37Part0224
    gPool3p37_pool37Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0227 : BasePool := (.node gPool3p37_pool37Part0223
    gPool3p37_pool37Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0228 : BasePool := (.leaf ⟨((1393, -7090, -1574), (4130,
    -545, 6110), (-5974, -2030, 3857)), 3, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0229 : BasePool := (.leaf ⟨((2737, -6766, -1190), (-6866,
    -2737, -230), (-230, 1190, -7295)), 3, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0230 : BasePool := (.node gPool3p37_pool37Part0228
    gPool3p37_pool37Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0231 : BasePool := (.leaf ⟨((4831, -3058, 4690), (5410,
    4145, -2870), (-1442, 5306, 4945)), 3, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0232 : BasePool := (.leaf ⟨((-3263, -1066, 6550), (6634,
    -337, 3250), (-170, 7310, 1105)), 3, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0233 : BasePool := (.node gPool3p37_pool37Part0231
    gPool3p37_pool37Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0234 : BasePool := (.node gPool3p37_pool37Part0230
    gPool3p37_pool37Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0235 : BasePool := (.node gPool3p37_pool37Part0227
    gPool3p37_pool37Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0236 : BasePool := (.leaf ⟨((-4945, -5474, 518), (-2030,
    2465, 6670), (-5110, 4318, -3151)), 3, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0237 : BasePool := (.leaf ⟨((4145, -782, 6074), (3890,
    6001,
    -1882), (-4730, 4250, 3775)), 3, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0238 : BasePool := (.node gPool3p37_pool37Part0236
    gPool3p37_pool37Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0239 : BasePool := (.leaf ⟨((-5105, -3250, -4250), (5150,
    -4577, -2686), (-1450, -4814, 5423)), 3, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0240 : BasePool := (.leaf ⟨((-5425, -5018, -274), (-2650,
    3199, -6118), (4270, -4390, -4145)), 3, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0241 : BasePool := (.node gPool3p37_pool37Part0239
    gPool3p37_pool37Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0242 : BasePool := (.node gPool3p37_pool37Part0238
    gPool3p37_pool37Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0243 : BasePool := (.leaf ⟨((5185, 2822, -4454), (-4570,
    5521, -1822), (2630, 4030, 5615)), 3, 5,
    10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0244 : BasePool := (.leaf ⟨((2975, 238, -6766), (-5650,
    4159, -2338), (3730, 6110, 1855)), 3, 5, 11,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0245 : BasePool := (.node gPool3p37_pool37Part0243
    gPool3p37_pool37Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0246 : BasePool := (.leaf ⟨((-145, -7370, 590), (-1450,
    607,
    7226), (-7250, 26, -1457)), 3, 5, 11,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0247 : BasePool := (.leaf ⟨((-4255, -2606, -5458),
    (-5630,
    4145, 2410), (2210, 5542, -4369)), 3, 5, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0248 : BasePool := (.node gPool3p37_pool37Part0246
    gPool3p37_pool37Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0249 : BasePool := (.node gPool3p37_pool37Part0245
    gPool3p37_pool37Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0250 : BasePool := (.node gPool3p37_pool37Part0242
    gPool3p37_pool37Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0251 : BasePool := (.node gPool3p37_pool37Part0235
    gPool3p37_pool37Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0252 : BasePool := (.node gPool3p37_pool37Part0220
    gPool3p37_pool37Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0253 : BasePool := (.node gPool3p37_pool37Part0189
    gPool3p37_pool37Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0254 : BasePool := (.node gPool3p37_pool37Part0126
    gPool3p37_pool37Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0255 : BasePool := (.leaf ⟨((-1105, -4250, -5950),
    (5110, -4753, 2446), (-5230, -3746, 3647)), 3, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0256 : BasePool := (.leaf ⟨((335, -6914, -2602), (2270,
    2575, -6550), (7030, -502, 2239)), 3, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0257 : BasePool := (.node gPool3p37_pool37Part0255
    gPool3p37_pool37Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0258 : BasePool := (.leaf ⟨((-1745, -7030, -1490),
    (2410, -2017, 6694), (-6770, 1094, 2767)), 3, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0259 : BasePool := (.leaf ⟨((4895, 5518, -526), (-3410,
    3551, 5518), (4370, -3410, 4895)), 3, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0260 : BasePool := (.node gPool3p37_pool37Part0258
    gPool3p37_pool37Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0261 : BasePool := (.node gPool3p37_pool37Part0257
    gPool3p37_pool37Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0262 : BasePool := (.leaf ⟨((-1615, 2686,
    6698), (1870, 6785, -2270), (-6970, 1198, -2161)), 3, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0263 : BasePool := (.leaf ⟨((-5279, 1610,
    4922), (-4922, -3745, -4054), (1610, -6170, 3745)), 4, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0264 : BasePool := (.node gPool3p37_pool37Part0262
    gPool3p37_pool37Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0265 : BasePool := (.leaf ⟨((6641,
    3190, -638), (2662, -4495, 5234), (1870, -4930, -5185)), 4, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0266 : BasePool := (.leaf ⟨((3311, -1670,
    -6398), (3802, 6335, 314), (5410, -3430, 3695)), 4, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0267 : BasePool := (.node gPool3p37_pool37Part0265
    gPool3p37_pool37Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0268 : BasePool := (.node gPool3p37_pool37Part0264
    gPool3p37_pool37Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0269 : BasePool := (.node gPool3p37_pool37Part0261
    gPool3p37_pool37Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0270 : BasePool := (.leaf ⟨((5809, 590, 4538), (1538,
    6655,
    -2834), (-4310, 3170, 5105)), 4, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0271 : BasePool := (.leaf ⟨((2465,
    4930, 4930), (-3106, -3905, 5458), (6242, -3890, 769)), 4, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0272 : BasePool := (.node gPool3p37_pool37Part0270
    gPool3p37_pool37Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0273 : BasePool := (.leaf ⟨((-5215, 4318, 2974), (4130,
    799,
    6082), (3230, 5950, -2975)), 4, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0274 : BasePool := (.leaf ⟨((5105,
    3250, -4250), (-50, 5903, 4454), (5350, -3046, 4097)), 4, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0275 : BasePool := (.node gPool3p37_pool37Part0273
    gPool3p37_pool37Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0276 : BasePool := (.node gPool3p37_pool37Part0272
    gPool3p37_pool37Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0277 : BasePool := (.leaf ⟨((1135, -142, -7306), (-5570,
    4769, -958), (4730, 5650, 625)), 4, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0278 : BasePool := (.leaf ⟨((3695,
    -6386, 502), (4930, 2465, -4930), (4090, 2798, 5489)), 4, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0279 : BasePool := (.node gPool3p37_pool37Part0277
    gPool3p37_pool37Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0280 : BasePool := (.leaf ⟨((-1055,
    -4030, 6110), (4030, -5473, -2914), (6110, 2914, 2977)), 4, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0281 : BasePool := (.leaf ⟨((1745, 2134,
    6862), (-4730, -4975, 2750), (5410, -5038, 191)), 4, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0282 : BasePool := (.node gPool3p37_pool37Part0280
    gPool3p37_pool37Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0283 : BasePool := (.node gPool3p37_pool37Part0279
    gPool3p37_pool37Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0284 : BasePool := (.node gPool3p37_pool37Part0276
    gPool3p37_pool37Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0285 : BasePool := (.node gPool3p37_pool37Part0269
    gPool3p37_pool37Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0286 : BasePool := (.leaf ⟨((4655, 2002, 5386), (-2290,
    -5711, 4102), (5270, -4250, -2975)), 4, 5, 15,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0287 : BasePool := (.leaf ⟨((2465, -6914, 898), (4930,
    1055,
    -5410), (4930, 2402, 4961)), 4, 5, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0288 : BasePool := (.node gPool3p37_pool37Part0286
    gPool3p37_pool37Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0289 : BasePool := (.leaf ⟨((5825, -554, 4522), (-230,
    7295,
    1190), (-4550, -1078, 5729)), 4, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0290 : BasePool := (.leaf ⟨((3905, -6230, 790), (-6070,
    -3983, -1406), (1610, 94, -7217)), 4, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0291 : BasePool := (.node gPool3p37_pool37Part0289
    gPool3p37_pool37Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0292 : BasePool := (.node gPool3p37_pool37Part0288
    gPool3p37_pool37Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0293 : BasePool := (.leaf ⟨((65, 3142, 6694), (-2470,
    6319,
    -2942), (-6970, -2210, 1105)), 4, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0294 : BasePool := (.leaf ⟨((-145, -7370, -590), (-1450,
    607, -7226), (7250, -26, -1457)), 4, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0295 : BasePool := (.node gPool3p37_pool37Part0293
    gPool3p37_pool37Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0296 : BasePool := (.leaf ⟨((-2975, -6574, -1618),
    (-3230,
    -175, 6650), (-5950, 3382, -2801)), 4, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0297 : BasePool := (.leaf ⟨((5355, 0, -5100), (-4080,
    -4437,
    -4284), (-3060, 5916, -3213)), 0, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0298 : BasePool := (.node gPool3p37_pool37Part0296
    gPool3p37_pool37Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0299 : BasePool := (.node gPool3p37_pool37Part0295
    gPool3p37_pool37Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0300 : BasePool := (.node gPool3p37_pool37Part0292
    gPool3p37_pool37Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0301 : BasePool := (.leaf ⟨((145, 1450, -7250), (6670,
    3103,
    754), (3190, -6554, -1247)), 1,
    5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0302 : BasePool := (.leaf ⟨((-145, 7250, -1450), (5510,
    1073, 4814), (4930, -986, -5423)), 1, 5, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0303 : BasePool := (.node gPool3p37_pool37Part0301
    gPool3p37_pool37Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0304 : BasePool := (.leaf ⟨((-145, -5510, -4930), (3190,
    -4495, 4930), (-6670, -2030, 2465)), 3, 0,
    4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0305 : BasePool := (.leaf ⟨((2465, 4930, -4930), (-2030,
    -4495, -5510), (-6670, 3190, -145)), 3, 0, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0306 : BasePool := (.node gPool3p37_pool37Part0304
    gPool3p37_pool37Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0307 : BasePool := (.node gPool3p37_pool37Part0303
    gPool3p37_pool37Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0308 : BasePool := (.leaf ⟨((4415, -5930, -170), (5630,
    4255, -2210), (1870, 1190, 7055)), 4,
    0, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0309 : BasePool := (.leaf ⟨((-6145, 3850, 1450), (1150,
    -895, 7250), (3950, 6250, 145)), 4, 0, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0310 : BasePool := (.node gPool3p37_pool37Part0308
    gPool3p37_pool37Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0311 : BasePool := (.leaf ⟨((6895, -1910, -1870), (-1310,
    2095, -6970), (2330, 6830, 1615)), 2, 0, 1,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0312 : BasePool := (.leaf ⟨((2465, -170, 6970), (-6670,
    2095, 2410), (-2030, -7090, 545)), 4, 0, 7,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0313 : BasePool := (.node gPool3p37_pool37Part0311
    gPool3p37_pool37Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0314 : BasePool := (.node gPool3p37_pool37Part0310
    gPool3p37_pool37Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0315 : BasePool := (.node gPool3p37_pool37Part0307
    gPool3p37_pool37Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0316 : BasePool := (.node gPool3p37_pool37Part0300
    gPool3p37_pool37Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0317 : BasePool := (.node gPool3p37_pool37Part0285
    gPool3p37_pool37Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0318 : BasePool := (.leaf ⟨((-7155, -348, 1836), (1380,
    3915, 6120),
    (-1260, 6264, -3723)), 0, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0319 : BasePool := (.leaf ⟨((-1395, 5700, 4500), (-7260,
    -981, -1008), (-180,
    -4608, 5781)), 0, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0320 : BasePool := (.node gPool3p37_pool37Part0318
    gPool3p37_pool37Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0321 : BasePool := (.leaf ⟨((3915, 4776, 4068), (3480,
    -5643, 3276), (5220,
    180, -5235)), 0, 5, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0322 : BasePool := (.leaf ⟨((1035, 4248, 5964), (-6120,
    -2805, 3060), (4020, -5364,
    3123)), 0, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0323 : BasePool := (.node gPool3p37_pool37Part0321
    gPool3p37_pool37Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0324 : BasePool := (.node gPool3p37_pool37Part0320
    gPool3p37_pool37Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0325 : BasePool := (.leaf ⟨((-3915, -2844, -5592),
    (-5220,
    5133, 1044),
    (3480, 4500, -4725)), 0, 5, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0326 : BasePool := (.leaf ⟨((765, 4968, 5424), (6120,
    2595,
    -3240), (-4080,
    4824, -3843)), 0, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0327 : BasePool := (.node gPool3p37_pool37Part0325
    gPool3p37_pool37Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0328 : BasePool := (.leaf ⟨((2095, 6670, 2410), (-5570,
    3103, -3746),
    (-4390, -754, 5903)), 1, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0329 : BasePool := (.leaf ⟨((-895, 7250, -1150), (-6830,
    -1247, -2546),
    (-2690, 754, 6847)), 1, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0330 : BasePool := (.node gPool3p37_pool37Part0328
    gPool3p37_pool37Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0331 : BasePool := (.node gPool3p37_pool37Part0327
    gPool3p37_pool37Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0332 : BasePool := (.node gPool3p37_pool37Part0324
    gPool3p37_pool37Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0333 : BasePool := (.leaf ⟨((1105, 5110, 5230),
    (-4250, 4753, -3746), (-5950, -2446, 3647)), 1, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0334 : BasePool := (.leaf ⟨((895, 670, 7310), (-7250,
    -1073, 986), (1150, -7286, 527)), 2, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0335 : BasePool := (.node gPool3p37_pool37Part0333
    gPool3p37_pool37Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0336 : BasePool := (.leaf ⟨((3295, -3670, -5510), (-4790,
    2927, -4814), (4570, 5714, -1073)), 3, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0337 : BasePool := (.leaf ⟨((4255, 518, -6026), (-1610,
    7199,
    -518), (5830, 1610, 4255)), 3, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0338 : BasePool := (.node gPool3p37_pool37Part0336
    gPool3p37_pool37Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0339 : BasePool := (.node gPool3p37_pool37Part0335
    gPool3p37_pool37Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0340 : BasePool := (.leaf ⟨((145, -2290, -7030), (7250,
    1423, -314), (1450, -6886, 2273)), 4, 6, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0341 : BasePool := (.leaf ⟨((-1615, -5270, 4930), (1870,
    -5185,
    -4930), (6970, 170, 2465)), 4, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0342 : BasePool := (.node gPool3p37_pool37Part0340
    gPool3p37_pool37Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0343 : BasePool := (.leaf ⟨((1615, -7174, -782), (-6970,
    -1343,
    -2074), (1870, 1190, -7055)), 3, 5, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0344 : BasePool := (.leaf ⟨((7155, -1380, -1260), (1260,
    7245, -780),
    (1380, 540, 7245)), 0, 0, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0345 : BasePool := (.node gPool3p37_pool37Part0343
    gPool3p37_pool37Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0346 : BasePool := (.node gPool3p37_pool37Part0342
    gPool3p37_pool37Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0347 : BasePool := (.node gPool3p37_pool37Part0339
    gPool3p37_pool37Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0348 : BasePool := (.node gPool3p37_pool37Part0332
    gPool3p37_pool37Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0349 : BasePool := (.leaf ⟨((1025, -5950,
    -4270), (6230, 2975, -2650), (3850, -3230, 5425)), 1, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0350 : BasePool := (.leaf ⟨((1615, -1870, -6970),
    (-6970, -2255, -1010), (-1870, 6790, -2255)), 4, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0351 : BasePool := (.node gPool3p37_pool37Part0349
    gPool3p37_pool37Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0352 : BasePool := (.leaf ⟨((-1395, -4500,
    5700), (-180, -5781, -4608), (7260, -1008, 981)), 0, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0353 : BasePool := (.leaf ⟨((-405, 3540, -6480),
    (-4620, 4941, 2988), (5760, 4212, 1941)), 0, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0354 : BasePool := (.node gPool3p37_pool37Part0352
    gPool3p37_pool37Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0355 : BasePool := (.node gPool3p37_pool37Part0351
    gPool3p37_pool37Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0356 : BasePool := (.leaf ⟨((6545, -682,
    3374), (-2890, 2849, 6182), (-1870, -6790, 2255)), 1, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0357 : BasePool := (.leaf ⟨((6415, 1946,
    -3122), (-3430, 895, -6490), (-1330, 7078, 1679)), 3, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0358 : BasePool := (.node gPool3p37_pool37Part0356
    gPool3p37_pool37Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0359 : BasePool := (.leaf ⟨((895, -5110,
    5270), (-3850, -4847, -4046), (6250, -2254, -3247)), 4, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0360 : BasePool := (.leaf ⟨((-7295, -70,
    -1210), (1210, -847, -7246), (-70, -7346, 847)), 4, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0361 : BasePool := (.node gPool3p37_pool37Part0359
    gPool3p37_pool37Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0362 : BasePool := (.node gPool3p37_pool37Part0358
    gPool3p37_pool37Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0363 : BasePool := (.node gPool3p37_pool37Part0355
    gPool3p37_pool37Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0364 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-6554,
    -145, 3422), (-2378, 5510, -4321)), 4, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0365 : BasePool := (.leaf ⟨((-2465, 2378, 6554), (-4930,
    4321, -3422), (-4930, -5510, 145)), 4, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0366 : BasePool := (.node gPool3p37_pool37Part0364
    gPool3p37_pool37Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0367 : BasePool := (.leaf ⟨((-145, -4930, -5510), (-6670,
    2465, -2030), (3190, 4930, -4495)), 2, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0368 : BasePool := (.leaf ⟨((-2465, -2378, 6554), (4930,
    4321, 3422), (-4930, 5510, 145)), 2, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0369 : BasePool := (.node gPool3p37_pool37Part0367
    gPool3p37_pool37Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0370 : BasePool := (.node gPool3p37_pool37Part0366
    gPool3p37_pool37Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0371 : BasePool := (.leaf ⟨((5423, 3190, 3886), (4930,
    -4495, -3190), (986, 4930, -5423)), 4, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0372 : BasePool := (.leaf ⟨((-1105, 4522, 5746), (-6970,
    1105, -2210), (-2210, -5746, 4097)), 4, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0373 : BasePool := (.node gPool3p37_pool37Part0371
    gPool3p37_pool37Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0374 : BasePool := (.leaf ⟨((5729, 1190, -4522), (1190,
    6545, 3230), (4522, -3230, 4879)), 1, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0375 : BasePool := (.leaf ⟨((-1105, 7310, -170), (5950,
    799,
    -4318), (-4250, -782, -6001)), 2, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0376 : BasePool := (.node gPool3p37_pool37Part0374
    gPool3p37_pool37Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0377 : BasePool := (.node gPool3p37_pool37Part0373
    gPool3p37_pool37Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0378 : BasePool := (.node gPool3p37_pool37Part0370
    gPool3p37_pool37Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0379 : BasePool := (.node gPool3p37_pool37Part0363
    gPool3p37_pool37Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0380 : BasePool := (.node gPool3p37_pool37Part0348
    gPool3p37_pool37Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0381 : BasePool := (.node gPool3p37_pool37Part0317
    gPool3p37_pool37Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0382 : BasePool := (.leaf ⟨((-2975, -2822, -6154), (5270,
    -5185, -170),
    (-4250, -4454, 4097)), 2, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0383 : BasePool := (.leaf ⟨((-1615, 5270, 4930), (-4454,
    3247, -4930),
    (-5678, -4046, 2465)), 2, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0384 : BasePool := (.node gPool3p37_pool37Part0382
    gPool3p37_pool37Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0385 : BasePool := (.leaf ⟨((2975, -5950, -3230), (6766,
    2737, 1190),
    (238, -3434, 6545)), 2, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0386 : BasePool := (.leaf ⟨((-785, -4730, 5630), (-6770,
    -1745, -2410), (2870,
    -5410, -4145)), 2, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0387 : BasePool := (.node gPool3p37_pool37Part0385
    gPool3p37_pool37Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0388 : BasePool := (.node gPool3p37_pool37Part0384
    gPool3p37_pool37Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0389 : BasePool := (.leaf ⟨((-5105, -1450, -5150), (50,
    7105,
    -2050), (5350, -1450, -4895)), 3, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0390 : BasePool := (.leaf ⟨((-1745, -3970, -5990), (7030,
    335,
    -2270), (1490, -6230, 3695)), 3, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0391 : BasePool := (.node gPool3p37_pool37Part0389
    gPool3p37_pool37Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0392 : BasePool := (.leaf ⟨((-3695, -4930, -4090),
    (-3430,
    -2465, 6070), (-5410, 4930, -1055)), 4, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0393 : BasePool := (.leaf ⟨((2305, -5770, 4010), (-3470,
    2735,
    5930), (-6110, -3730, -1855)), 4, 0, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0394 : BasePool := (.node gPool3p37_pool37Part0392
    gPool3p37_pool37Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0395 : BasePool := (.node gPool3p37_pool37Part0391
    gPool3p37_pool37Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0396 : BasePool := (.node gPool3p37_pool37Part0388
    gPool3p37_pool37Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0397 : BasePool := (.leaf ⟨((-4725, -84,
    5688), (5100, 3213, 4284), (-2520, 6660, -1995)), 0, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0398 : BasePool := (.leaf ⟨((2595, -3240,
    -6120), (1080, 6645, -3060), (6840, 180, 2805)), 0, 0, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0399 : BasePool := (.node gPool3p37_pool37Part0397
    gPool3p37_pool37Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0400 : BasePool := (.leaf ⟨((2595, 3240,
    6120), (-1080, 6645, -3060), (-6840, 180, 2805)), 0, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0401 : BasePool := (.leaf ⟨((-405, -4620, 5760),
    (3060, -5355, -4080), (6720, 2160, 2205)), 0, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0402 : BasePool := (.node gPool3p37_pool37Part0400
    gPool3p37_pool37Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0403 : BasePool := (.node gPool3p37_pool37Part0399
    gPool3p37_pool37Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0404 : BasePool := (.leaf ⟨((2805,
    -3960, -5580), (6120, -1245, 3960), (-3060, -6120, 2805)), 0, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0405 : BasePool := (.leaf ⟨((-4705,
    -3190, 4730), (-5390, 4495, -2330), (-1870, -4930, -5185)), 1, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0406 : BasePool := (.node gPool3p37_pool37Part0404
    gPool3p37_pool37Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0407 : BasePool := (.leaf ⟨((4145, 3890, 4730), (4390,
    2095,
    -5570), (-4270, 5930, -1135)), 1, 0, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0408 : BasePool := (.leaf ⟨((2095, -4790, 5230), (-6610,
    -3295, -370), (2570, -4570, -5215)), 1, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0409 : BasePool := (.node gPool3p37_pool37Part0407
    gPool3p37_pool37Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0410 : BasePool := (.node gPool3p37_pool37Part0406
    gPool3p37_pool37Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0411 : BasePool := (.node gPool3p37_pool37Part0403
    gPool3p37_pool37Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0412 : BasePool := (.node gPool3p37_pool37Part0396
    gPool3p37_pool37Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0413 : BasePool := (.leaf ⟨((895, 3430, -6490), (6830,
    -2785, -530), (-2690, -5930, -3505)),
    2, 0, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0414 : BasePool := (.leaf ⟨((3535, -6170, 2030), (6370,
    3745, 290), (-1270, 1610, 7105)), 2, 0, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0415 : BasePool := (.node gPool3p37_pool37Part0413
    gPool3p37_pool37Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0416 : BasePool := (.leaf ⟨((-2975, 4250, -5270), (3730,
    -3775, -5150), (-5650, -4730, -625)), 3, 0,
    6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0417 : BasePool := (.leaf ⟨((895, -5110, 5270), (7310,
    1105,
    -170), (-670, 5230, 5185)), 4, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0418 : BasePool := (.node gPool3p37_pool37Part0416
    gPool3p37_pool37Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0419 : BasePool := (.node gPool3p37_pool37Part0415
    gPool3p37_pool37Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0420 : BasePool := (.leaf ⟨((-4895, 4730, -2890), (4370,
    5665, 1870), (3410, -470, -6545)), 4, 0,
    4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0421 : BasePool := (.leaf ⟨((-65, -2470, -6970), (-3470,
    -6145, 2210), (-6530, 3290, -1105)), 4, 0, 4,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0422 : BasePool := (.node gPool3p37_pool37Part0420
    gPool3p37_pool37Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0423 : BasePool := (.leaf ⟨((-4145, -4270, -4390),
    (-4730,
    -1135, 5570), (-3890, 5930, -2095)), 4,
    0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0424 : BasePool := (.leaf ⟨((-4705, 3190, -4730), (5390,
    4495, -2330), (1870, -4930, -5185)), 4, 0,
    16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0425 : BasePool := (.node gPool3p37_pool37Part0423
    gPool3p37_pool37Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0426 : BasePool := (.node gPool3p37_pool37Part0422
    gPool3p37_pool37Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0427 : BasePool := (.node gPool3p37_pool37Part0419
    gPool3p37_pool37Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0428 : BasePool := (.leaf ⟨((6525, 3480, 0), (-3432,
    6435,
    -1224), (-576, 1080,
    7293)), 0, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0429 : BasePool := (.leaf ⟨((4053, -3780, 4896), (-5796,
    -4365, 1428), (2160, -4620,
    -5355)), 0, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0430 : BasePool := (.node gPool3p37_pool37Part0428
    gPool3p37_pool37Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0431 : BasePool := (.leaf ⟨((-1395, 4500, -5700), (180,
    -5781, -4608), (-7260,
    -1008, 981)), 0, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0432 : BasePool := (.leaf ⟨((2325, -3564, -6048), (2700,
    -5427, 4236), (-6480, -3540,
    -405)), 0, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0433 : BasePool := (.node gPool3p37_pool37Part0431
    gPool3p37_pool37Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0434 : BasePool := (.node gPool3p37_pool37Part0430
    gPool3p37_pool37Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0435 : BasePool := (.leaf ⟨((1995, -6660, 2520), (-1980,
    1995, 6840),
    (-6840, -2520, -1245)), 0, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0436 : BasePool := (.leaf ⟨((-625, 5150, 5270), (4730,
    -3775, 4250), (5650,
    3730, -2975)), 1, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0437 : BasePool := (.node gPool3p37_pool37Part0435
    gPool3p37_pool37Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0438 : BasePool := (.leaf ⟨((-145, -1450, 7250), (3950,
    -6145, -1150), (6250,
    3850, 895)), 1, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0439 : BasePool := (.leaf ⟨((2255, 5570, 4310), (4970,
    -4465, 3170), (4990, 1930,
    -5105)), 1, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0440 : BasePool := (.node gPool3p37_pool37Part0438
    gPool3p37_pool37Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0441 : BasePool := (.node gPool3p37_pool37Part0437
    gPool3p37_pool37Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0442 : BasePool := (.node gPool3p37_pool37Part0434
    gPool3p37_pool37Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0443 : BasePool := (.node gPool3p37_pool37Part0427
    gPool3p37_pool37Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0444 : BasePool := (.node gPool3p37_pool37Part0412
    gPool3p37_pool37Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0445 : BasePool := (.leaf ⟨((-1615, -4930, 5270),
    (5270, -4495, -2590), (4930, 3190, 4495)), 1, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0446 : BasePool := (.leaf ⟨((5185, -4730, -2330), (1870,
    4705, -5390), (4930, 3190, 4495)), 1, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0447 : BasePool := (.node gPool3p37_pool37Part0445
    gPool3p37_pool37Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0448 : BasePool := (.leaf ⟨((-3905, -4370, -4510),
    (-6070, 1265, 4030), (-1610, 5830, -4255)), 2, 0, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0449 : BasePool := (.leaf ⟨((5215, -1670, 4970),
    (3230, 6545, -1190), (-4130, 3010, 5345)), 2, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0450 : BasePool := (.node gPool3p37_pool37Part0448
    gPool3p37_pool37Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0451 : BasePool := (.node gPool3p37_pool37Part0447
    gPool3p37_pool37Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0452 : BasePool := (.leaf ⟨((5185,
    -3470, -3970), (-170, 5455, -4990), (5270, 3590, 3745)), 2, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0453 : BasePool := (.leaf ⟨((-1615, 4930,
    5270), (-5270, -4495, 2590), (4930, -3190, 4495)), 3, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0454 : BasePool := (.node gPool3p37_pool37Part0452
    gPool3p37_pool37Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0455 : BasePool := (.leaf ⟨((-1105,
    3250, -6550), (-4250, 5105, 3250), (5950, 4250, 1105)), 3, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0456 : BasePool := (.leaf ⟨((5425, -3850,
    3230), (4270, 1025, -5950), (2650, 6230, 2975)), 4, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0457 : BasePool := (.node gPool3p37_pool37Part0455
    gPool3p37_pool37Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0458 : BasePool := (.node gPool3p37_pool37Part0454
    gPool3p37_pool37Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0459 : BasePool := (.node gPool3p37_pool37Part0451
    gPool3p37_pool37Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0460 : BasePool := (.leaf ⟨((-2785, 3430, -5930), (-6830,
    -895, 2690), (530, 6490, 3505)), 4, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0461 : BasePool := (.leaf ⟨((-7317, -1044, -240), (-180,
    -435, 7380), (-1056, 7308, 405)), 0, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0462 : BasePool := (.node gPool3p37_pool37Part0460
    gPool3p37_pool37Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0463 : BasePool := (.leaf ⟨((-5427, -3564, -3540), (2700,
    2325, -6480), (4236, -6048, -405)), 0, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0464 : BasePool := (.leaf ⟨((435, -4284, -6012), (-5220,
    -4437, 2784), (-5220, 4080, -3285)), 0, 5, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0465 : BasePool := (.node gPool3p37_pool37Part0463
    gPool3p37_pool37Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0466 : BasePool := (.node gPool3p37_pool37Part0462
    gPool3p37_pool37Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0467 : BasePool := (.leaf ⟨((-3555, -240, 6480), (4080,
    5661, 2448), (-5040, 4752, -2589)), 0, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0468 : BasePool := (.leaf ⟨((-3555, 240, -6480), (-4080,
    5661, 2448), (5040, 4752, -2589)), 0, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0469 : BasePool := (.node gPool3p37_pool37Part0467
    gPool3p37_pool37Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0470 : BasePool := (.leaf ⟨((-765, 7344, 408), (6480,
    867,
    -3456), (-3480, 0, -6525)), 0, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0471 : BasePool := (.leaf ⟨((3285, 6012, 2784), (5220,
    -435,
    -5220), (-4080, 4284, -4437)), 0, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0472 : BasePool := (.node gPool3p37_pool37Part0470
    gPool3p37_pool37Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0473 : BasePool := (.node gPool3p37_pool37Part0469
    gPool3p37_pool37Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0474 : BasePool := (.node gPool3p37_pool37Part0466
    gPool3p37_pool37Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0475 : BasePool := (.node gPool3p37_pool37Part0459
    gPool3p37_pool37Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0476 : BasePool := (.leaf ⟨((1793, -70, -7174), (4970,
    5345,
    1190), (5174, -5110,
    1343)), 1, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0477 : BasePool := (.leaf ⟨((383, -6910, 2606), (-7250,
    145,
    1450), (-1406, -2630, -6767)),
    1, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0478 : BasePool := (.node gPool3p37_pool37Part0476
    gPool3p37_pool37Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0479 : BasePool := (.leaf ⟨((5729, -4522, 1190), (-4550,
    -5825, -230), (1078, -554,
    -7295)), 1, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0480 : BasePool := (.leaf ⟨((145, 4930, -5510), (-3950,
    -4607, -4226), (-6250, 3026,
    2543)), 1, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0481 : BasePool := (.node gPool3p37_pool37Part0479
    gPool3p37_pool37Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0482 : BasePool := (.node gPool3p37_pool37Part0478
    gPool3p37_pool37Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0483 : BasePool := (.leaf ⟨((895, 3430, 6490), (-6250,
    -3073, 2486), (3850,
    -5786, 2527)), 1, 5, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0484 : BasePool := (.leaf ⟨((-6385, 2294, 2942), (-3670,
    -2815, -5770), (-670,
    -6442, 3569)), 1, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0485 : BasePool := (.node gPool3p37_pool37Part0483
    gPool3p37_pool37Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0486 : BasePool := (.leaf ⟨((-3535, 5858, -2806), (-2030,
    -4031, -5858),
    (-6170, -2030, 3535)), 1, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0487 : BasePool := (.leaf ⟨((-1265, -2042, 6994), (-6070,
    -3631, -2158),
    (4030, -6110, -1055)), 1, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0488 : BasePool := (.node gPool3p37_pool37Part0486
    gPool3p37_pool37Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0489 : BasePool := (.node gPool3p37_pool37Part0485
    gPool3p37_pool37Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0490 : BasePool := (.node gPool3p37_pool37Part0482
    gPool3p37_pool37Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0491 : BasePool := (.leaf ⟨((4655, -2842, 4994),
    (5510, 4031, -2842), (-1630, 5510, 4655)), 1, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0492 : BasePool := (.leaf ⟨((2015, 3038, 6434), (6370,
    2209, -3038), (-3170, 6370, -2015)), 1, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0493 : BasePool := (.node gPool3p37_pool37Part0491
    gPool3p37_pool37Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0494 : BasePool := (.leaf ⟨((-545, -6110, -4130),
    (2030, 3857, -5974), (7090, -1574, 1393)), 1, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0495 : BasePool := (.leaf ⟨((719, 5258, -5150), (170,
    -5185, -5270), (-7358, 394, -625)), 2, 4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0496 : BasePool := (.node gPool3p37_pool37Part0494
    gPool3p37_pool37Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0497 : BasePool := (.node gPool3p37_pool37Part0493
    gPool3p37_pool37Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0498 : BasePool := (.leaf ⟨((-191, 5038,
    -5410), (2750, -4975, -4730), (-6862, -2134, -1745)), 2, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0499 : BasePool := (.leaf ⟨((-2431, -442,
    6970), (-6890, -1055, -2470), (1142, -7306, -65)), 2, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0500 : BasePool := (.node gPool3p37_pool37Part0498
    gPool3p37_pool37Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0501 : BasePool := (.leaf ⟨((-4321,
    -922, -5930), (-5510, 3505, 3470), (2378, 6446, -2735)), 2, 4, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0502 : BasePool := (.leaf ⟨((2465, 2030,
    6670), (5678, 3521, -3170), (-4046, 6178, -385)), 2, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0503 : BasePool := (.node gPool3p37_pool37Part0501
    gPool3p37_pool37Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0504 : BasePool := (.node gPool3p37_pool37Part0500
    gPool3p37_pool37Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0505 : BasePool := (.node gPool3p37_pool37Part0497
    gPool3p37_pool37Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0506 : BasePool := (.node gPool3p37_pool37Part0490
    gPool3p37_pool37Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0507 : BasePool := (.node gPool3p37_pool37Part0475
    gPool3p37_pool37Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0508 : BasePool := (.node gPool3p37_pool37Part0444
    gPool3p37_pool37Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0509 : BasePool := (.node gPool3p37_pool37Part0381
    gPool3p37_pool37Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p37_pool37Part0510 : BasePool := (.node gPool3p37_pool37Part0254
    gPool3p37_pool37Part0509)

/-- Generated certificate root. -/
noncomputable def pool37 : BasePool := gPool3p37_pool37Part0510

theorem pool37_ok : poolValid 17 29 dirs17 dirs29 pool37 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
