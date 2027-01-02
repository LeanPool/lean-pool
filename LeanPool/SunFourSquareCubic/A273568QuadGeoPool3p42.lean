/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p42 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool42` for the quad geo pool3p42 case. -/
noncomputable abbrev gPool3p42_pool42Part0000 : BasePool := (.leaf ⟨((3285, -5220, -4080), (-4356,
    -5133, 3060), (-4992, 1044, -5355)), 0, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0001 : BasePool := (.leaf ⟨((5235, -5220, -180), (4284,
    4437,
    -4080), (2988, 2784, 6165)), 0, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0002 : BasePool := (.node gPool3p42_pool42Part0000
    gPool3p42_pool42Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0003 : BasePool := (.leaf ⟨((-7155, 1260, 1380), (1836,
    3723,
    6120), (348, 6264, -3915)), 0, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0004 : BasePool := (.leaf ⟨((4149, -4668, -3960), (-132,
    -4851, 5580),
    (-6120, -3060, -2805)), 0, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0005 : BasePool := (.node gPool3p42_pool42Part0003
    gPool3p42_pool42Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0006 : BasePool := (.node gPool3p42_pool42Part0002
    gPool3p42_pool42Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0007 : BasePool := (.leaf ⟨((-5835, 3780, 2520), (-252,
    -4365, 5964), (4536, 4620, 3573)), 0, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0008 : BasePool := (.leaf ⟨((6645, -2088, -2484), (1080,
    -3915,
    6180), (-3060, -5916, -3213)), 0, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0009 : BasePool := (.node gPool3p42_pool42Part0007
    gPool3p42_pool42Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0010 : BasePool := (.leaf ⟨((-895, 7310, -670), (5110,
    1105,
    5230), (5270, 170, -5185)), 1, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0011 : BasePool := (.leaf ⟨((-145, 7250, -1450), (-6250,
    -895, -3850),
    (-3950, 1150, 6145)), 1, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0012 : BasePool := (.node gPool3p42_pool42Part0010
    gPool3p42_pool42Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0013 : BasePool := (.node gPool3p42_pool42Part0009
    gPool3p42_pool42Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0014 : BasePool := (.node gPool3p42_pool42Part0006
    gPool3p42_pool42Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0015 : BasePool := (.leaf ⟨((3505, -530, 6490),
    (5930, -2785, -3430), (2690, 6830, -895)), 1, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0016 : BasePool := (.leaf ⟨((5425, -3230, -3850),
    (-2650, 2975, -6230), (4270, 5950, 1025)), 2, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0017 : BasePool := (.node gPool3p42_pool42Part0015
    gPool3p42_pool42Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0018 : BasePool := (.leaf ⟨((-145, -6670, 3190),
    (-7370, 385, 470), (-590, -3170, -6655)), 2, 0, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0019 : BasePool := (.leaf ⟨((-3775, 5150, 3730), (4730,
    -625, 5650), (4250, 5270, -2975)), 2, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0020 : BasePool := (.node gPool3p42_pool42Part0018
    gPool3p42_pool42Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0021 : BasePool := (.node gPool3p42_pool42Part0017
    gPool3p42_pool42Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0022 : BasePool := (.leaf ⟨((-1105, 3590, 6370),
    (2210, 6305, -3170), (-6970, 1430, -2015)), 2, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0023 : BasePool := (.leaf ⟨((545, 2410, -6970), (7090,
    -2095, -170), (-2030, -6670, -2465)), 3, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0024 : BasePool := (.node gPool3p42_pool42Part0022
    gPool3p42_pool42Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0025 : BasePool := (.leaf ⟨((3505, -5710, 3130),
    (-5510, -4495, -2030), (3470, -1370, -6385)), 3, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0026 : BasePool := (.leaf ⟨((-1855, 7150, 350),
    (-6650, -1855, 2650), (2650, 350, 6895)), 3, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0027 : BasePool := (.node gPool3p42_pool42Part0025
    gPool3p42_pool42Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0028 : BasePool := (.node gPool3p42_pool42Part0024
    gPool3p42_pool42Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0029 : BasePool := (.node gPool3p42_pool42Part0021
    gPool3p42_pool42Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0030 : BasePool := (.node gPool3p42_pool42Part0014
    gPool3p42_pool42Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0031 : BasePool := (.leaf ⟨((7135, 230, -1930), (530,
    -7295,
    1090), (-1870, -1190, -7055)), 4, 0, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0032 : BasePool := (.leaf ⟨((4655, 1330, 5590), (-3430,
    6415, 1330), (-4610, -3430, 4655)), 4, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0033 : BasePool := (.node gPool3p42_pool42Part0031
    gPool3p42_pool42Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0034 : BasePool := (.leaf ⟨((2815, 2030, 6530), (-5770,
    4495, 1090), (-3670, -5510, 3295)), 4, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0035 : BasePool := (.leaf ⟨((2595, -3240, -6120), (4824,
    -3843, 4080), (-4968, -5424, 765)), 0, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0036 : BasePool := (.node gPool3p42_pool42Part0034
    gPool3p42_pool42Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0037 : BasePool := (.node gPool3p42_pool42Part0033
    gPool3p42_pool42Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0038 : BasePool := (.leaf ⟨((-3939, 2448, 5760), (-2448,
    5661, -4080), (-5760, -4080, -2205)), 0, 1, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0039 : BasePool := (.leaf ⟨((3915, 6120, -1380), (6264,
    -3723, 1260), (348, -1836, -7155)), 0, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0040 : BasePool := (.node gPool3p42_pool42Part0038
    gPool3p42_pool42Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0041 : BasePool := (.leaf ⟨((2421, -3372, 6120), (-1428,
    -6579, -3060), (6840, -180, -2805)), 0, 1, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0042 : BasePool := (.leaf ⟨((3837, 3816, 5040), (-6120,
    765,
    4080), (1584, -6288, 3555)), 0, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0043 : BasePool := (.node gPool3p42_pool42Part0041
    gPool3p42_pool42Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0044 : BasePool := (.node gPool3p42_pool42Part0040
    gPool3p42_pool42Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0045 : BasePool := (.node gPool3p42_pool42Part0037
    gPool3p42_pool42Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0046 : BasePool := (.leaf ⟨((-819, 7308, -780), (5292,
    1131,
    5040), (5100, 0, -5355)), 0, 1,
    6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0047 : BasePool := (.leaf ⟨((-3243, 1476, 6480), (540,
    7245,
    -1380), (-6624, -132, -3285)), 0, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0048 : BasePool := (.node gPool3p42_pool42Part0046
    gPool3p42_pool42Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0049 : BasePool := (.leaf ⟨((6165, 4020, 720), (3156,
    -5517,
    3780), (2592, -2844, -6315)), 0, 1, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0050 : BasePool := (.leaf ⟨((765, -4080, -6120), (-5424,
    3843, -3240), (4968, 4824, -2595)), 0, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0051 : BasePool := (.node gPool3p42_pool42Part0049
    gPool3p42_pool42Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0052 : BasePool := (.node gPool3p42_pool42Part0048
    gPool3p42_pool42Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0053 : BasePool := (.leaf ⟨((3189, 6552, -1260), (6552,
    -3339, -780), (-1260, -780, -7245)), 0, 1,
    13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0054 : BasePool := (.leaf ⟨((-6435, -3480, -1080), (2136,
    -1827, -6840), (2952, -6264, 2595)), 0, 1, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0055 : BasePool := (.node gPool3p42_pool42Part0053
    gPool3p42_pool42Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0056 : BasePool := (.leaf ⟨((2589, -5040, 4752), (-6480,
    -3555, -240), (2448, -4080, -5661)), 0, 2,
    5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0057 : BasePool := (.leaf ⟨((-117, 7380, -456), (-1044,
    435,
    7308), (7320, 180, 1035)), 0, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0058 : BasePool := (.node gPool3p42_pool42Part0056
    gPool3p42_pool42Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0059 : BasePool := (.node gPool3p42_pool42Part0055
    gPool3p42_pool42Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0060 : BasePool := (.node gPool3p42_pool42Part0052
    gPool3p42_pool42Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0061 : BasePool := (.node gPool3p42_pool42Part0045
    gPool3p42_pool42Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0062 : BasePool := (.node gPool3p42_pool42Part0030
    gPool3p42_pool42Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0063 : BasePool := (.leaf ⟨((3213, 3780, 5484), (4284,
    -5835, 1512), (5100,
    2520, -4725)), 0, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0064 : BasePool := (.leaf ⟨((3213, -1380, -6516), (-5916,
    -3915, -2088), (-3060,
    6120, -2805)), 0, 2, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0065 : BasePool := (.node gPool3p42_pool42Part0063
    gPool3p42_pool42Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0066 : BasePool := (.leaf ⟨((405, 7152, 1836), (-6720,
    -405,
    3060), (3060,
    -1836, 6477)), 0, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0067 : BasePool := (.leaf ⟨((5355, 1428, -4896), (-780,
    7245, 1260), (5040, -396,
    5397)), 0, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0068 : BasePool := (.node gPool3p42_pool42Part0066
    gPool3p42_pool42Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0069 : BasePool := (.node gPool3p42_pool42Part0065
    gPool3p42_pool42Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0070 : BasePool := (.leaf ⟨((-2595, 1080, 6840), (6840,
    1539, 2352), (-1080,
    7152, -1539)), 0, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0071 : BasePool := (.leaf ⟨((-4725, 1044, 5592), (4500,
    5133, 2844), (-3480, 5220,
    -3915)), 0, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0072 : BasePool := (.node gPool3p42_pool42Part0070
    gPool3p42_pool42Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0073 : BasePool := (.leaf ⟨((-3555, 6480, -240), (5040,
    2589, -4752), (-4080,
    -2448, -5661)), 0, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0074 : BasePool := (.leaf ⟨((5809, -590, -4538), (-1538,
    6655, -2834), (4310,
    3170, 5105)), 1, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0075 : BasePool := (.node gPool3p42_pool42Part0073
    gPool3p42_pool42Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0076 : BasePool := (.node gPool3p42_pool42Part0072
    gPool3p42_pool42Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0077 : BasePool := (.node gPool3p42_pool42Part0069
    gPool3p42_pool42Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0078 : BasePool := (.leaf ⟨((2465, -4930, -4930), (3106,
    -3905, 5458), (-6242, -3890, 769)), 1, 2, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0079 : BasePool := (.leaf ⟨((6641, -3190, 638), (-2662,
    -4495,
    5234), (-1870, -4930, -5185)), 1, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0080 : BasePool := (.node gPool3p42_pool42Part0078
    gPool3p42_pool42Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0081 : BasePool := (.leaf ⟨((3311, 1670, 6398), (-3802,
    6335, 314), (-5410, -3430, 3695)), 1, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0082 : BasePool := (.leaf ⟨((-5279, -1610, -4922), (4922,
    -3745,
    -4054), (-1610, -6170, 3745)), 1, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0083 : BasePool := (.node gPool3p42_pool42Part0081
    gPool3p42_pool42Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0084 : BasePool := (.node gPool3p42_pool42Part0080
    gPool3p42_pool42Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0085 : BasePool := (.leaf ⟨((-5215, -4318, -2974),
    (-4130, 799, 6082), (-3230, 5950, -2975)), 1, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0086 : BasePool := (.leaf ⟨((-1055, 4030, -6110),
    (-4030, -5473, -2914), (-6110, 2914, 2977)), 1, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0087 : BasePool := (.node gPool3p42_pool42Part0085
    gPool3p42_pool42Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0088 : BasePool := (.leaf ⟨((3695, 6386,
    -502), (-4930, 2465, -4930), (-4090, 2798, 5489)), 1, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0089 : BasePool := (.leaf ⟨((1135, 142, 7306),
    (5570, 4769, -958), (-4730, 5650, 625)), 1, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0090 : BasePool := (.node gPool3p42_pool42Part0088
    gPool3p42_pool42Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0091 : BasePool := (.node gPool3p42_pool42Part0087
    gPool3p42_pool42Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0092 : BasePool := (.node gPool3p42_pool42Part0084
    gPool3p42_pool42Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0093 : BasePool := (.node gPool3p42_pool42Part0077
    gPool3p42_pool42Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0094 : BasePool := (.leaf ⟨((2465, 6914, -898), (-4930,
    1055, -5410), (-4930, 2402, 4961)), 1, 5, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0095 : BasePool := (.leaf ⟨((5825, 554, -4522), (230,
    7295,
    1190), (4550, -1078, 5729)), 1, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0096 : BasePool := (.node gPool3p42_pool42Part0094
    gPool3p42_pool42Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0097 : BasePool := (.leaf ⟨((3905, 6230, -790), (6070,
    -3983, -1406), (-1610, 94, -7217)), 1, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0098 : BasePool := (.leaf ⟨((65,
    -3142, -6694), (2470, 6319, -2942), (6970, -2210, 1105)), 1, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0099 : BasePool := (.node gPool3p42_pool42Part0097
    gPool3p42_pool42Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0100 : BasePool := (.node gPool3p42_pool42Part0096
    gPool3p42_pool42Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0101 : BasePool := (.leaf ⟨((-145, 7370, 590), (1450,
    607,
    -7226), (-7250, -26, -1457)), 1, 6, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0102 : BasePool := (.leaf ⟨((-2975, 6574, 1618), (3230,
    -175, 6650), (5950, 3382, -2801)), 1, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0103 : BasePool := (.node gPool3p42_pool42Part0101
    gPool3p42_pool42Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0104 : BasePool := (.leaf ⟨((2737, 6766, 1190), (6866,
    -2737, -230), (230, 1190, -7295)), 2, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0105 : BasePool := (.leaf ⟨((-3263,
    1066, -6550), (-6634, -337, 3250), (170, 7310, 1105)), 2, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0106 : BasePool := (.node gPool3p42_pool42Part0104
    gPool3p42_pool42Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0107 : BasePool := (.node gPool3p42_pool42Part0103
    gPool3p42_pool42Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0108 : BasePool := (.node gPool3p42_pool42Part0100
    gPool3p42_pool42Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0109 : BasePool := (.leaf ⟨((4831, 3058, -4690), (-5410,
    4145, -2870), (1442, 5306, 4945)), 2, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0110 : BasePool := (.leaf ⟨((2977, -6110, -2914), (-6110,
    -1055, -4030), (2914, 4030, -5473)), 2, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0111 : BasePool := (.node gPool3p42_pool42Part0109
    gPool3p42_pool42Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0112 : BasePool := (.leaf ⟨((1393, 7090, 1574), (-4130,
    -545, 6110), (5974, -2030, 3857)), 2, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0113 : BasePool := (.leaf ⟨((385, -3170, -6670), (-5614,
    -4465, 1798), (-4798, 4970, -2639)), 2, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0114 : BasePool := (.node gPool3p42_pool42Part0112
    gPool3p42_pool42Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0115 : BasePool := (.node gPool3p42_pool42Part0111
    gPool3p42_pool42Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0116 : BasePool := (.leaf ⟨((4145, 782, -6074), (-3890,
    6001, -1882), (4730, 4250, 3775)), 2, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0117 : BasePool := (.leaf ⟨((-4945, 5474, -518), (2030,
    2465, 6670), (5110, 4318, -3151)), 2, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0118 : BasePool := (.node gPool3p42_pool42Part0116
    gPool3p42_pool42Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0119 : BasePool := (.leaf ⟨((-1745, 7030, 1490), (-2410,
    -2017, 6694), (6770, 1094, 2767)), 2, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0120 : BasePool := (.leaf ⟨((335, 6914, 2602), (-2270,
    2575,
    -6550), (-7030, -502, 2239)), 2, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0121 : BasePool := (.node gPool3p42_pool42Part0119
    gPool3p42_pool42Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0122 : BasePool := (.node gPool3p42_pool42Part0118
    gPool3p42_pool42Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0123 : BasePool := (.node gPool3p42_pool42Part0115
    gPool3p42_pool42Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0124 : BasePool := (.node gPool3p42_pool42Part0108
    gPool3p42_pool42Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0125 : BasePool := (.node gPool3p42_pool42Part0093
    gPool3p42_pool42Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0126 : BasePool := (.node gPool3p42_pool42Part0062
    gPool3p42_pool42Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0127 : BasePool := (.leaf ⟨((-1105, 4250, 5950), (-5110,
    -4753, 2446), (5230,
    -3746, 3647)), 2, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0128 : BasePool := (.leaf ⟨((-4255, 2606, 5458), (5630,
    4145, 2410), (-2210, 5542,
    -4369)), 2, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0129 : BasePool := (.node gPool3p42_pool42Part0127
    gPool3p42_pool42Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0130 : BasePool := (.leaf ⟨((2975, -238, 6766), (5650,
    4159,
    -2338), (-3730, 6110,
    1855)), 2, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0131 : BasePool := (.leaf ⟨((-145, 7370, -590), (1450,
    607,
    7226), (7250, 26, -1457)), 2,
    5, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0132 : BasePool := (.node gPool3p42_pool42Part0130
    gPool3p42_pool42Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0133 : BasePool := (.node gPool3p42_pool42Part0129
    gPool3p42_pool42Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0134 : BasePool := (.leaf ⟨((-1615, -2686, -6698),
    (-1870,
    6785, -2270), (6970, 1198,
    -2161)), 2, 5, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0135 : BasePool := (.leaf ⟨((1855, -6910, 1870), (-6962,
    -2191, -1190), (1666, -1462,
    -7055)), 3, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0136 : BasePool := (.node gPool3p42_pool42Part0134
    gPool3p42_pool42Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0137 : BasePool := (.leaf ⟨((-6815, 2030, -2030), (-1778,
    1121, 7090), (2254, 7022,
    -545)), 3, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0138 : BasePool := (.leaf ⟨((-1615, -5270, -4930), (6602,
    961, -3190), (2914, -5098,
    4495)), 3, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0139 : BasePool := (.node gPool3p42_pool42Part0137
    gPool3p42_pool42Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0140 : BasePool := (.node gPool3p42_pool42Part0136
    gPool3p42_pool42Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0141 : BasePool := (.node gPool3p42_pool42Part0133
    gPool3p42_pool42Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0142 : BasePool := (.leaf ⟨((-5887, 4234, -1450), (-3434,
    -2737,
    5950), (2870, 5410, 4145)), 3, 1, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0143 : BasePool := (.leaf ⟨((1615, -4930, -5270), (-5522,
    -4321, 2350),
    (-4646, 3422, -4625)), 3, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0144 : BasePool := (.node gPool3p42_pool42Part0142
    gPool3p42_pool42Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0145 : BasePool := (.leaf ⟨((-2095, 6970, 1310), (2570,
    -527, 6914),
    (6610, 2414, -2273)), 3, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0146 : BasePool := (.leaf ⟨((3905, 6202, 986), (1610,
    -2111,
    6902), (6070,
    -3430, -2465)), 3, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0147 : BasePool := (.node gPool3p42_pool42Part0145
    gPool3p42_pool42Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0148 : BasePool := (.node gPool3p42_pool42Part0144
    gPool3p42_pool42Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0149 : BasePool := (.leaf ⟨((-2095, -6854, -1822), (5930,
    -2735,
    3470), (-3890, -478, 6271)), 3, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0150 : BasePool := (.leaf ⟨((3425, 6298, 1814), (6550,
    -3361, -698),
    (230, 1930, -7135)), 3, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0151 : BasePool := (.node gPool3p42_pool42Part0149
    gPool3p42_pool42Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0152 : BasePool := (.leaf ⟨((4655, -5510, 1630), (2842,
    4031, 5510),
    (-4994, -2842, 4655)), 4, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0153 : BasePool := (.leaf ⟨((-6239, 398, 3950), (1870,
    6785,
    2270), (-3502,
    2914, -5825)), 4, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0154 : BasePool := (.node gPool3p42_pool42Part0152
    gPool3p42_pool42Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0155 : BasePool := (.node gPool3p42_pool42Part0151
    gPool3p42_pool42Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0156 : BasePool := (.node gPool3p42_pool42Part0148
    gPool3p42_pool42Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0157 : BasePool := (.node gPool3p42_pool42Part0141
    gPool3p42_pool42Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0158 : BasePool := (.leaf ⟨((5599, 1190, 4682),
    (2918, -6545, -1826), (3850, 3230, -5425)), 4, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0159 : BasePool := (.leaf ⟨((3361, -6550, 698), (-6298,
    -3425, -1814), (1930, 230, -7135)), 4, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0160 : BasePool := (.node gPool3p42_pool42Part0158
    gPool3p42_pool42Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0161 : BasePool := (.leaf ⟨((2975, -3230, 5950),
    (-3394, -6335, -1742), (5858, -2030, -4031)), 4, 2, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0162 : BasePool := (.leaf ⟨((-5455, -3470, -3590),
    (4094, -65, -6158), (2858, -6530, 1969)), 4, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0163 : BasePool := (.node gPool3p42_pool42Part0161
    gPool3p42_pool42Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0164 : BasePool := (.node gPool3p42_pool42Part0160
    gPool3p42_pool42Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0165 : BasePool := (.leaf ⟨((-2207,
    -6490, 2774), (3130, -3505, -5710), (6326, -530, 3793)), 4, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0166 : BasePool := (.leaf ⟨((-3695, 2270,
    5990), (2546, -5825, 3778), (5878, 3950, 2129)), 4, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0167 : BasePool := (.node gPool3p42_pool42Part0165
    gPool3p42_pool42Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0168 : BasePool := (.leaf ⟨((719, -5150,
    -5258), (-7358, -625, -394), (-170, 5270, -5185)), 4, 2, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0169 : BasePool := (.leaf ⟨((2737, 230, 6866),
    (1190, -7295, -230), (6766, 1190, -2737)), 4, 2, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0170 : BasePool := (.node gPool3p42_pool42Part0168
    gPool3p42_pool42Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0171 : BasePool := (.node gPool3p42_pool42Part0167
    gPool3p42_pool42Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0172 : BasePool := (.node gPool3p42_pool42Part0164
    gPool3p42_pool42Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0173 : BasePool := (.leaf ⟨((-4895, -106, -5542), (4730,
    3775, -4250), (2890, -6358, -2431)), 4, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0174 : BasePool := (.leaf ⟨((-145, -7250, 1450), (-5510,
    1073, 4814), (-4930, -986, -5423)), 4, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0175 : BasePool := (.node gPool3p42_pool42Part0173
    gPool3p42_pool42Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0176 : BasePool := (.leaf ⟨((2465, -4930, 4930), (2030,
    -4495, -5510), (6670, 3190, -145)), 2, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0177 : BasePool := (.leaf ⟨((-6145, -3850, -1450),
    (-1150,
    -895, 7250), (-3950, 6250, 145)), 1, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0178 : BasePool := (.node gPool3p42_pool42Part0176
    gPool3p42_pool42Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0179 : BasePool := (.node gPool3p42_pool42Part0175
    gPool3p42_pool42Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0180 : BasePool := (.leaf ⟨((2465, 170, -6970), (6670,
    2095,
    2410), (2030, -7090, 545)), 1, 0, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0181 : BasePool := (.leaf ⟨((-1395, -5700, -4500), (7260,
    -981, -1008), (180, -4608, 5781)), 0, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0182 : BasePool := (.node gPool3p42_pool42Part0180
    gPool3p42_pool42Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0183 : BasePool := (.leaf ⟨((145, 2290, 7030), (-7250,
    1423,
    -314), (-1450, -6886, 2273)), 1, 6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0184 : BasePool := (.leaf ⟨((895, -670, -7310), (7250,
    -1073, 986), (-1150, -7286, 527)), 3, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0185 : BasePool := (.node gPool3p42_pool42Part0183
    gPool3p42_pool42Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0186 : BasePool := (.node gPool3p42_pool42Part0182
    gPool3p42_pool42Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0187 : BasePool := (.node gPool3p42_pool42Part0179
    gPool3p42_pool42Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0188 : BasePool := (.node gPool3p42_pool42Part0172
    gPool3p42_pool42Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0189 : BasePool := (.node gPool3p42_pool42Part0157
    gPool3p42_pool42Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0190 : BasePool := (.leaf ⟨((-895, -7250, 1150), (6830,
    -1247, -2546), (2690, 754,
    6847)), 4, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0191 : BasePool := (.leaf ⟨((1105, -5110, -5230), (4250,
    4753, -3746), (5950, -2446,
    3647)), 4, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0192 : BasePool := (.node gPool3p42_pool42Part0190
    gPool3p42_pool42Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0193 : BasePool := (.leaf ⟨((895, 5110, -5270), (3850,
    -4847, -4046), (-6250,
    -2254, -3247)), 1, 5, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0194 : BasePool := (.leaf ⟨((-7295, 70, 1210), (-1210,
    -847,
    -7246), (70, -7346,
    847)), 1, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0195 : BasePool := (.node gPool3p42_pool42Part0193
    gPool3p42_pool42Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0196 : BasePool := (.node gPool3p42_pool42Part0192
    gPool3p42_pool42Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0197 : BasePool := (.leaf ⟨((6545, 682, -3374), (2890,
    2849,
    6182), (1870,
    -6790, 2255)), 4, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0198 : BasePool := (.leaf ⟨((-2465, 4930, 4930), (6554,
    -145, 3422), (2378, 5510,
    -4321)), 1, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0199 : BasePool := (.node gPool3p42_pool42Part0197
    gPool3p42_pool42Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0200 : BasePool := (.leaf ⟨((-2465, 2378, -6554), (-4930,
    4321, 3422), (4930,
    5510, 145)), 3, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0201 : BasePool := (.leaf ⟨((-1105, -4522, -5746), (6970,
    1105, -2210), (2210, -5746,
    4097)), 1, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0202 : BasePool := (.node gPool3p42_pool42Part0200
    gPool3p42_pool42Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0203 : BasePool := (.node gPool3p42_pool42Part0199
    gPool3p42_pool42Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0204 : BasePool := (.node gPool3p42_pool42Part0196
    gPool3p42_pool42Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0205 : BasePool := (.leaf ⟨((-2975, 2822, 6154), (-5270,
    -5185,
    -170), (4250, -4454, 4097)), 3, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0206 : BasePool := (.leaf ⟨((-3695, 4930, 4090), (3430,
    -2465, 6070),
    (5410, 4930, -1055)), 1, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0207 : BasePool := (.node gPool3p42_pool42Part0205
    gPool3p42_pool42Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0208 : BasePool := (.leaf ⟨((2305, 5770, -4010), (3470,
    2735, 5930),
    (6110, -3730, -1855)), 1, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0209 : BasePool := (.leaf ⟨((-5105, 1450, 5150), (-50,
    7105,
    -2050),
    (-5350, -1450, -4895)), 2, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0210 : BasePool := (.node gPool3p42_pool42Part0208
    gPool3p42_pool42Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0211 : BasePool := (.node gPool3p42_pool42Part0207
    gPool3p42_pool42Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0212 : BasePool := (.leaf ⟨((-405, 4620, -5760), (-3060,
    -5355, -4080), (-6720, 2160, 2205)), 0, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0213 : BasePool := (.leaf ⟨((-65, 2470, 6970), (3470,
    -6145,
    2210), (6530, 3290, -1105)), 1, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0214 : BasePool := (.node gPool3p42_pool42Part0212
    gPool3p42_pool42Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0215 : BasePool := (.leaf ⟨((895, 5110, -5270), (-7310,
    1105,
    -170), (670, 5230, 5185)), 1, 0, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0216 : BasePool := (.leaf ⟨((-4145, 4270, 4390), (4730,
    -1135, 5570),
    (3890, 5930, -2095)), 1, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0217 : BasePool := (.node gPool3p42_pool42Part0215
    gPool3p42_pool42Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0218 : BasePool := (.node gPool3p42_pool42Part0214
    gPool3p42_pool42Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0219 : BasePool := (.node gPool3p42_pool42Part0211
    gPool3p42_pool42Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0220 : BasePool := (.node gPool3p42_pool42Part0204
    gPool3p42_pool42Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0221 : BasePool := (.leaf ⟨((-2975, -4250,
    5270), (-3730, -3775, -5150), (5650, -4730, -625)), 2, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0222 : BasePool := (.leaf ⟨((3535, 6170,
    -2030), (-6370, 3745, 290), (1270, 1610, 7105)), 3, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0223 : BasePool := (.node gPool3p42_pool42Part0221
    gPool3p42_pool42Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0224 : BasePool := (.leaf ⟨((2095, 4790,
    -5230), (6610, -3295, -370), (-2570, -4570, -5215)), 4, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0225 : BasePool := (.leaf ⟨((4145, -3890,
    -4730), (-4390, 2095, -5570), (4270, 5930, -1135)), 4, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0226 : BasePool := (.node gPool3p42_pool42Part0224
    gPool3p42_pool42Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0227 : BasePool := (.node gPool3p42_pool42Part0223
    gPool3p42_pool42Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0228 : BasePool := (.leaf ⟨((6525, -3480, 0), (3432,
    6435,
    -1224), (576, 1080, 7293)), 0, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0229 : BasePool := (.leaf ⟨((-1615,
    -4930, -5270), (5270, -4495, 2590), (-4930, -3190, 4495)), 2, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0230 : BasePool := (.node gPool3p42_pool42Part0228
    gPool3p42_pool42Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0231 : BasePool := (.leaf ⟨((-1105, -3250, 6550), (4250,
    5105, 3250), (-5950, 4250, 1105)), 2, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0232 : BasePool := (.leaf ⟨((-3905, 4370, 4510), (6070,
    1265, 4030), (1610, 5830, -4255)), 3, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0233 : BasePool := (.node gPool3p42_pool42Part0231
    gPool3p42_pool42Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0234 : BasePool := (.node gPool3p42_pool42Part0230
    gPool3p42_pool42Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0235 : BasePool := (.node gPool3p42_pool42Part0227
    gPool3p42_pool42Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0236 : BasePool := (.leaf ⟨((5185, 3470, 3970), (170,
    5455,
    -4990), (-5270, 3590, 3745)), 3, 0, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0237 : BasePool := (.leaf ⟨((-1615, 4930, -5270), (-5270,
    -4495, -2590), (-4930, 3190, 4495)), 4, 0, 17,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0238 : BasePool := (.node gPool3p42_pool42Part0236
    gPool3p42_pool42Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0239 : BasePool := (.leaf ⟨((-7317, 1044, 240), (180,
    -435,
    7380), (1056, 7308, 405)), 0, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0240 : BasePool := (.leaf ⟨((-765, -7344, -408), (-6480,
    867, -3456), (3480, 0, -6525)), 0, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0241 : BasePool := (.node gPool3p42_pool42Part0239
    gPool3p42_pool42Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0242 : BasePool := (.node gPool3p42_pool42Part0238
    gPool3p42_pool42Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0243 : BasePool := (.leaf ⟨((3285, -6012, -2784), (-5220,
    -435, -5220), (4080, 4284, -4437)), 0, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0244 : BasePool := (.leaf ⟨((5455, -170, 4990), (-4954,
    -1105, 5378), (622, -7310, -929)), 1, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0245 : BasePool := (.node gPool3p42_pool42Part0243
    gPool3p42_pool42Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0246 : BasePool := (.leaf ⟨((2735, -3730, -5770), (6334,
    3775, 562), (2662, -5150, 4591)), 1, 2, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0247 : BasePool := (.leaf ⟨((545, -6970, -2410), (6890,
    1343, -2326), (2630, -2074, 6593)), 1, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0248 : BasePool := (.node gPool3p42_pool42Part0246
    gPool3p42_pool42Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0249 : BasePool := (.node gPool3p42_pool42Part0245
    gPool3p42_pool42Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0250 : BasePool := (.node gPool3p42_pool42Part0242
    gPool3p42_pool42Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0251 : BasePool := (.node gPool3p42_pool42Part0235
    gPool3p42_pool42Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0252 : BasePool := (.node gPool3p42_pool42Part0220
    gPool3p42_pool42Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0253 : BasePool := (.node gPool3p42_pool42Part0189
    gPool3p42_pool42Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0254 : BasePool := (.node gPool3p42_pool42Part0126
    gPool3p42_pool42Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0255 : BasePool := (.leaf ⟨((625, -1682, 7174), (-5150,
    -5249, -782),
    (5270, -4930, -1615)), 1, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0256 : BasePool := (.leaf ⟨((3775, 1882, -6074), (4250,
    -6001, 782), (-4730,
    -3890, -4145)), 1, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0257 : BasePool := (.node gPool3p42_pool42Part0255
    gPool3p42_pool42Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0258 : BasePool := (.leaf ⟨((4145, -3058, 5306), (5410,
    4831, -1442),
    (-2870, 4690, 4945)), 1, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0259 : BasePool := (.leaf ⟨((-2095, 3746, -6022), (-5230,
    3425, 3950), (4790,
    5378, 1679)), 1, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0260 : BasePool := (.node gPool3p42_pool42Part0258
    gPool3p42_pool42Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0261 : BasePool := (.node gPool3p42_pool42Part0257
    gPool3p42_pool42Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0262 : BasePool := (.leaf ⟨((-2095, 1910, 6830), (4790,
    5633, -106),
    (-5230, 4394, -2833)), 1, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0263 : BasePool := (.leaf ⟨((2815, -2414, -6398), (6530,
    -1105, 3290),
    (-2030, -6902, 1711)), 1, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0264 : BasePool := (.node gPool3p42_pool42Part0262
    gPool3p42_pool42Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0265 : BasePool := (.leaf ⟨((-4465, -5614, -1798),
    (-3170,
    385,
    6670), (-4970, 4798, -2639)), 1, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0266 : BasePool := (.leaf ⟨((335, -7366, -562), (7030,
    145,
    2290),
    (-2270, -638, 7009)), 1, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0267 : BasePool := (.node gPool3p42_pool42Part0265
    gPool3p42_pool42Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0268 : BasePool := (.node gPool3p42_pool42Part0264
    gPool3p42_pool42Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0269 : BasePool := (.node gPool3p42_pool42Part0261
    gPool3p42_pool42Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0270 : BasePool := (.leaf ⟨((-3745, 182, 6374),
    (-3590, 6049, -2282), (-5270, -4250, -2975)), 1, 6, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0271 : BasePool := (.leaf ⟨((5105, -1546, -5122),
    (1930, 7135, -230), (4990, -1178, 5329)), 1, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0272 : BasePool := (.node gPool3p42_pool42Part0270
    gPool3p42_pool42Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0273 : BasePool := (.leaf ⟨((-1825, 4250, 5770),
    (-2182, -6001, 3730), (6826, -782, 2735)), 2, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0274 : BasePool := (.leaf ⟨((-3361, -6298, 1930), (6550,
    -3425, 230), (698, 1814, 7135)), 2, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0275 : BasePool := (.node gPool3p42_pool42Part0273
    gPool3p42_pool42Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0276 : BasePool := (.node gPool3p42_pool42Part0272
    gPool3p42_pool42Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0277 : BasePool := (.leaf ⟨((5185, 4930, -1870),
    (5182, -5249, 530), (-974, -1682, -7135)), 2, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0278 : BasePool := (.leaf ⟨((-3199, -2650, 6118),
    (-5018, 5425, -274), (-4390, -4270, -4145)), 2, 2, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0279 : BasePool := (.node gPool3p42_pool42Part0277
    gPool3p42_pool42Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0280 : BasePool := (.leaf ⟨((4033, -4730,
    -4006), (-5990, -1745, -3970), (1594, 5410, -4783)), 2, 2, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0281 : BasePool := (.leaf ⟨((3505, 3130,
    -5710), (-6490, 2207, -2774), (530, 6326, 3793)), 2, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0282 : BasePool := (.node gPool3p42_pool42Part0280
    gPool3p42_pool42Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0283 : BasePool := (.node gPool3p42_pool42Part0279
    gPool3p42_pool42Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0284 : BasePool := (.node gPool3p42_pool42Part0276
    gPool3p42_pool42Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0285 : BasePool := (.node gPool3p42_pool42Part0269
    gPool3p42_pool42Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0286 : BasePool := (.leaf ⟨((-5185, -2386, 4702), (-4930,
    -145, -5510), (1870, -6998, -1489)), 2, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0287 : BasePool := (.leaf ⟨((4625, 3422, -4646), (2350,
    4321, 5522), (5270, -4930, 1615)), 2, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0288 : BasePool := (.node gPool3p42_pool42Part0286
    gPool3p42_pool42Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0289 : BasePool := (.leaf ⟨((-1855, -2650, -6650),
    (-5930,
    4417, -106), (4010, 5306, -3233)), 2, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0290 : BasePool := (.leaf ⟨((-4895, -4370, 3410), (5150,
    -1903, 4954), (-2050, 5654, 4303)), 2, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0291 : BasePool := (.node gPool3p42_pool42Part0289
    gPool3p42_pool42Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0292 : BasePool := (.node gPool3p42_pool42Part0288
    gPool3p42_pool42Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0293 : BasePool := (.leaf ⟨((-7105, 2030, -290), (-50,
    -1217, -7294), (-2050, -7006, 1183)), 2, 6,
    16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0294 : BasePool := (.leaf ⟨((-5345, 70, -5110), (4970,
    1793,
    -5174), (1190, -7174, -1343)), 2, 6, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0295 : BasePool := (.node gPool3p42_pool42Part0293
    gPool3p42_pool42Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0296 : BasePool := (.leaf ⟨((-4321, 922, 5930), (5510,
    3505,
    3470), (-2378, 6446, -2735)), 3, 1, 9,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0297 : BasePool := (.leaf ⟨((-191, -5038, 5410), (-2750,
    -4975, -4730), (6862, -2134, -1745)), 3, 1, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0298 : BasePool := (.node gPool3p42_pool42Part0296
    gPool3p42_pool42Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0299 : BasePool := (.node gPool3p42_pool42Part0295
    gPool3p42_pool42Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0300 : BasePool := (.node gPool3p42_pool42Part0292
    gPool3p42_pool42Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0301 : BasePool := (.leaf ⟨((-2431, 442, -6970), (6890,
    -1055, -2470), (-1142,
    -7306, -65)), 3, 1, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0302 : BasePool := (.leaf ⟨((2465, -2030, -6670), (-5678,
    3521, -3170), (4046, 6178,
    -385)), 3, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0303 : BasePool := (.node gPool3p42_pool42Part0301
    gPool3p42_pool42Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0304 : BasePool := (.leaf ⟨((2305, -2806, 6442), (5770,
    4625, -50), (-4010, 5042,
    3631)), 3, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0305 : BasePool := (.leaf ⟨((2255, -6182, 3374), (6790,
    2849, 682), (-1870, 2890, 6545)), 3,
    5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0306 : BasePool := (.node gPool3p42_pool42Part0304
    gPool3p42_pool42Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0307 : BasePool := (.node gPool3p42_pool42Part0303
    gPool3p42_pool42Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0308 : BasePool := (.leaf ⟨((-6305, -1210, 3670), (3590,
    -4433, 4706), (1430, 5794,
    4367)), 3, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0309 : BasePool := (.leaf ⟨((1105, -3250, 6550), (2210,
    6463, 2834), (-6970, 1534, 1937)),
    3, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0310 : BasePool := (.node gPool3p42_pool42Part0308
    gPool3p42_pool42Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0311 : BasePool := (.leaf ⟨((3425, -5102, -4114), (-3950,
    -5311, 3298), (-5230, 670,
    -5185)), 3, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0312 : BasePool := (.leaf ⟨((5455, -4954, 622), (170,
    1105,
    7310), (-4990, -5378, 929)),
    3, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0313 : BasePool := (.node gPool3p42_pool42Part0311
    gPool3p42_pool42Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0314 : BasePool := (.node gPool3p42_pool42Part0310
    gPool3p42_pool42Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0315 : BasePool := (.node gPool3p42_pool42Part0307
    gPool3p42_pool42Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0316 : BasePool := (.node gPool3p42_pool42Part0300
    gPool3p42_pool42Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0317 : BasePool := (.node gPool3p42_pool42Part0285
    gPool3p42_pool42Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0318 : BasePool := (.leaf ⟨((-3295, 1090, 6530), (370,
    7313, -1034), (-6610, -134, -3313)), 3, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0319 : BasePool := (.leaf ⟨((5729, 4522, -1190), (4550,
    -5825,
    -230), (-1078, -554, -7295)), 4, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0320 : BasePool := (.node gPool3p42_pool42Part0318
    gPool3p42_pool42Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0321 : BasePool := (.leaf ⟨((1793, 70, 7174), (-4970,
    5345,
    1190), (-5174, -5110, 1343)), 4, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0322 : BasePool := (.leaf ⟨((145, -4930, 5510), (3950,
    -4607, -4226),
    (6250, 3026, 2543)), 4, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0323 : BasePool := (.node gPool3p42_pool42Part0321
    gPool3p42_pool42Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0324 : BasePool := (.node gPool3p42_pool42Part0320
    gPool3p42_pool42Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0325 : BasePool := (.leaf ⟨((895, -3430, -6490), (6250,
    -3073,
    2486), (-3850, -5786, 2527)), 4, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0326 : BasePool := (.leaf ⟨((2015, -3038, -6434), (-6370,
    2209,
    -3038), (3170, 6370, -2015)), 4, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0327 : BasePool := (.node gPool3p42_pool42Part0325
    gPool3p42_pool42Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0328 : BasePool := (.leaf ⟨((-545, 6110, 4130), (-2030,
    3857,
    -5974), (-7090, -1574, 1393)), 4, 5, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0329 : BasePool := (.leaf ⟨((4655, 2842, -4994), (-5510,
    4031,
    -2842), (1630, 5510, 4655)), 4, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0330 : BasePool := (.node gPool3p42_pool42Part0328
    gPool3p42_pool42Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0331 : BasePool := (.node gPool3p42_pool42Part0327
    gPool3p42_pool42Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0332 : BasePool := (.node gPool3p42_pool42Part0324
    gPool3p42_pool42Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0333 : BasePool := (.leaf ⟨((5185, 4114,
    3298), (4930, -5423, -986), (1870, 2890, -6545)), 1, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0334 : BasePool := (.leaf ⟨((-1995, 6840, -1980),
    (6840, 1269, -2508), (-1980, -2508, -6669)), 0, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0335 : BasePool := (.node gPool3p42_pool42Part0333
    gPool3p42_pool42Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0336 : BasePool := (.leaf ⟨((-5615, 502,
    4786), (2630, -5839, 3698), (4030, 4510, 4255)), 1, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0337 : BasePool := (.leaf ⟨((5105, -1930, -4990),
    (5350, 1777, 4786), (-50, -6914, 2623)), 1, 5, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0338 : BasePool := (.node gPool3p42_pool42Part0336
    gPool3p42_pool42Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0339 : BasePool := (.node gPool3p42_pool42Part0335
    gPool3p42_pool42Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0340 : BasePool := (.leaf ⟨((-2305, 7022,
    -254), (-6110, -1871, 3722), (3470, 1370, 6385)), 2, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0341 : BasePool := (.leaf ⟨((-4495, 3190, 4930),
    (-1370, -6607, 3026), (5710, 926, 4607)), 4, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0342 : BasePool := (.node gPool3p42_pool42Part0340
    gPool3p42_pool42Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0343 : BasePool := (.leaf ⟨((-145, 4930, -5510),
    (-6554, 2465, 2378), (3422, 4930, 4321)), 4, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0344 : BasePool := (.leaf ⟨((-2431, 442, -6970), (5542,
    -4369, -2210), (-4250, -5950, 1105)), 3, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0345 : BasePool := (.node gPool3p42_pool42Part0343
    gPool3p42_pool42Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0346 : BasePool := (.node gPool3p42_pool42Part0342
    gPool3p42_pool42Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0347 : BasePool := (.node gPool3p42_pool42Part0339
    gPool3p42_pool42Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0348 : BasePool := (.node gPool3p42_pool42Part0332
    gPool3p42_pool42Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0349 : BasePool := (.leaf ⟨((-1135, 5570, -4730), (5930,
    -2095, -3890), (-4270, -4390, -4145)), 2, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0350 : BasePool := (.leaf ⟨((895, -6490, 3430), (-2690,
    -3505, -5930), (6830, -530, -2785)), 3, 0, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0351 : BasePool := (.node gPool3p42_pool42Part0349
    gPool3p42_pool42Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0352 : BasePool := (.leaf ⟨((5345, 70, -5110), (2030,
    -6815,
    2030), (-4690, -2870, -4945)), 3, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0353 : BasePool := (.leaf ⟨((-5455, -3890, -3130), (790,
    3905, -6230), (4930, -4930, -2465)), 3, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0354 : BasePool := (.node gPool3p42_pool42Part0352
    gPool3p42_pool42Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0355 : BasePool := (.node gPool3p42_pool42Part0351
    gPool3p42_pool42Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0356 : BasePool := (.leaf ⟨((-1055, -4030, -6110), (2470,
    5615, -4130), (6890, -2630, 545)), 3, 0, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0357 : BasePool := (.leaf ⟨((4275, 1188, -5916), (-1980,
    7125, 0), (5700, 1584, 4437)), 0, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0358 : BasePool := (.node gPool3p42_pool42Part0356
    gPool3p42_pool42Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0359 : BasePool := (.leaf ⟨((5355, 5100, 0), (4620,
    -4851,
    3132), (2160, -2268, -6699)), 0, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0360 : BasePool := (.leaf ⟨((-5455, -4930, -790), (-1234,
    2465, -6862), (4838, -4930, -2641)), 1, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0361 : BasePool := (.node gPool3p42_pool42Part0359
    gPool3p42_pool42Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0362 : BasePool := (.node gPool3p42_pool42Part0358
    gPool3p42_pool42Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0363 : BasePool := (.node gPool3p42_pool42Part0355
    gPool3p42_pool42Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0364 : BasePool := (.leaf ⟨((-5311, -3298, -3950), (670,
    5185, -5230), (5102, -4114, -3425)), 2, 1,
    2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0365 : BasePool := (.leaf ⟨((5599, 982, 4730), (-4310,
    -2255, 5570), (2182, -6974, -1135)), 2, 1, 7,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0366 : BasePool := (.node gPool3p42_pool42Part0364
    gPool3p42_pool42Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0367 : BasePool := (.leaf ⟨((-6305, 1210, -3670), (-2378,
    4321, 5510), (3046, 5878, -3295)), 2, 1,
    9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0368 : BasePool := (.leaf ⟨((145, 6670, -3190), (-3950,
    2767, 5606), (6250, 1594, 3617)), 2, 5, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0369 : BasePool := (.node gPool3p42_pool42Part0367
    gPool3p42_pool42Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0370 : BasePool := (.node gPool3p42_pool42Part0366
    gPool3p42_pool42Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0371 : BasePool := (.leaf ⟨((145, -3422, 6554), (590,
    -6529,
    -3422), (7370, 590, 145)), 2, 5, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0372 : BasePool := (.leaf ⟨((-7327, -986, 170), (314,
    -1073,
    7310), (-950, 7250, 1105)), 3, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0373 : BasePool := (.node gPool3p42_pool42Part0371
    gPool3p42_pool42Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0374 : BasePool := (.leaf ⟨((1855, 5642, -4406), (-5510,
    4031, 2842), (4570, 2570, 5215)), 3, 6, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0375 : BasePool := (.leaf ⟨((-3233, 5306, 4010), (-106,
    4417, -5930), (-6650, -2650, -1855)), 4, 1, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0376 : BasePool := (.node gPool3p42_pool42Part0374
    gPool3p42_pool42Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0377 : BasePool := (.node gPool3p42_pool42Part0373
    gPool3p42_pool42Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0378 : BasePool := (.node gPool3p42_pool42Part0370
    gPool3p42_pool42Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0379 : BasePool := (.node gPool3p42_pool42Part0363
    gPool3p42_pool42Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0380 : BasePool := (.node gPool3p42_pool42Part0348
    gPool3p42_pool42Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0381 : BasePool := (.node gPool3p42_pool42Part0317
    gPool3p42_pool42Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0382 : BasePool := (.leaf ⟨((-911, -7198, 1430), (-2210,
    -1105, -6970), (6998,
    -1286, -2015)), 4, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0383 : BasePool := (.leaf ⟨((-2575, -2270, 6550), (6914,
    -335, 2602), (-502, 7030,
    2239)), 4, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0384 : BasePool := (.node gPool3p42_pool42Part0382
    gPool3p42_pool42Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0385 : BasePool := (.leaf ⟨((-2465, -6902, -986), (-6670,
    2639, -1798), (2030,
    290, -7105)), 1, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0386 : BasePool := (.leaf ⟨((1247, 3190, 6554), (-7250,
    -145, 1450), (754, -6670,
    3103)), 3, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0387 : BasePool := (.node gPool3p42_pool42Part0385
    gPool3p42_pool42Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0388 : BasePool := (.node gPool3p42_pool42Part0384
    gPool3p42_pool42Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0389 : BasePool := (.leaf ⟨((4321, -3422, -4930), (5510,
    -145, 4930),
    (-2378, -6554, 2465)), 2, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0390 : BasePool := (.leaf ⟨((2465, -170, 6970), (986,
    7327,
    -170), (-6902,
    986, 2465)), 4, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0391 : BasePool := (.node gPool3p42_pool42Part0389
    gPool3p42_pool42Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0392 : BasePool := (.leaf ⟨((-1745, -5990, 3970), (-1490,
    -3695, -6230),
    (7030, -2270, -335)), 1, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0393 : BasePool := (.leaf ⟨((4255, -1190, -5930), (-2210,
    -7055, -170),
    (-5630, 1870, -4415)), 1, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0394 : BasePool := (.node gPool3p42_pool42Part0392
    gPool3p42_pool42Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0395 : BasePool := (.node gPool3p42_pool42Part0391
    gPool3p42_pool42Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0396 : BasePool := (.node gPool3p42_pool42Part0388
    gPool3p42_pool42Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0397 : BasePool := (.leaf ⟨((-5215, -4570, 2570),
    (-370, -3295, -6610), (5230, -4790, 2095)), 1, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0398 : BasePool := (.leaf ⟨((2305, -4010, 5770), (6110,
    -1855, -3730), (3470, 5930, 2735)), 1, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0399 : BasePool := (.node gPool3p42_pool42Part0397
    gPool3p42_pool42Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0400 : BasePool := (.leaf ⟨((3745, -290, -6370),
    (1610, -7105, 1270), (-6170, -2030, -3535)), 2, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0401 : BasePool := (.leaf ⟨((-5375, -4270, 2750),
    (-1850, 5375, 4730), (-4730, 2750, -4975)), 4, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0402 : BasePool := (.node gPool3p42_pool42Part0400
    gPool3p42_pool42Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0403 : BasePool := (.node gPool3p42_pool42Part0399
    gPool3p42_pool42Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0404 : BasePool := (.leaf ⟨((-6145,
    -3290, 2470), (-2210, -1105, -6970), (3470, -6530, -65)), 4, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0405 : BasePool := (.leaf ⟨((-2465,
    -6670, 2030), (170, 2095, 7090), (-6970, 2410, -545)), 4, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0406 : BasePool := (.node gPool3p42_pool42Part0404
    gPool3p42_pool42Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0407 : BasePool := (.leaf ⟨((-4725,
    -3480, 4500), (-5592, 3915, -2844), (-1044, -5220, -5133)), 0, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0408 : BasePool := (.leaf ⟨((-1827,
    -6264, 3480), (-6840, 2595, 1080), (-2136, -2952, -6435)), 0, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0409 : BasePool := (.node gPool3p42_pool42Part0407
    gPool3p42_pool42Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0410 : BasePool := (.node gPool3p42_pool42Part0406
    gPool3p42_pool42Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0411 : BasePool := (.node gPool3p42_pool42Part0403
    gPool3p42_pool42Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0412 : BasePool := (.node gPool3p42_pool42Part0396
    gPool3p42_pool42Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0413 : BasePool := (.leaf ⟨((3213, -84, -6660), (5100,
    -4725, 2520), (-4284, -5688, -1995)), 0, 4,
    18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0414 : BasePool := (.leaf ⟨((5235, -2988, -4284), (180,
    6165, -4080), (5220, 2784, 4437)), 0, 5, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0415 : BasePool := (.node gPool3p42_pool42Part0413
    gPool3p42_pool42Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0416 : BasePool := (.leaf ⟨((-5835, -1512, 4284), (2520,
    4725, 5100), (-3780, 5484, -3213)), 0, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0417 : BasePool := (.leaf ⟨((-2975, -6770, -50), (4250,
    -1825, -5770), (5270, -2350, 4625)), 1, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0418 : BasePool := (.node gPool3p42_pool42Part0416
    gPool3p42_pool42Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0419 : BasePool := (.node gPool3p42_pool42Part0415
    gPool3p42_pool42Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0420 : BasePool := (.leaf ⟨((1265, -4370, -5830), (-6070,
    -3905, 1610), (-4030, 4510, -4255)), 3,
    0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0421 : BasePool := (.leaf ⟨((-405, -240, 7380), (1056,
    -7317, -180), (7308, 1044, 435)), 0, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0422 : BasePool := (.node gPool3p42_pool42Part0420
    gPool3p42_pool42Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0423 : BasePool := (.leaf ⟨((51, -3060, -6732), (-4500,
    -5355, 2400), (-5868, 4080, -1899)), 0, 2, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0424 : BasePool := (.leaf ⟨((5517, 3780, -3156), (2844,
    -6315, -2592), (-4020, 720, -6165)), 0, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0425 : BasePool := (.node gPool3p42_pool42Part0423
    gPool3p42_pool42Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0426 : BasePool := (.node gPool3p42_pool42Part0422
    gPool3p42_pool42Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0427 : BasePool := (.node gPool3p42_pool42Part0419
    gPool3p42_pool42Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0428 : BasePool := (.leaf ⟨((4971, -180, 5472), (-1260,
    7155, 1380), (-5328, -1860, 4779)),
    0, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0429 : BasePool := (.leaf ⟨((-6435, 1080, 3480), (-2952,
    2595, -6264), (-2136, -6840, -1827)), 0,
    3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0430 : BasePool := (.node gPool3p42_pool42Part0428
    gPool3p42_pool42Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0431 : BasePool := (.leaf ⟨((2547, 1380, 6804), (6396,
    -3285, -1728), (2700, 6480, -2325)), 0,
    3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0432 : BasePool := (.leaf ⟨((-6963, 180, 2484), (-2484,
    -1035, -6888), (180, -7320, 1035)), 0, 3, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0433 : BasePool := (.node gPool3p42_pool42Part0431
    gPool3p42_pool42Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0434 : BasePool := (.node gPool3p42_pool42Part0430
    gPool3p42_pool42Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0435 : BasePool := (.leaf ⟨((-5661, 2448, 4080), (-4752,
    -2589, -5040), (-240, -6480,
    3555)), 0, 4, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0436 : BasePool := (.leaf ⟨((-3915, -6264, 348), (-6120,
    3723, -1836), (1380, -1260,
    -7155)), 0, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0437 : BasePool := (.node gPool3p42_pool42Part0435
    gPool3p42_pool42Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0438 : BasePool := (.leaf ⟨((6435, 1224, -3432), (1080,
    -7293, -576), (-3480, 0,
    -6525)), 0, 6, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0439 : BasePool := (.leaf ⟨((435, 1044, 7308), (-7380,
    -117,
    456), (180, -7320, 1035)), 0,
    6, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0440 : BasePool := (.node gPool3p42_pool42Part0438
    gPool3p42_pool42Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0441 : BasePool := (.node gPool3p42_pool42Part0437
    gPool3p42_pool42Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0442 : BasePool := (.node gPool3p42_pool42Part0434
    gPool3p42_pool42Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0443 : BasePool := (.node gPool3p42_pool42Part0427
    gPool3p42_pool42Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0444 : BasePool := (.node gPool3p42_pool42Part0412
    gPool3p42_pool42Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0445 : BasePool := (.leaf ⟨((-5665, -4730, 470), (-4370,
    4895, -3410), (1870, -2890, -6545)), 3, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0446 : BasePool := (.leaf ⟨((1941, -4212, -5760), (2988,
    -4941, 4620), (-6480, -3540, 405)), 0, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0447 : BasePool := (.node gPool3p42_pool42Part0445
    gPool3p42_pool42Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0448 : BasePool := (.leaf ⟨((4437, 0, 5916), (1584,
    -7125, -1188), (5700, 1980, -4275)), 0, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0449 : BasePool := (.leaf ⟨((-4437, 5220, -2784), (4284,
    435,
    -6012), (-4080, -5220, -3285)), 0, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0450 : BasePool := (.node gPool3p42_pool42Part0448
    gPool3p42_pool42Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0451 : BasePool := (.node gPool3p42_pool42Part0447
    gPool3p42_pool42Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0452 : BasePool := (.leaf ⟨((-6165, 720, 4020),
    (-2304, 5397, -4500), (-3372, -5004, -4275)), 0, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0453 : BasePool := (.leaf ⟨((-3075, -1800, -6480),
    (4104, -6147, -240), (-5328, -3696, 3555)), 0, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0454 : BasePool := (.node gPool3p42_pool42Part0452
    gPool3p42_pool42Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0455 : BasePool := (.leaf ⟨((-867, 3456,
    6480), (0, -6525, 3480), (7344, 408, 765)), 0, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0456 : BasePool := (.leaf ⟨((1245, -2088, -6984),
    (-2520, 6525, -2400), (6840, 2784, 387)), 0, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0457 : BasePool := (.node gPool3p42_pool42Part0455
    gPool3p42_pool42Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0458 : BasePool := (.node gPool3p42_pool42Part0454
    gPool3p42_pool42Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0459 : BasePool := (.node gPool3p42_pool42Part0451
    gPool3p42_pool42Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0460 : BasePool := (.leaf ⟨((3285,
    -6012, 2784), (-5220, -435, 5220), (-4080, -4284, -4437)), 0, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0461 : BasePool := (.leaf ⟨((6645, 2088,
    -2484), (-1080, -3915, -6180), (-3060, 5916, -3213)), 0, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0462 : BasePool := (.node gPool3p42_pool42Part0460
    gPool3p42_pool42Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0463 : BasePool := (.leaf ⟨((51,
    -4500, -5868), (-3060, -5355, 4080), (-6732, 2400, -1899)), 0, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0464 : BasePool := (.leaf ⟨((-3075,
    2448, 6264), (-6480, 765, -3480), (-1800, -6936, 1827)), 0, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0465 : BasePool := (.node gPool3p42_pool42Part0463
    gPool3p42_pool42Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0466 : BasePool := (.node gPool3p42_pool42Part0462
    gPool3p42_pool42Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0467 : BasePool := (.leaf ⟨((-6315, 2844, 2592), (3780,
    5517, 3156), (-720, 4020, -6165)), 0, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0468 : BasePool := (.leaf ⟨((-1485, -1692, -7044),
    (-3780,
    6315, -720), (6180, 3456, -2133)), 0, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0469 : BasePool := (.node gPool3p42_pool42Part0467
    gPool3p42_pool42Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0470 : BasePool := (.leaf ⟨((-1919, 1258, 7030), (7030,
    1615, 1630), (-1258, 7106, -1615)), 1, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0471 : BasePool := (.leaf ⟨((6319, 3142, -2210), (2470,
    -65,
    6970), (2942, -6694, -1105)), 1, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0472 : BasePool := (.node gPool3p42_pool42Part0470
    gPool3p42_pool42Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0473 : BasePool := (.node gPool3p42_pool42Part0469
    gPool3p42_pool42Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0474 : BasePool := (.node gPool3p42_pool42Part0466
    gPool3p42_pool42Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0475 : BasePool := (.node gPool3p42_pool42Part0459
    gPool3p42_pool42Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0476 : BasePool := (.leaf ⟨((-5599, -2182, 4310), (4730,
    -1135, 5570), (-982, 6974, 2255)),
    1, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0477 : BasePool := (.leaf ⟨((6671, -622, -3130), (290,
    -7105, 2030), (-3178, -1954, -6385)), 1, 1,
    12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0478 : BasePool := (.node gPool3p42_pool42Part0476
    gPool3p42_pool42Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0479 : BasePool := (.leaf ⟨((1393, -3926, -6110), (-1274,
    -6257, 3730), (-7150, 350, -1855)), 1,
    1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0480 : BasePool := (.leaf ⟨((-1153, -4654, 5630), (5746,
    -4097, -2210), (4510, 4030, 4255)), 1, 1,
    15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0481 : BasePool := (.node gPool3p42_pool42Part0479
    gPool3p42_pool42Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0482 : BasePool := (.node gPool3p42_pool42Part0478
    gPool3p42_pool42Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0483 : BasePool := (.leaf ⟨((-671, 6970, -2378), (2378,
    2465, 6554), (6970, -170,
    -2465)), 1, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0484 : BasePool := (.leaf ⟨((1519, -4250, -5858), (6758,
    2975, -406), (2590, -5270, 4495)),
    1, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0485 : BasePool := (.node gPool3p42_pool42Part0483
    gPool3p42_pool42Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0486 : BasePool := (.leaf ⟨((1265, 4370, -5830), (-6866,
    -1265, -2438), (-2438, 5830,
    3841)), 1, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0487 : BasePool := (.leaf ⟨((5087, 3950, -3634), (-3950,
    6145, 1150), (3634, 1150, 6337)),
    1, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0488 : BasePool := (.node gPool3p42_pool42Part0486
    gPool3p42_pool42Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0489 : BasePool := (.node gPool3p42_pool42Part0485
    gPool3p42_pool42Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0490 : BasePool := (.node gPool3p42_pool42Part0482
    gPool3p42_pool42Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0491 : BasePool := (.leaf ⟨((1057, -1670, 7126), (1450,
    7105, 1450), (-7174,
    1190, 1343)), 1, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0492 : BasePool := (.leaf ⟨((-1519, -4990, -5242), (7042,
    -2255, 106), (-1670, -4970,
    5215)), 1, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0493 : BasePool := (.node gPool3p42_pool42Part0491
    gPool3p42_pool42Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0494 : BasePool := (.leaf ⟨((5999, 4010, -1618), (682,
    1855,
    7126), (4270, -5930,
    1135)), 1, 2, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0495 : BasePool := (.leaf ⟨((-5599, -3850, 2918), (4682,
    -5425, 1826), (1190, 3230,
    6545)), 1, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0496 : BasePool := (.node gPool3p42_pool42Part0494
    gPool3p42_pool42Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0497 : BasePool := (.node gPool3p42_pool42Part0493
    gPool3p42_pool42Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0498 : BasePool := (.leaf ⟨((833, 5390, 4994), (1870,
    4705,
    -5390),
    (-7106, 1870, -833)), 1, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0499 : BasePool := (.leaf ⟨((-6593, -2630, 2074), (2410,
    -545, 6970), (-2326,
    6890, 1343)), 1, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0500 : BasePool := (.node gPool3p42_pool42Part0498
    gPool3p42_pool42Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0501 : BasePool := (.leaf ⟨((4417, 2650, -5306), (5930,
    -1855, 4010), (106,
    -6650, -3233)), 1, 3, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0502 : BasePool := (.leaf ⟨((6895, -2330, -1310), (406,
    4495, -5858), (2642, 5390,
    4319)), 1, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0503 : BasePool := (.node gPool3p42_pool42Part0501
    gPool3p42_pool42Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0504 : BasePool := (.node gPool3p42_pool42Part0500
    gPool3p42_pool42Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0505 : BasePool := (.node gPool3p42_pool42Part0497
    gPool3p42_pool42Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0506 : BasePool := (.node gPool3p42_pool42Part0490
    gPool3p42_pool42Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0507 : BasePool := (.node gPool3p42_pool42Part0475
    gPool3p42_pool42Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0508 : BasePool := (.node gPool3p42_pool42Part0444
    gPool3p42_pool42Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0509 : BasePool := (.node gPool3p42_pool42Part0381
    gPool3p42_pool42Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p42_pool42Part0510 : BasePool := (.node gPool3p42_pool42Part0254
    gPool3p42_pool42Part0509)

/-- Generated certificate root. -/
noncomputable def pool42 : BasePool := gPool3p42_pool42Part0510

theorem pool42_ok : poolValid 17 29 dirs17 dirs29 pool42 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
