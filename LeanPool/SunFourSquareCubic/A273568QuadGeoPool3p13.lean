/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p13 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool13` for the quad geo pool3p13 case. -/
noncomputable abbrev gPool3p13_pool13Part0000 : BasePool := (.leaf ⟨((-6415, -3430, 1330), (1330,
    -4655, -5590), (3430, -4610, 4655)), 2, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0001 : BasePool := (.leaf ⟨((7295, -670, -1010), (-70,
    -6385,
    3730), (-1210, -3670, -6305)), 2, 0, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0002 : BasePool := (.node gPool3p13_pool13Part0000
    gPool3p13_pool13Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0003 : BasePool := (.leaf ⟨((2465, -6970, -170), (2030,
    545,
    7090), (-6670, -2410, 2095)), 2, 0, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0004 : BasePool := (.leaf ⟨((6895, 2650, 350), (350,
    -1855,
    7150),
    (2650, -6650, -1855)), 2, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0005 : BasePool := (.node gPool3p13_pool13Part0003
    gPool3p13_pool13Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0006 : BasePool := (.node gPool3p13_pool13Part0002
    gPool3p13_pool13Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0007 : BasePool := (.leaf ⟨((3295, -4790, -4570), (6610,
    2095, 2570), (-370, -5230, 5215)), 2, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0008 : BasePool := (.leaf ⟨((-6785, -2570, 1430), (-1870,
    6545,
    2890), (-2270, 2290, -6655)), 2, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0009 : BasePool := (.node gPool3p13_pool13Part0007
    gPool3p13_pool13Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0010 : BasePool := (.leaf ⟨((7055, 1190, 1870), (1090,
    -7295, 530), (1930, -230, -7135)), 2, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0011 : BasePool := (.leaf ⟨((-5455, -3130, -3890), (4930,
    -2465, -4930), (790, -6230, 3905)), 2, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0012 : BasePool := (.node gPool3p13_pool13Part0010
    gPool3p13_pool13Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0013 : BasePool := (.node gPool3p13_pool13Part0009
    gPool3p13_pool13Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0014 : BasePool := (.node gPool3p13_pool13Part0006
    gPool3p13_pool13Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0015 : BasePool := (.leaf ⟨((-6305,
    3670, -1210), (3730, 6385, -70), (1010, -670, -7295)), 2, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0016 : BasePool := (.leaf ⟨((-545, -2030,
    -7090), (6970, -2465, 170), (-2410, -6670, 2095)), 2, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0017 : BasePool := (.node gPool3p13_pool13Part0015
    gPool3p13_pool13Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0018 : BasePool := (.leaf ⟨((7295,
    -1210, 70), (-1010, -6305, -3730), (670, 3670, -6385)), 2, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0019 : BasePool := (.leaf ⟨((6385, 70,
    -3730), (670, -7295, 1010), (-3670, -1210, -6305)), 2, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0020 : BasePool := (.node gPool3p13_pool13Part0018
    gPool3p13_pool13Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0021 : BasePool := (.node gPool3p13_pool13Part0017
    gPool3p13_pool13Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0022 : BasePool := (.leaf ⟨((2975, -3230, -5950), (6650,
    175, 3230), (-1270, -6650, 2975)), 3, 0, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0023 : BasePool := (.leaf ⟨((-3775, -4730, 4250), (-5150,
    -625, -5270), (3730, -5650, -2975)), 3, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0024 : BasePool := (.node gPool3p13_pool13Part0022
    gPool3p13_pool13Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0025 : BasePool := (.leaf ⟨((-4655, 5510, 1630), (2290,
    -145, 7030), (5270, 4930, -1615)), 3, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0026 : BasePool := (.leaf ⟨((-6895, -1310, 2330), (-1910,
    -2095, -6830), (1870, -6970, 1615)), 3, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0027 : BasePool := (.node gPool3p13_pool13Part0025
    gPool3p13_pool13Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0028 : BasePool := (.node gPool3p13_pool13Part0024
    gPool3p13_pool13Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0029 : BasePool := (.node gPool3p13_pool13Part0021
    gPool3p13_pool13Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0030 : BasePool := (.node gPool3p13_pool13Part0014
    gPool3p13_pool13Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0031 : BasePool := (.leaf ⟨((335, 7030, 2270), (-3970,
    -1745, 5990), (6230, -1490, 3695)),
    3, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0032 : BasePool := (.leaf ⟨((-5105, 4310, -3170), (4990,
    2255, -4970), (-1930, -5570, -4465)), 3, 0,
    8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0033 : BasePool := (.node gPool3p13_pool13Part0031
    gPool3p13_pool13Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0034 : BasePool := (.leaf ⟨((-6655, -2270, -2290), (1430,
    -6785, 2570), (-2890, 1870, 6545)), 3,
    0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0035 : BasePool := (.leaf ⟨((6545, -1190, 3230), (3010,
    5345, -4130), (-1670, 4970, 5215)), 3, 0, 15,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0036 : BasePool := (.node gPool3p13_pool13Part0034
    gPool3p13_pool13Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0037 : BasePool := (.node gPool3p13_pool13Part0033
    gPool3p13_pool13Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0038 : BasePool := (.leaf ⟨((-1105, -950, 7250), (-5950,
    -4145, -1450), (4250, -6050,
    -145)), 3, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0039 : BasePool := (.leaf ⟨((-145, -6050, -4250), (-1450,
    -4145, 5950), (-7250, 950,
    -1105)), 4, 0, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0040 : BasePool := (.node gPool3p13_pool13Part0038
    gPool3p13_pool13Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0041 : BasePool := (.leaf ⟨((-2975, 4250, 5270), (3730,
    -3775, 5150), (5650, 4730,
    -625)), 4, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0042 : BasePool := (.leaf ⟨((-145, 6670, 3190), (7370,
    385,
    -470), (-590, 3170, -6655)), 4,
    0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0043 : BasePool := (.node gPool3p13_pool13Part0041
    gPool3p13_pool13Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0044 : BasePool := (.node gPool3p13_pool13Part0040
    gPool3p13_pool13Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0045 : BasePool := (.node gPool3p13_pool13Part0037
    gPool3p13_pool13Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0046 : BasePool := (.leaf ⟨((2095, 2570, -6610), (-5230,
    5215, 370), (4790,
    4570, 3295)), 4, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0047 : BasePool := (.leaf ⟨((6545, 1870, 2890), (2570,
    -6785, -1430), (2290, 2270,
    -6655)), 4, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0048 : BasePool := (.node gPool3p13_pool13Part0046
    gPool3p13_pool13Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0049 : BasePool := (.leaf ⟨((5615, -4130, 2470), (2630,
    -545, -6890), (4030, 6110,
    1055)), 4, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0050 : BasePool := (.leaf ⟨((3213, -5916, -3060), (-1380,
    -3915, 6120), (-6516, -2088,
    -2805)), 0, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0051 : BasePool := (.node gPool3p13_pool13Part0049
    gPool3p13_pool13Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0052 : BasePool := (.node gPool3p13_pool13Part0048
    gPool3p13_pool13Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0053 : BasePool := (.leaf ⟨((6165, -180, 4080), (1836,
    -6477, -3060),
    (3648, 3564, -5355)), 0, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0054 : BasePool := (.leaf ⟨((-3555, -240, 6480), (-3696,
    6147, -1800), (-5328,
    -4104, -3075)), 0, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0055 : BasePool := (.node gPool3p13_pool13Part0053
    gPool3p13_pool13Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0056 : BasePool := (.leaf ⟨((-1827, 6264, 3480), (6840,
    2595, -1080),
    (-2136, 2952, -6435)), 0, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0057 : BasePool := (.leaf ⟨((6525, 2400, -2520), (2784,
    -6813, 720),
    (-2088, -1584, -6915)), 0, 1, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0058 : BasePool := (.node gPool3p13_pool13Part0056
    gPool3p13_pool13Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0059 : BasePool := (.node gPool3p13_pool13Part0055
    gPool3p13_pool13Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0060 : BasePool := (.node gPool3p13_pool13Part0052
    gPool3p13_pool13Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0061 : BasePool := (.node gPool3p13_pool13Part0045
    gPool3p13_pool13Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0062 : BasePool := (.node gPool3p13_pool13Part0030
    gPool3p13_pool13Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0063 : BasePool := (.leaf ⟨((51,
    5868, 4500), (6732, -1899, 2400), (3060, 4080, -5355)), 0, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0064 : BasePool := (.leaf ⟨((-4221, 0,
    6072), (0, -7395, 0), (6072, 0, 4221)), 0, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0065 : BasePool := (.node gPool3p13_pool13Part0063
    gPool3p13_pool13Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0066 : BasePool := (.leaf ⟨((-6699, 0, -3132),
    (2160, 5355, -4620), (2268, -5100, -4851)), 0, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0067 : BasePool := (.leaf ⟨((7029, 1800, -1428),
    (-1080, 6645, 3060), (2028, -2700, 6579)), 0, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0068 : BasePool := (.node gPool3p13_pool13Part0066
    gPool3p13_pool13Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0069 : BasePool := (.node gPool3p13_pool13Part0065
    gPool3p13_pool13Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0070 : BasePool := (.leaf ⟨((7155, 180,
    -1860), (-972, 6645, -3096), (1596, 3240, 6453)), 0, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0071 : BasePool := (.leaf ⟨((-6315, 720, 3780),
    (2592, 6165, 3156), (-2844, 4020, -5517)), 0, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0072 : BasePool := (.node gPool3p13_pool13Part0070
    gPool3p13_pool13Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0073 : BasePool := (.leaf ⟨((-7245, 1380, 540),
    (-132, -3285, 6624), (1476, 6480, 3243)), 0, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0074 : BasePool := (.leaf ⟨((4275, -4020, -4500), (-3372,
    -6165, 2304), (-5004, 720, -5397)), 0, 2, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0075 : BasePool := (.node gPool3p13_pool13Part0073
    gPool3p13_pool13Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0076 : BasePool := (.node gPool3p13_pool13Part0072
    gPool3p13_pool13Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0077 : BasePool := (.node gPool3p13_pool13Part0069
    gPool3p13_pool13Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0078 : BasePool := (.leaf ⟨((-5781,
    180, -4608), (4500, -1395, -5700), (-1008, -7260, 981)), 0, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0079 : BasePool := (.leaf ⟨((-5133,
    -3060, -4356), (-1044, -5355, 4992), (-5220, 4080, 3285)), 0, 3, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0080 : BasePool := (.node gPool3p13_pool13Part0078
    gPool3p13_pool13Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0081 : BasePool := (.leaf ⟨((6165, -4080, 180), (-3648,
    -5355, 3564), (-1836, -3060, -6477)), 0, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0082 : BasePool := (.leaf ⟨((-5931, 4080, -1692), (-2400,
    -5355, -4500), (-3708, -3060, 5619)), 0, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0083 : BasePool := (.node gPool3p13_pool13Part0081
    gPool3p13_pool13Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0084 : BasePool := (.node gPool3p13_pool13Part0080
    gPool3p13_pool13Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0085 : BasePool := (.leaf ⟨((-3285, 5220, 4080), (-6012,
    -435, -4284), (-2784, -5220, 4437)), 0, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0086 : BasePool := (.leaf ⟨((5397, -1260, -4896), (-396,
    -7245, 1428), (-5040, -780, -5355)), 0, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0087 : BasePool := (.node gPool3p13_pool13Part0085
    gPool3p13_pool13Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0088 : BasePool := (.leaf ⟨((-4725, 3480, 4500), (5592,
    3915, 2844), (-1044, 5220, -5133)), 0, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0089 : BasePool := (.leaf ⟨((2133, -720, -7044), (3456,
    -6315, 1692), (-6180, -3780, -1485)), 0, 3, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0090 : BasePool := (.node gPool3p13_pool13Part0088
    gPool3p13_pool13Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0091 : BasePool := (.node gPool3p13_pool13Part0087
    gPool3p13_pool13Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0092 : BasePool := (.node gPool3p13_pool13Part0084
    gPool3p13_pool13Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0093 : BasePool := (.node gPool3p13_pool13Part0077
    gPool3p13_pool13Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0094 : BasePool := (.leaf ⟨((-2763, 6840, -516), (-3816,
    -1995, -6012), (-5700,
    -1980, 4275)), 0, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0095 : BasePool := (.leaf ⟨((-6579, -3060, -1428),
    (-2700,
    6645, -1800), (2028,
    -1080, -7029)), 0, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0096 : BasePool := (.node gPool3p13_pool13Part0094
    gPool3p13_pool13Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0097 : BasePool := (.leaf ⟨((4971, 180, 5472), (1260,
    7155,
    -1380), (-5328,
    1860, 4779)), 0, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0098 : BasePool := (.leaf ⟨((-2805, -180, 6840), (6732,
    -1395, 2724), (1224, 7260,
    693)), 0, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0099 : BasePool := (.node gPool3p13_pool13Part0097
    gPool3p13_pool13Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0100 : BasePool := (.node gPool3p13_pool13Part0096
    gPool3p13_pool13Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0101 : BasePool := (.leaf ⟨((-6477, -180, -3564), (1836,
    6165, -3648),
    (3060, -4080, -5355)), 0, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0102 : BasePool := (.leaf ⟨((-6915, 936, -2448), (2520,
    477,
    -6936), (-720,
    -7320, -765)), 0, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0103 : BasePool := (.node gPool3p13_pool13Part0101
    gPool3p13_pool13Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0104 : BasePool := (.leaf ⟨((6165, 3648, 1836), (-4080,
    5355, 3060), (180,
    -3564, 6477)), 0, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0105 : BasePool := (.leaf ⟨((5355, 0, -5100), (2160,
    6699,
    2268), (4620, -3132,
    4851)), 0, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0106 : BasePool := (.node gPool3p13_pool13Part0104
    gPool3p13_pool13Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0107 : BasePool := (.node gPool3p13_pool13Part0103
    gPool3p13_pool13Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0108 : BasePool := (.node gPool3p13_pool13Part0100
    gPool3p13_pool13Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0109 : BasePool := (.leaf ⟨((2325, -6804, -1728), (-2700,
    -2547,
    6396), (-6480, -1380, -3285)), 0, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0110 : BasePool := (.leaf ⟨((-7245, 1476, 132), (540,
    3243,
    -6624),
    (-1380, -6480, -3285)), 0, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0111 : BasePool := (.node gPool3p13_pool13Part0109
    gPool3p13_pool13Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0112 : BasePool := (.leaf ⟨((-7245, 1380, -540), (1380,
    5301,
    -4968), (-540, -4968, -5451)), 0, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0113 : BasePool := (.leaf ⟨((1395, -7260, 180), (5700,
    981,
    -4608),
    (4500, 1008, 5781)), 0, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0114 : BasePool := (.node gPool3p13_pool13Part0112
    gPool3p13_pool13Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0115 : BasePool := (.node gPool3p13_pool13Part0111
    gPool3p13_pool13Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0116 : BasePool := (.leaf ⟨((-405, -1584, 7212), (-5760,
    4587, 684), (-4620, -5580, -1485)), 0, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0117 : BasePool := (.leaf ⟨((3915, -4776, 4068), (-3480,
    -5643, -3276), (5220, -180, -5235)), 0, 6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0118 : BasePool := (.node gPool3p13_pool13Part0116
    gPool3p13_pool13Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0119 : BasePool := (.leaf ⟨((1995, -2520, -6660),
    (6840, -1245, 2520), (-1980, -6840, 1995)), 0, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0120 : BasePool := (.leaf ⟨((-1855, -1870, 6910),
    (-4570, -5185, -2630), (5510, -4930, 145)), 2, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0121 : BasePool := (.node gPool3p13_pool13Part0119
    gPool3p13_pool13Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0122 : BasePool := (.node gPool3p13_pool13Part0118
    gPool3p13_pool13Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0123 : BasePool := (.node gPool3p13_pool13Part0115
    gPool3p13_pool13Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0124 : BasePool := (.node gPool3p13_pool13Part0108
    gPool3p13_pool13Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0125 : BasePool := (.node gPool3p13_pool13Part0093
    gPool3p13_pool13Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0126 : BasePool := (.node gPool3p13_pool13Part0062
    gPool3p13_pool13Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0127 : BasePool := (.leaf ⟨((4895, -1450, 5350), (-2050,
    -7105, -50), (5150, -1450, -5105)), 2, 0,
    8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0128 : BasePool := (.leaf ⟨((7135, 1930, 230), (1870,
    -7055,
    1190), (530, -1090, -7295)), 2, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0129 : BasePool := (.node gPool3p13_pool13Part0127
    gPool3p13_pool13Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0130 : BasePool := (.leaf ⟨((-3505, 5930, -2690), (530,
    -2785, -6830), (-6490, -3430, 895)), 2, 0, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0131 : BasePool := (.leaf ⟨((6545, 3230, -1190), (-1670,
    5215, 4970), (3010, -4130, 5345)), 2, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0132 : BasePool := (.node gPool3p13_pool13Part0130
    gPool3p13_pool13Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0133 : BasePool := (.node gPool3p13_pool13Part0129
    gPool3p13_pool13Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0134 : BasePool := (.leaf ⟨((5215, 370, -5230), (4570,
    3295,
    4790), (2570, -6610, 2095)), 2, 0, 12,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0135 : BasePool := (.leaf ⟨((6815, -70, -2870), (2030,
    5345,
    4690), (2030, -5110, 4945)), 2, 0, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0136 : BasePool := (.node gPool3p13_pool13Part0134
    gPool3p13_pool13Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0137 : BasePool := (.leaf ⟨((7055, 2030, -890), (170,
    2465,
    6970), (2210, -6670, 2305)), 2, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0138 : BasePool := (.leaf ⟨((-2975, -50, 6770), (5270,
    4625,
    2350), (-4250, 5770, -1825)), 2, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0139 : BasePool := (.node gPool3p13_pool13Part0137
    gPool3p13_pool13Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0140 : BasePool := (.node gPool3p13_pool13Part0136
    gPool3p13_pool13Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0141 : BasePool := (.node gPool3p13_pool13Part0133
    gPool3p13_pool13Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0142 : BasePool := (.leaf ⟨((4255, 1190, -5930), (2210,
    -7055, 170), (-5630, -1870, -4415)),
    3, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0143 : BasePool := (.leaf ⟨((-7265, -370, 1330), (-1370,
    1055, -7190), (170, -7310, -1105)), 3, 0,
    8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0144 : BasePool := (.node gPool3p13_pool13Part0142
    gPool3p13_pool13Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0145 : BasePool := (.leaf ⟨((-4145, -4390, 4270), (-3890,
    -2095, -5930), (4730, -5570, -1135)), 3,
    0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0146 : BasePool := (.leaf ⟨((-5375, -4270, -2750),
    (-1850,
    5375, -4730), (4730, -2750, -4975)), 3, 0,
    11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0147 : BasePool := (.node gPool3p13_pool13Part0145
    gPool3p13_pool13Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0148 : BasePool := (.node gPool3p13_pool13Part0144
    gPool3p13_pool13Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0149 : BasePool := (.leaf ⟨((5425, -2650, 4270), (-3230,
    2975, 5950), (-3850, -6230,
    1025)), 3, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0150 : BasePool := (.leaf ⟨((4655, 5590, -1330), (-4610,
    4655, 3430), (3430, -1330,
    6415)), 3, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0151 : BasePool := (.node gPool3p13_pool13Part0149
    gPool3p13_pool13Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0152 : BasePool := (.leaf ⟨((7055, 1870, 1190), (-170,
    4415,
    -5930), (-2210, 5630,
    4255)), 3, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0153 : BasePool := (.leaf ⟨((-7055, 170, -2210), (-1870,
    -4415, 5630), (-1190, 5930,
    4255)), 3, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0154 : BasePool := (.node gPool3p13_pool13Part0152
    gPool3p13_pool13Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0155 : BasePool := (.node gPool3p13_pool13Part0151
    gPool3p13_pool13Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0156 : BasePool := (.node gPool3p13_pool13Part0148
    gPool3p13_pool13Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0157 : BasePool := (.node gPool3p13_pool13Part0141
    gPool3p13_pool13Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0158 : BasePool := (.leaf ⟨((4495, -3190, -4930), (-2590,
    4495, -5270), (5270, 4930, 1615)), 4, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0159 : BasePool := (.leaf ⟨((-5185, 4930, 1870), (2630,
    145,
    6910), (4570, 5510, -1855)), 4, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0160 : BasePool := (.node gPool3p13_pool13Part0158
    gPool3p13_pool13Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0161 : BasePool := (.leaf ⟨((6305, 3730, -1010), (3670,
    -6385,
    -670), (-1210, 70, -7295)), 4, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0162 : BasePool := (.leaf ⟨((6385, -70, -3730), (-670,
    -7295, -1010),
    (-3670, 1210, -6305)), 4, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0163 : BasePool := (.node gPool3p13_pool13Part0161
    gPool3p13_pool13Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0164 : BasePool := (.node gPool3p13_pool13Part0160
    gPool3p13_pool13Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0165 : BasePool := (.leaf ⟨((2575, 2270, -6550), (4550,
    -5825, -230), (-5230, -3950, -3425)), 4, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0166 : BasePool := (.leaf ⟨((3695, -5990, -2270), (-1490,
    1745, -7030), (6230, 3970, -335)), 4, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0167 : BasePool := (.node gPool3p13_pool13Part0165
    gPool3p13_pool13Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0168 : BasePool := (.leaf ⟨((5215, -5230, -370), (2570,
    2095, 6610), (-4570, -4790, 3295)), 4, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0169 : BasePool := (.leaf ⟨((2975, -6650, 1270), (3230,
    175,
    -6650), (5950, 3230, 2975)), 4, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0170 : BasePool := (.node gPool3p13_pool13Part0168
    gPool3p13_pool13Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0171 : BasePool := (.node gPool3p13_pool13Part0167
    gPool3p13_pool13Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0172 : BasePool := (.node gPool3p13_pool13Part0164
    gPool3p13_pool13Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0173 : BasePool := (.leaf ⟨((5185, -3970,
    3470), (5270, 3745, -3590), (170, 4990, 5455)), 4, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0174 : BasePool := (.leaf ⟨((-1615, 7030, 1630),
    (-4930, 145, -5510), (-5270, -2290, 4655)), 4, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0175 : BasePool := (.node gPool3p13_pool13Part0173
    gPool3p13_pool13Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0176 : BasePool := (.leaf ⟨((-6645, 3240,
    -180), (-3096, -6453, -1860), (-972, -1596, 7155)), 0, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0177 : BasePool := (.leaf ⟨((5835, 3780, 2520),
    (4284, -3213, -5100), (-1512, 5484, -4725)), 0, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0178 : BasePool := (.node gPool3p13_pool13Part0176
    gPool3p13_pool13Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0179 : BasePool := (.node gPool3p13_pool13Part0175
    gPool3p13_pool13Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0180 : BasePool := (.leaf ⟨((1269,
    -2508, -6840), (-2508, -6669, 1980), (-6840, 1980, -1995)), 0, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0181 : BasePool := (.leaf ⟨((4365,
    -3780, -4620), (5796, 4053, 2160), (1428, -4896, 5355)), 0, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0182 : BasePool := (.node gPool3p13_pool13Part0180
    gPool3p13_pool13Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0183 : BasePool := (.leaf ⟨((-4437, 4284, -4080), (5220,
    435, -5220), (-2784, -6012, -3285)), 0, 1, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0184 : BasePool := (.leaf ⟨((-6147, -3696, -1800), (-240,
    3555, -6480), (4104, -5328, -3075)), 0, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0185 : BasePool := (.node gPool3p13_pool13Part0183
    gPool3p13_pool13Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0186 : BasePool := (.node gPool3p13_pool13Part0182
    gPool3p13_pool13Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0187 : BasePool := (.node gPool3p13_pool13Part0179
    gPool3p13_pool13Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0188 : BasePool := (.node gPool3p13_pool13Part0172
    gPool3p13_pool13Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0189 : BasePool := (.node gPool3p13_pool13Part0157
    gPool3p13_pool13Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0190 : BasePool := (.leaf ⟨((-4437, 4284, 4080), (-5220,
    -5235, -180), (2784,
    -2988, 6165)), 0, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0191 : BasePool := (.leaf ⟨((7293, 1224, 0), (1080,
    -6435,
    3480), (576, -3432,
    -6525)), 0, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0192 : BasePool := (.node gPool3p13_pool13Part0190
    gPool3p13_pool13Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0193 : BasePool := (.leaf ⟨((4779, 5472, -1380), (5328,
    -4971, -1260), (-1860,
    -180, -7155)), 0, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0194 : BasePool := (.leaf ⟨((765, -4080, -6120), (-1104,
    -6147, 3960), (-7272, 504,
    -1245)), 0, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0195 : BasePool := (.node gPool3p13_pool13Part0193
    gPool3p13_pool13Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0196 : BasePool := (.node gPool3p13_pool13Part0192
    gPool3p13_pool13Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0197 : BasePool := (.leaf ⟨((-7245, 540, 1380), (1476,
    3243,
    6480),
    (-132, 6624, -3285)), 0, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0198 : BasePool := (.leaf ⟨((-4851, 3060, -4668), (-5580,
    -2805, 3960),
    (-132, 6120, 4149)), 0, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0199 : BasePool := (.node gPool3p13_pool13Part0197
    gPool3p13_pool13Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0200 : BasePool := (.leaf ⟨((-3843, 4080, -4824), (-5424,
    765, 4968),
    (3240, 6120, 2595)), 0, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0201 : BasePool := (.leaf ⟨((-6477, 3060, -1836), (-3564,
    -5355, 3648), (180,
    4080, 6165)), 0, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0202 : BasePool := (.node gPool3p13_pool13Part0200
    gPool3p13_pool13Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0203 : BasePool := (.node gPool3p13_pool13Part0199
    gPool3p13_pool13Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0204 : BasePool := (.node gPool3p13_pool13Part0196
    gPool3p13_pool13Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0205 : BasePool := (.leaf ⟨((-6813, 2400, -1584), (2784,
    6525, -2088), (720, -2520, -6915)), 0, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0206 : BasePool := (.leaf ⟨((5235, -180, -5220), (2988,
    6165,
    2784), (4284, -4080, 4437)), 0, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0207 : BasePool := (.node gPool3p13_pool13Part0205
    gPool3p13_pool13Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0208 : BasePool := (.leaf ⟨((-2595, 1080, 6840), (2952,
    -6435,
    2136), (6264, 3480, 1827)), 0, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0209 : BasePool := (.leaf ⟨((3789, 2700, -5748), (180,
    6645,
    3240),
    (6348, -1800, 3339)), 0, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0210 : BasePool := (.node gPool3p13_pool13Part0208
    gPool3p13_pool13Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0211 : BasePool := (.node gPool3p13_pool13Part0207
    gPool3p13_pool13Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0212 : BasePool := (.leaf ⟨((6525, 2520, -2400), (2088,
    1245,
    6984), (2784, -6840, 387)), 0, 2, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0213 : BasePool := (.leaf ⟨((5931, -2400, 3708), (-4080,
    -5355, 3060),
    (1692, -4500, -5619)), 0, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0214 : BasePool := (.node gPool3p13_pool13Part0212
    gPool3p13_pool13Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0215 : BasePool := (.leaf ⟨((-4275, -1980, 5700), (6012,
    -1995,
    3816), (516, 6840, 2763)), 0, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0216 : BasePool := (.leaf ⟨((6165, 720, 4020), (2592,
    -6315,
    -2844),
    (3156, 3780, -5517)), 0, 2, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0217 : BasePool := (.node gPool3p13_pool13Part0215
    gPool3p13_pool13Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0218 : BasePool := (.node gPool3p13_pool13Part0214
    gPool3p13_pool13Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0219 : BasePool := (.node gPool3p13_pool13Part0211
    gPool3p13_pool13Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0220 : BasePool := (.node gPool3p13_pool13Part0204
    gPool3p13_pool13Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0221 : BasePool := (.leaf ⟨((-4437, -4080,
    4284), (-2784, -3285, -6012), (5220, -5220, 435)), 0, 2, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0222 : BasePool := (.leaf ⟨((-7155, -1380,
    1260), (-348, -3915, -6264), (1836, -6120, 3723)), 0, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0223 : BasePool := (.node gPool3p13_pool13Part0221
    gPool3p13_pool13Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0224 : BasePool := (.leaf ⟨((-981,
    7260, -1008), (-5700, -1395, -4500), (-4608, 180, 5781)), 0, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0225 : BasePool := (.leaf ⟨((-5661,
    -240, 4752), (4080, 3555, 5040), (-2448, 6480, -2589)), 0, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0226 : BasePool := (.node gPool3p13_pool13Part0224
    gPool3p13_pool13Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0227 : BasePool := (.node gPool3p13_pool13Part0223
    gPool3p13_pool13Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0228 : BasePool := (.leaf ⟨((5355, -4620, -2160), (-1428,
    -4365, 5796), (-4896, -3780, -4053)), 0, 2, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0229 : BasePool := (.leaf ⟨((-4437, 1860, -5616), (5916,
    1395, -4212), (0, -7020, -2325)), 0, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0230 : BasePool := (.node gPool3p13_pool13Part0228
    gPool3p13_pool13Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0231 : BasePool := (.leaf ⟨((819, -5100, -5292), (-780,
    -5355, 5040), (-7308, 0, -1131)), 0, 3, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0232 : BasePool := (.leaf ⟨((7029,
    1800, 1428), (-1080, 6645, -3060), (-2028, 2700, 6579)), 0, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0233 : BasePool := (.node gPool3p13_pool13Part0231
    gPool3p13_pool13Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0234 : BasePool := (.node gPool3p13_pool13Part0230
    gPool3p13_pool13Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0235 : BasePool := (.node gPool3p13_pool13Part0227
    gPool3p13_pool13Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0236 : BasePool := (.leaf ⟨((6669, -1980, 2508), (1980,
    -1995, -6840), (2508, 6840, -1269)), 0, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0237 : BasePool := (.leaf ⟨((3285, -6480, -1380), (1728,
    2325, -6804), (6396, 2700, 2547)), 0, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0238 : BasePool := (.node gPool3p13_pool13Part0236
    gPool3p13_pool13Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0239 : BasePool := (.leaf ⟨((117, 7320, 1044), (456,
    1035,
    -7308), (-7380, 180, -435)), 0, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0240 : BasePool := (.leaf ⟨((1827,
    -6840, -2136), (-6264, -2595, 2952), (-3480, 1080, -6435)), 0, 3, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0241 : BasePool := (.node gPool3p13_pool13Part0239
    gPool3p13_pool13Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0242 : BasePool := (.node gPool3p13_pool13Part0238
    gPool3p13_pool13Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0243 : BasePool := (.leaf ⟨((4149, 5700, -2232), (1860,
    1395, 7020), (5832, -4500, -651)), 0, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0244 : BasePool := (.leaf ⟨((-2325, 6480, 2700), (-6048,
    -405, -4236), (-3564, -3540, 5427)), 0, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0245 : BasePool := (.node gPool3p13_pool13Part0243
    gPool3p13_pool13Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0246 : BasePool := (.leaf ⟨((3213, -5100, -4284), (-5484,
    -4725, 1512), (-3780, 2520, -5835)), 0, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0247 : BasePool := (.leaf ⟨((6909, 2160, -1512), (-2160,
    2205, -6720), (-1512, 6720, 2691)), 0, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0248 : BasePool := (.node gPool3p13_pool13Part0246
    gPool3p13_pool13Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0249 : BasePool := (.node gPool3p13_pool13Part0245
    gPool3p13_pool13Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0250 : BasePool := (.node gPool3p13_pool13Part0242
    gPool3p13_pool13Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0251 : BasePool := (.node gPool3p13_pool13Part0235
    gPool3p13_pool13Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0252 : BasePool := (.node gPool3p13_pool13Part0220
    gPool3p13_pool13Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0253 : BasePool := (.node gPool3p13_pool13Part0189
    gPool3p13_pool13Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0254 : BasePool := (.node gPool3p13_pool13Part0126
    gPool3p13_pool13Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0255 : BasePool := (.leaf ⟨((3189, -1260, -6552), (-1260,
    -7245,
    780), (-6552, 780, -3339)), 0, 3, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0256 : BasePool := (.leaf ⟨((6453, 3240, 1596), (3096,
    -6645, 972),
    (1860, -180, -7155)), 0, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0257 : BasePool := (.node gPool3p13_pool13Part0255
    gPool3p13_pool13Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0258 : BasePool := (.leaf ⟨((6915, 2520, -720), (2088,
    -6525,
    -2784), (-1584, 2400, -6813)), 0, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0259 : BasePool := (.leaf ⟨((6453, 1860, 3096), (-1596,
    7155,
    -972), (-3240, 180, 6645)), 0, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0260 : BasePool := (.node gPool3p13_pool13Part0258
    gPool3p13_pool13Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0261 : BasePool := (.node gPool3p13_pool13Part0257
    gPool3p13_pool13Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0262 : BasePool := (.leaf ⟨((-7317, -180, 1056), (1044,
    435, 7308), (-240, 7380, -405)), 0, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0263 : BasePool := (.leaf ⟨((3213, -5100, -4284), (84,
    -4725,
    5688), (-6660, -2520, -1995)), 0, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0264 : BasePool := (.node gPool3p13_pool13Part0262
    gPool3p13_pool13Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0265 : BasePool := (.leaf ⟨((-477, 7320, 936), (-6936,
    -765, 2448), (2520, -720, 6915)), 0, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0266 : BasePool := (.leaf ⟨((3339, 780, -6552), (-780,
    -7245,
    -1260), (-6552, 1260, -3189)), 0, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0267 : BasePool := (.node gPool3p13_pool13Part0265
    gPool3p13_pool13Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0268 : BasePool := (.node gPool3p13_pool13Part0264
    gPool3p13_pool13Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0269 : BasePool := (.node gPool3p13_pool13Part0261
    gPool3p13_pool13Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0270 : BasePool := (.leaf ⟨((-6477, -3060,
    1836), (1836, 405, 7152), (-3060, 6720, 405)), 0, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0271 : BasePool := (.leaf ⟨((-5835, 1512, 4284),
    (-2520, 4725, -5100), (-3780, -5484, -3213)), 0, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0272 : BasePool := (.node gPool3p13_pool13Part0270
    gPool3p13_pool13Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0273 : BasePool := (.leaf ⟨((6645, 3060,
    -1080), (2700, -6579, -2028), (-1800, 1428, -7029)), 0, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0274 : BasePool := (.leaf ⟨((-2595, 6120,
    3240), (-3240, -4131, 5208), (6120, 408, 4131)), 0, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0275 : BasePool := (.node gPool3p13_pool13Part0273
    gPool3p13_pool13Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0276 : BasePool := (.node gPool3p13_pool13Part0272
    gPool3p13_pool13Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0277 : BasePool := (.leaf ⟨((-7245, -1428, -396), (-780,
    5355, -5040), (1260, -4896, -5397)), 0, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0278 : BasePool := (.leaf ⟨((-4275, -1836, 5748), (4500,
    3723, 4536), (-4020, 6120, -1035)), 0, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0279 : BasePool := (.node gPool3p13_pool13Part0277
    gPool3p13_pool13Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0280 : BasePool := (.leaf ⟨((1245, 2088, -6984), (2520,
    6525, 2400), (6840, -2784, 387)), 0, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0281 : BasePool := (.leaf ⟨((-7245,
    780, 1260), (-780, 3339, -6552), (-1260, -6552, -3189)), 0, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0282 : BasePool := (.node gPool3p13_pool13Part0280
    gPool3p13_pool13Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0283 : BasePool := (.node gPool3p13_pool13Part0279
    gPool3p13_pool13Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0284 : BasePool := (.node gPool3p13_pool13Part0276
    gPool3p13_pool13Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0285 : BasePool := (.node gPool3p13_pool13Part0269
    gPool3p13_pool13Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0286 : BasePool := (.leaf ⟨((-5355, -3060, 4080), (-4500,
    5619, -1692), (-2400, -3708, -5931)), 0,
    6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0287 : BasePool := (.leaf ⟨((4275, -6012, 516), (-1980,
    -1995, -6840), (5700, 3816, -2763)), 0, 6, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0288 : BasePool := (.node gPool3p13_pool13Part0286
    gPool3p13_pool13Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0289 : BasePool := (.leaf ⟨((-7245, -540, -1380), (540,
    5451, -4968), (1380, -4968, -5301)), 0, 6,
    9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0290 : BasePool := (.leaf ⟨((-4725, -1044, 5592), (-4500,
    5133, -2844), (-3480, -5220, -3915)), 0, 6, 10,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0291 : BasePool := (.node gPool3p13_pool13Part0289
    gPool3p13_pool13Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0292 : BasePool := (.node gPool3p13_pool13Part0288
    gPool3p13_pool13Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0293 : BasePool := (.leaf ⟨((-1485, 7236, -348), (-3780,
    -1077, -6264), (-6180, -1080,
    3915)), 0, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0294 : BasePool := (.leaf ⟨((-4725, 84, 5688), (-5100,
    3213,
    -4284), (-2520, -6660,
    -1995)), 0, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0295 : BasePool := (.node gPool3p13_pool13Part0293
    gPool3p13_pool13Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0296 : BasePool := (.leaf ⟨((3915, -4068, -4776), (5220,
    5235, -180), (3480,
    -3276, 5643)), 0, 6, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0297 : BasePool := (.leaf ⟨((6525, 2784, 2088), (-2400,
    387,
    6984), (2520, -6840,
    1245)), 0, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0298 : BasePool := (.node gPool3p13_pool13Part0296
    gPool3p13_pool13Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0299 : BasePool := (.node gPool3p13_pool13Part0295
    gPool3p13_pool13Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0300 : BasePool := (.node gPool3p13_pool13Part0292
    gPool3p13_pool13Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0301 : BasePool := (.leaf ⟨((7155, 1380, 1260), (1860,
    -4779,
    -5328), (-180, 5472, -4971)), 0, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0302 : BasePool := (.leaf ⟨((-5355, -2400, -4500), (4080,
    -5931,
    -1692), (-3060, -3708, 5619)), 0, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0303 : BasePool := (.node gPool3p13_pool13Part0301
    gPool3p13_pool13Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0304 : BasePool := (.leaf ⟨((-5355, 3648, -3564), (4080,
    6165, 180), (3060, -1836, -6477)), 0, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0305 : BasePool := (.leaf ⟨((-2805, 5580, 3960), (-3060,
    -4851,
    4668), (6120, 132, 4149)), 0, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0306 : BasePool := (.node gPool3p13_pool13Part0304
    gPool3p13_pool13Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0307 : BasePool := (.node gPool3p13_pool13Part0303
    gPool3p13_pool13Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0308 : BasePool := (.leaf ⟨((-3905, 4510, 4370), (1610,
    -4255, 5830), (6070, 4030, 1265)), 2, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0309 : BasePool := (.leaf ⟨((5345, -4130, 3010), (4970,
    5215,
    -1670), (-1190, 3230, 6545)), 4, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0310 : BasePool := (.node gPool3p13_pool13Part0308
    gPool3p13_pool13Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0311 : BasePool := (.leaf ⟨((7055, -1190, 1870), (-1090,
    -7295, -530), (1930, 230, -7135)), 4, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0312 : BasePool := (.leaf ⟨((-2815, 5770, 3670), (2030,
    4495,
    -5510), (-6530, -1090, -3295)), 4, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0313 : BasePool := (.node gPool3p13_pool13Part0311
    gPool3p13_pool13Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0314 : BasePool := (.node gPool3p13_pool13Part0310
    gPool3p13_pool13Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0315 : BasePool := (.node gPool3p13_pool13Part0307
    gPool3p13_pool13Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0316 : BasePool := (.node gPool3p13_pool13Part0300
    gPool3p13_pool13Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0317 : BasePool := (.node gPool3p13_pool13Part0285
    gPool3p13_pool13Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0318 : BasePool := (.leaf ⟨((-2975, 50, 6770), (-5270,
    4625,
    -2350), (-4250, -5770, -1825)), 4, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0319 : BasePool := (.leaf ⟨((5185, 2630, -4570), (-4930,
    145, -5510), (-1870, 6910, 1855)), 4, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0320 : BasePool := (.node gPool3p13_pool13Part0318
    gPool3p13_pool13Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0321 : BasePool := (.leaf ⟨((117, -1044, -7320), (-7380,
    435, -180), (456, 7308, -1035)), 0, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0322 : BasePool := (.leaf ⟨((2325, -2700, -6480), (-6804,
    -2547, -1380), (-1728, 6396, -3285)), 0, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0323 : BasePool := (.node gPool3p13_pool13Part0321
    gPool3p13_pool13Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0324 : BasePool := (.node gPool3p13_pool13Part0320
    gPool3p13_pool13Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0325 : BasePool := (.leaf ⟨((4941, -4212, -3540), (-2988,
    1941, -6480), (4620, 5760, -405)), 0, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0326 : BasePool := (.leaf ⟨((-4275, 5700, 1980), (516,
    2763,
    -6840), (-6012, -3816, -1995)), 0, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0327 : BasePool := (.node gPool3p13_pool13Part0325
    gPool3p13_pool13Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0328 : BasePool := (.leaf ⟨((-651, 2232, 7020), (-5832,
    4149, -1860), (-4500, -5700, 1395)), 0, 1, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0329 : BasePool := (.leaf ⟨((7155, -180, -1860), (972,
    6645,
    3096), (1596, -3240, 6453)), 0, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0330 : BasePool := (.node gPool3p13_pool13Part0328
    gPool3p13_pool13Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0331 : BasePool := (.node gPool3p13_pool13Part0327
    gPool3p13_pool13Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0332 : BasePool := (.node gPool3p13_pool13Part0324
    gPool3p13_pool13Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0333 : BasePool := (.leaf ⟨((-405, 4620, 5760), (7212,
    1485,
    -684), (-1584, 5580, -4587)),
    0, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0334 : BasePool := (.leaf ⟨((3213, 1380, -6516), (5916,
    -3915, 2088), (-3060, -6120, -2805)), 0,
    2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0335 : BasePool := (.node gPool3p13_pool13Part0333
    gPool3p13_pool13Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0336 : BasePool := (.leaf ⟨((-405, 7380, 240), (7308,
    435,
    -1044), (-1056, 180, -7317)), 0,
    3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0337 : BasePool := (.leaf ⟨((-5643, 3960, -2676), (1224,
    -2805, -6732), (-4620, -5580, 1485)), 0, 3,
    13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0338 : BasePool := (.node gPool3p13_pool13Part0336
    gPool3p13_pool13Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0339 : BasePool := (.node gPool3p13_pool13Part0335
    gPool3p13_pool13Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0340 : BasePool := (.leaf ⟨((-7155, -1380, -1260), (-348,
    -3915, 6264), (-1836, 6120,
    3723)), 0, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0341 : BasePool := (.leaf ⟨((7293, -1080, 576), (-1224,
    -6435, 3432), (0, -3480, -6525)),
    0, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0342 : BasePool := (.node gPool3p13_pool13Part0340
    gPool3p13_pool13Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0343 : BasePool := (.leaf ⟨((5355, 5100, 0), (4620,
    -4851,
    -3132), (-2160, 2268, -6699)),
    0, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0344 : BasePool := (.leaf ⟨((1395, -1860, -7020), (-5700,
    4149, -2232), (4500, 5832, -651)), 0, 6,
    9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0345 : BasePool := (.node gPool3p13_pool13Part0343
    gPool3p13_pool13Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0346 : BasePool := (.node gPool3p13_pool13Part0342
    gPool3p13_pool13Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0347 : BasePool := (.node gPool3p13_pool13Part0339
    gPool3p13_pool13Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0348 : BasePool := (.node gPool3p13_pool13Part0332
    gPool3p13_pool13Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0349 : BasePool := (.leaf ⟨((-1995, 6840, 1980), (6840,
    1269, 2508),
    (1980, 2508, -6669)), 0, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0350 : BasePool := (.leaf ⟨((7155, 972, -1596), (180,
    -6645,
    -3240), (-1860,
    3096, -6453)), 0, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0351 : BasePool := (.node gPool3p13_pool13Part0349
    gPool3p13_pool13Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0352 : BasePool := (.leaf ⟨((-1995, -1980, 6840), (1980,
    6669, 2508),
    (-6840, 2508, -1269)), 0, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0353 : BasePool := (.leaf ⟨((7265, 1370, -170), (-842,
    5119,
    5270), (1094,
    -5158, 5185)), 2, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0354 : BasePool := (.node gPool3p13_pool13Part0352
    gPool3p13_pool13Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0355 : BasePool := (.node gPool3p13_pool13Part0351
    gPool3p13_pool13Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0356 : BasePool := (.leaf ⟨((-2737, 3434, 5950), (-2134,
    5663,
    -4250), (-6530, -3290, -1105)), 2, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0357 : BasePool := (.leaf ⟨((-5185, 170, -5270), (2602,
    6511,
    -2350), (4586, -3502, -4625)), 2, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0358 : BasePool := (.node gPool3p13_pool13Part0356
    gPool3p13_pool13Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0359 : BasePool := (.leaf ⟨((-161, -6698, -3130), (-2650,
    2975, -6230), (6902, 986, -2465)), 2, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0360 : BasePool := (.leaf ⟨((-4415, -170, 5930), (-3382,
    -6001,
    -2690), (4874, -4318, 3505)), 2, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0361 : BasePool := (.node gPool3p13_pool13Part0359
    gPool3p13_pool13Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0362 : BasePool := (.node gPool3p13_pool13Part0358
    gPool3p13_pool13Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0363 : BasePool := (.node gPool3p13_pool13Part0355
    gPool3p13_pool13Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0364 : BasePool := (.leaf ⟨((3857, -5974,
    -2030), (6026, 4193, -890), (1870, -1190, 7055)), 2, 1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0365 : BasePool := (.leaf ⟨((4561, -4802, 3290),
    (-4130, -5615, -2470), (4102, -314, -6145)), 2, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0366 : BasePool := (.node gPool3p13_pool13Part0364
    gPool3p13_pool13Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0367 : BasePool := (.leaf ⟨((-5473, -2914,
    4030), (2914, 2977, 6110), (-4030, 6110, -1055)), 2, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0368 : BasePool := (.leaf ⟨((-6001, 782, -4250),
    (3730, -2735, -5770), (-2182, -6826, 1825)), 2, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0369 : BasePool := (.node gPool3p13_pool13Part0367
    gPool3p13_pool13Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0370 : BasePool := (.node gPool3p13_pool13Part0366
    gPool3p13_pool13Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0371 : BasePool := (.leaf ⟨((-1855,
    5510, 4570), (-5642, -4031, 2570), (4406, -2842, 5215)), 2, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0372 : BasePool := (.leaf ⟨((3793, -6326,
    530), (-2774, -2207, -6490), (5710, 3130, -3505)), 2, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0373 : BasePool := (.node gPool3p13_pool13Part0371
    gPool3p13_pool13Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0374 : BasePool := (.leaf ⟨((-5665,
    4730, -470), (4118, 5249, 3190), (2374, 2182, -6655)), 2, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0375 : BasePool := (.leaf ⟨((6641, 638,
    3190), (-2750, 4975, 4730), (-1738, -5434, 4705)), 2, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0376 : BasePool := (.node gPool3p13_pool13Part0374
    gPool3p13_pool13Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0377 : BasePool := (.node gPool3p13_pool13Part0373
    gPool3p13_pool13Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0378 : BasePool := (.node gPool3p13_pool13Part0370
    gPool3p13_pool13Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0379 : BasePool := (.node gPool3p13_pool13Part0363
    gPool3p13_pool13Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0380 : BasePool := (.node gPool3p13_pool13Part0348
    gPool3p13_pool13Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0381 : BasePool := (.node gPool3p13_pool13Part0317
    gPool3p13_pool13Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0382 : BasePool := (.leaf ⟨((-2975, -4250, 5270), (-4022,
    -3521, -5110), (5446, -4922,
    -895)), 2, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0383 : BasePool := (.leaf ⟨((4895, 3410, -4370), (5518,
    -3551, 3410), (-526, -5518,
    -4895)), 2, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0384 : BasePool := (.node gPool3p13_pool13Part0382
    gPool3p13_pool13Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0385 : BasePool := (.leaf ⟨((3247, -6554, -1090), (-4454,
    -1247, -5770), (4930,
    3190, -4495)), 2, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0386 : BasePool := (.leaf ⟨((6671, 1490, -2822), (1778,
    3695, 6154), (2650, -6230,
    2975)), 2, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0387 : BasePool := (.node gPool3p13_pool13Part0385
    gPool3p13_pool13Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0388 : BasePool := (.node gPool3p13_pool13Part0384
    gPool3p13_pool13Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0389 : BasePool := (.leaf ⟨((-5777, 1090, -4486), (-530,
    -7295, -1090),
    (-4586, -530, 5777)), 2, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0390 : BasePool := (.leaf ⟨((-5423, 4930, 986), (4370,
    3905,
    4510), (2486,
    3890, -5777)), 2, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0391 : BasePool := (.node gPool3p13_pool13Part0389
    gPool3p13_pool13Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0392 : BasePool := (.leaf ⟨((-1135, 5930, 4270), (7126,
    1855, -682), (-1618,
    4010, -5999)), 2, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0393 : BasePool := (.leaf ⟨((-3535, -1270, 6370), (-6154,
    2975, -2822), (-2078,
    -6650, -2479)), 2, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0394 : BasePool := (.node gPool3p13_pool13Part0392
    gPool3p13_pool13Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0395 : BasePool := (.node gPool3p13_pool13Part0391
    gPool3p13_pool13Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0396 : BasePool := (.node gPool3p13_pool13Part0388
    gPool3p13_pool13Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0397 : BasePool := (.leaf ⟨((-3695, -2270, 5990), (-2546,
    -5825, -3778), (5878, -3950, 2129)), 2, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0398 : BasePool := (.leaf ⟨((-4961, 5410, -898), (-2402,
    -1055, 6914), (4930, 4930, 2465)), 2, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0399 : BasePool := (.node gPool3p13_pool13Part0397
    gPool3p13_pool13Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0400 : BasePool := (.leaf ⟨((1777, -6890, -2014),
    (6890, 1055, 2470), (-2014, -2470, 6673)), 2, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0401 : BasePool := (.leaf ⟨((6769, -2750, 1142),
    (-1358, -5375, -4894), (2650, 4270, -5425)), 2, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0402 : BasePool := (.node gPool3p13_pool13Part0400
    gPool3p13_pool13Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0403 : BasePool := (.node gPool3p13_pool13Part0399
    gPool3p13_pool13Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0404 : BasePool := (.leaf ⟨((5455,
    -170, -4990), (-4954, -1105, -5378), (-622, 7310, -929)), 2, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0405 : BasePool := (.leaf ⟨((6719, 2210,
    2158), (2158, -7055, 506), (2210, 170, -7055)), 2, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0406 : BasePool := (.node gPool3p13_pool13Part0404
    gPool3p13_pool13Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0407 : BasePool := (.leaf ⟨((6545, -1870,
    2890), (2446, 6895, -1078), (-2422, 1910, 6721)), 2, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0408 : BasePool := (.leaf ⟨((-7265, 370, -1330),
    (-686, 5215, 5198), (1198, 5230, -5089)), 2, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0409 : BasePool := (.node gPool3p13_pool13Part0407
    gPool3p13_pool13Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0410 : BasePool := (.node gPool3p13_pool13Part0406
    gPool3p13_pool13Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0411 : BasePool := (.node gPool3p13_pool13Part0403
    gPool3p13_pool13Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0412 : BasePool := (.node gPool3p13_pool13Part0396
    gPool3p13_pool13Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0413 : BasePool := (.leaf ⟨((-2207, 3130, 6326), (-6490,
    -3505, -530), (2774, -5710, 3793)), 2, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0414 : BasePool := (.leaf ⟨((5809, -4310, 1538), (4538,
    5105, -2834), (590, 3170, 6655)), 2, 3, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0415 : BasePool := (.node gPool3p13_pool13Part0413
    gPool3p13_pool13Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0416 : BasePool := (.leaf ⟨((5599, -4730, -982), (2182,
    1135, 6974), (-4310, -5570, 2255)), 2, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0417 : BasePool := (.leaf ⟨((6769, 2650, 1358), (1142,
    -5425, 4894), (2750, -4270, -5375)), 2, 3, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0418 : BasePool := (.node gPool3p13_pool13Part0416
    gPool3p13_pool13Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0419 : BasePool := (.node gPool3p13_pool13Part0415
    gPool3p13_pool13Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0420 : BasePool := (.leaf ⟨((1007, -4570, -5726), (6650,
    -1855, 2650), (-3074, -5510, 3857)), 2, 3, 8,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0421 : BasePool := (.leaf ⟨((6593, -2410, 2326), (2630,
    545,
    -6890), (2074, 6970, 1343)), 2, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0422 : BasePool := (.node gPool3p13_pool13Part0420
    gPool3p13_pool13Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0423 : BasePool := (.leaf ⟨((49, -4610, -5782), (-4418,
    -4655, 3674), (-5930, 3430, -2785)), 2, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0424 : BasePool := (.leaf ⟨((-2609, 6910, 362), (638,
    -145,
    7366), (6890, 2630, -545)), 2, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0425 : BasePool := (.node gPool3p13_pool13Part0423
    gPool3p13_pool13Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0426 : BasePool := (.node gPool3p13_pool13Part0422
    gPool3p13_pool13Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0427 : BasePool := (.node gPool3p13_pool13Part0419
    gPool3p13_pool13Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0428 : BasePool := (.leaf ⟨((-5375, -4730, 1850), (-5066,
    5185, -1462), (-362, -2330, -7009)), 2,
    3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0429 : BasePool := (.leaf ⟨((6271, -3890, -478), (-1822,
    -2095, -6854), (3470, 5930, -2735)), 2, 3,
    15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0430 : BasePool := (.node gPool3p13_pool13Part0428
    gPool3p13_pool13Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0431 : BasePool := (.leaf ⟨((799, -1010, -7282), (782,
    7295,
    -926), (7310, -670, 895)), 2, 3,
    17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0432 : BasePool := (.leaf ⟨((6511, 3010, -1798), (3298,
    -6545, 986), (-1190, -1670, -7105)), 2, 3, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0433 : BasePool := (.node gPool3p13_pool13Part0431
    gPool3p13_pool13Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0434 : BasePool := (.node gPool3p13_pool13Part0430
    gPool3p13_pool13Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0435 : BasePool := (.leaf ⟨((145, 4930, 5510), (-3950,
    -4607, 4226), (6250, -3026, 2543)), 2,
    6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0436 : BasePool := (.leaf ⟨((6305, -3730, -1010), (3170,
    3887, 5434), (-2210, -5066, 4913)), 2, 6, 5,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0437 : BasePool := (.node gPool3p13_pool13Part0435
    gPool3p13_pool13Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0438 : BasePool := (.leaf ⟨((-6545, 2890, -1870), (-3430,
    -5137, 4066), (290, 4466, 5887)), 2, 6, 6,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0439 : BasePool := (.leaf ⟨((-1615, 6698, 2686), (-2330,
    -3089, 6302), (6830, 530, 2785)), 2, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0440 : BasePool := (.node gPool3p13_pool13Part0438
    gPool3p13_pool13Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0441 : BasePool := (.node gPool3p13_pool13Part0437
    gPool3p13_pool13Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0442 : BasePool := (.node gPool3p13_pool13Part0434
    gPool3p13_pool13Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0443 : BasePool := (.node gPool3p13_pool13Part0427
    gPool3p13_pool13Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0444 : BasePool := (.node gPool3p13_pool13Part0412
    gPool3p13_pool13Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0445 : BasePool := (.leaf ⟨((-5215, 4406, 2842), (-4570,
    -1855, -5510),
    (-2570, -5642, 4031)), 2, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0446 : BasePool := (.leaf ⟨((-7295, 70, -1210), (-1210,
    -847, 7246), (-70,
    7346, 847)), 2, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0447 : BasePool := (.node gPool3p13_pool13Part0445
    gPool3p13_pool13Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0448 : BasePool := (.leaf ⟨((-4415, 4846, 3422), (1870,
    5185, -4930), (-5630,
    -2078, -4321)), 2, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0449 : BasePool := (.leaf ⟨((-5185, -4702, 2386), (-1870,
    -1489, -6998), (4930,
    -5510, -145)), 2, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0450 : BasePool := (.node gPool3p13_pool13Part0448
    gPool3p13_pool13Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0451 : BasePool := (.node gPool3p13_pool13Part0447
    gPool3p13_pool13Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0452 : BasePool := (.leaf ⟨((6545, 470, -3410), (1190,
    -7183,
    1294), (-3230, -1694, -6433)), 2, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0453 : BasePool := (.leaf ⟨((-1615, 6698, 2686), (-6970,
    -2161,
    1198), (1870, -2270, 6785)), 2, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0454 : BasePool := (.node gPool3p13_pool13Part0452
    gPool3p13_pool13Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0455 : BasePool := (.leaf ⟨((-2975, 3394, 5858), (3230,
    6335,
    -2030), (-5950, 1742, -4031)), 2, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0456 : BasePool := (.leaf ⟨((-3647, -2446, 5950), (3746,
    4753,
    4250), (-5230, 5110, -1105)), 3, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0457 : BasePool := (.node gPool3p13_pool13Part0455
    gPool3p13_pool13Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0458 : BasePool := (.node gPool3p13_pool13Part0454
    gPool3p13_pool13Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0459 : BasePool := (.node gPool3p13_pool13Part0451
    gPool3p13_pool13Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0460 : BasePool := (.leaf ⟨((5809, -238,
    4570), (2290, 6545, -2570), (-3962, 3434, 5215)), 3, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0461 : BasePool := (.leaf ⟨((-671, 3122, 6670),
    (4690, 5345, -2030), (-5678, 4046, -2465)), 3, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0462 : BasePool := (.node gPool3p13_pool13Part0460
    gPool3p13_pool13Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0463 : BasePool := (.leaf ⟨((385, -6670, -3170),
    (-4798, -2639, 4970), (-5614, 1798, -4465)), 3, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0464 : BasePool := (.leaf ⟨((1777, -2014, -6890),
    (-2014, 6673, -2470), (6890, 2470, 1055)), 3, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0465 : BasePool := (.node gPool3p13_pool13Part0463
    gPool3p13_pool13Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0466 : BasePool := (.node gPool3p13_pool13Part0462
    gPool3p13_pool13Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0467 : BasePool := (.leaf ⟨((-3247,
    -4046, 5270), (2254, 4847, 5110), (-6250, 3850, -895)), 3, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0468 : BasePool := (.leaf ⟨((4321, 2078,
    -5630), (-4930, 5185, -1870), (3422, 4846, 4415)), 3, 1, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0469 : BasePool := (.node gPool3p13_pool13Part0467
    gPool3p13_pool13Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0470 : BasePool := (.leaf ⟨((-6239,
    398, -3950), (1870, 6785, -2270), (3502, -2914, -5825)), 3, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0471 : BasePool := (.leaf ⟨((-6001, 1882,
    3890), (4250, 3775, 4730), (-782, 6074, -4145)), 3, 1, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0472 : BasePool := (.node gPool3p13_pool13Part0470
    gPool3p13_pool13Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0473 : BasePool := (.node gPool3p13_pool13Part0469
    gPool3p13_pool13Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0474 : BasePool := (.node gPool3p13_pool13Part0466
    gPool3p13_pool13Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0475 : BasePool := (.node gPool3p13_pool13Part0459
    gPool3p13_pool13Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0476 : BasePool := (.leaf ⟨((1489, -1870, -6998), (-4702,
    5185, -2386), (5510, 4930, -145)), 3, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0477 : BasePool := (.leaf ⟨((-5249, 5150, -782), (1682,
    625,
    -7174), (-4930, -5270, -1615)), 3, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0478 : BasePool := (.node gPool3p13_pool13Part0476
    gPool3p13_pool13Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0479 : BasePool := (.leaf ⟨((5185, -1870, 4930), (-4846,
    -4415, 3422), (2078, -5630, -4321)), 3, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0480 : BasePool := (.leaf ⟨((2209, -6370, -3038), (-3038,
    2015, -6434), (6370, 3170, -2015)), 3, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0481 : BasePool := (.node gPool3p13_pool13Part0479
    gPool3p13_pool13Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0482 : BasePool := (.node gPool3p13_pool13Part0478
    gPool3p13_pool13Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0483 : BasePool := (.leaf ⟨((7313, 1090, 134), (370,
    -3295,
    6610), (1034, -6530, -3313)), 3, 2, 6,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0484 : BasePool := (.leaf ⟨((-2737, 5950, 3434), (-5410,
    -4145, 2870), (4234, -1450, 5887)), 3, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0485 : BasePool := (.node gPool3p13_pool13Part0483
    gPool3p13_pool13Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0486 : BasePool := (.leaf ⟨((5713, -1450, -4466), (-1450,
    6145, -3850), (4466, 3850, 4463)), 3, 2, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0487 : BasePool := (.leaf ⟨((-5263, 3010, -4234), (4690,
    5345, -2030), (2234, -4130, -5713)), 3, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0488 : BasePool := (.node gPool3p13_pool13Part0486
    gPool3p13_pool13Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0489 : BasePool := (.node gPool3p13_pool13Part0485
    gPool3p13_pool13Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0490 : BasePool := (.node gPool3p13_pool13Part0482
    gPool3p13_pool13Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0491 : BasePool := (.leaf ⟨((-5089, 1330, 5198), (-1198,
    -7265, 686), (5230, -370, 5215)),
    3, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0492 : BasePool := (.leaf ⟨((2095, -5230, -4790), (-3746,
    3425, -5378), (6022, 3950, -1679)), 3, 2,
    9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0493 : BasePool := (.node gPool3p13_pool13Part0491
    gPool3p13_pool13Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0494 : BasePool := (.leaf ⟨((4591, -3730, 4438), (2738,
    6385, 2534), (-5110, 70, 5345)), 3, 2, 9,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0495 : BasePool := (.leaf ⟨((-6127, -1430, -3886), (470,
    6655, -3190), (4114, -2890, -5423)), 3, 2, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0496 : BasePool := (.node gPool3p13_pool13Part0494
    gPool3p13_pool13Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0497 : BasePool := (.node gPool3p13_pool13Part0493
    gPool3p13_pool13Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0498 : BasePool := (.leaf ⟨((-4577, 1490, 5614), (-5410,
    -3695, -3430), (2114, -6230, 3377)),
    3, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0499 : BasePool := (.leaf ⟨((-7055, -1870, -1190), (-286,
    4705, -5698), (2198, -5390, -4561)), 3,
    2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0500 : BasePool := (.node gPool3p13_pool13Part0498
    gPool3p13_pool13Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0501 : BasePool := (.leaf ⟨((-5473, 4030, -2914), (-4030,
    -1055, 6110), (2914, 6110, 2977)),
    3, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0502 : BasePool := (.leaf ⟨((-5329, -230, -5122), (-1178,
    -7135, 1546), (-4990, 1930, 5105)), 3,
    2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0503 : BasePool := (.node gPool3p13_pool13Part0501
    gPool3p13_pool13Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0504 : BasePool := (.node gPool3p13_pool13Part0500
    gPool3p13_pool13Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0505 : BasePool := (.node gPool3p13_pool13Part0497
    gPool3p13_pool13Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0506 : BasePool := (.node gPool3p13_pool13Part0490
    gPool3p13_pool13Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0507 : BasePool := (.node gPool3p13_pool13Part0475
    gPool3p13_pool13Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0508 : BasePool := (.node gPool3p13_pool13Part0444
    gPool3p13_pool13Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0509 : BasePool := (.node gPool3p13_pool13Part0381
    gPool3p13_pool13Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p13_pool13Part0510 : BasePool := (.node gPool3p13_pool13Part0254
    gPool3p13_pool13Part0509)

/-- Generated certificate root. -/
noncomputable def pool13 : BasePool := gPool3p13_pool13Part0510

theorem pool13_ok : poolValid 17 29 dirs17 dirs29 pool13 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
