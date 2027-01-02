/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p27 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool27` for the quad geo pool3p27 case. -/
noncomputable abbrev gPool3p27_pool27Part0000 : BasePool := (.leaf ⟨((-145, -3190, 6670), (-7390,
    -145, -230), (230, -6670, -3185)), 2, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0001 : BasePool := (.leaf ⟨((2305, 5770, 4010), (3470,
    2735,
    -5930), (-6110, 3730, -1855)), 2, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0002 : BasePool := (.node gPool3p27_pool27Part0000
    gPool3p27_pool27Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0003 : BasePool := (.leaf ⟨((-7105, 2030, -290), (1670,
    6335, 3430), (1190, 3230, -6545)), 2, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0004 : BasePool := (.leaf ⟨((-1105, -6970, -2210),
    (-6530,
    -65,
    3470), (-3290, 2470, -6145)), 2, 0, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0005 : BasePool := (.node gPool3p27_pool27Part0003
    gPool3p27_pool27Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0006 : BasePool := (.node gPool3p27_pool27Part0002
    gPool3p27_pool27Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0007 : BasePool := (.leaf ⟨((2975, 6230, 2650),
    (-5950, 1025, 4270), (3230, -3850, 5425)), 2, 0, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0008 : BasePool := (.leaf ⟨((4495, -4930, 3190), (2330,
    5185, 4730), (-5390, -1870, 4705)), 3, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0009 : BasePool := (.node gPool3p27_pool27Part0007
    gPool3p27_pool27Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0010 : BasePool := (.leaf ⟨((1855, 6110, 3730), (-4010,
    -2305, 5770), (5930, -3470, 2735)), 3, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0011 : BasePool := (.leaf ⟨((1055, -6890, -2470), (-6110,
    545,
    -4130), (4030, 2630, -5615)), 3, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0012 : BasePool := (.node gPool3p27_pool27Part0010
    gPool3p27_pool27Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0013 : BasePool := (.node gPool3p27_pool27Part0009
    gPool3p27_pool27Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0014 : BasePool := (.node gPool3p27_pool27Part0006
    gPool3p27_pool27Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0015 : BasePool := (.leaf ⟨((-1745, 6770,
    2410), (4730, -785, 5630), (5410, 2870, -4145)), 3, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0016 : BasePool := (.leaf ⟨((-145, -7370, 590),
    (6670, -385, -3170), (3190, 470, 6655)), 3, 0, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0017 : BasePool := (.node gPool3p27_pool27Part0015
    gPool3p27_pool27Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0018 : BasePool := (.leaf ⟨((-785, 2870, -6770),
    (5630, -4145, -2410), (-4730, -5410, -1745)), 3, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0019 : BasePool := (.leaf ⟨((-5825, 3950, -2270),
    (230, -3425, -6550), (-4550, -5230, 2575)), 3, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0020 : BasePool := (.node gPool3p27_pool27Part0018
    gPool3p27_pool27Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0021 : BasePool := (.node gPool3p27_pool27Part0017
    gPool3p27_pool27Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0022 : BasePool := (.leaf ⟨((5215,
    -5230, 370), (2570, 2095, -6610), (4570, 4790, 3295)), 3, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0023 : BasePool := (.leaf ⟨((4495, -1090,
    5770), (5510, 3295, -3670), (-2030, 6530, 2815)), 3, 0, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0024 : BasePool := (.node gPool3p27_pool27Part0022
    gPool3p27_pool27Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0025 : BasePool := (.leaf ⟨((-2975,
    -5650, 3730), (-5270, -625, -5150), (4250, -4730, -3775)), 3, 0, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0026 : BasePool := (.leaf ⟨((-2465,
    -6070, 3430), (-4930, -1055, -5410), (4930, -4090, -3695)), 3, 0, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0027 : BasePool := (.node gPool3p27_pool27Part0025
    gPool3p27_pool27Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0028 : BasePool := (.node gPool3p27_pool27Part0024
    gPool3p27_pool27Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0029 : BasePool := (.node gPool3p27_pool27Part0021
    gPool3p27_pool27Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0030 : BasePool := (.node gPool3p27_pool27Part0014
    gPool3p27_pool27Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0031 : BasePool := (.leaf ⟨((-65, 6530, 3470), (6970,
    -1105,
    2210), (2470, 3290, -6145)), 4, 0, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0032 : BasePool := (.leaf ⟨((-385, -6670, -3170), (7370,
    -145, -590), (470, -3190, 6655)), 2, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0033 : BasePool := (.node gPool3p27_pool27Part0031
    gPool3p27_pool27Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0034 : BasePool := (.leaf ⟨((4495, -2030, 5510), (-5770,
    -2815, 3670), (1090, -6530, -3295)), 2, 0, 13,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0035 : BasePool := (.leaf ⟨((2305, -5770, -4010), (-3470,
    2735, -5930), (6110, 3730, -1855)), 3, 0, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0036 : BasePool := (.node gPool3p27_pool27Part0034
    gPool3p27_pool27Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0037 : BasePool := (.node gPool3p27_pool27Part0033
    gPool3p27_pool27Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0038 : BasePool := (.leaf ⟨((1055, -7310, 370), (7190,
    1105,
    1330), (-1370, 170, 7265)), 4,
    0, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0039 : BasePool := (.leaf ⟨((-7295, 1190, 230), (-1090,
    -7055, 1930), (530, 1870, 7135)), 4, 0, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0040 : BasePool := (.node gPool3p27_pool27Part0038
    gPool3p27_pool27Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0041 : BasePool := (.leaf ⟨((1855, 6110, -3730), (-4010,
    -2305, -5770), (-5930, 3470, 2735)), 4, 0,
    6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0042 : BasePool := (.leaf ⟨((4945, -4690, 2870), (-5110,
    -5345, 70), (2030, -2030, -6815)), 4, 0, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0043 : BasePool := (.node gPool3p27_pool27Part0041
    gPool3p27_pool27Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0044 : BasePool := (.node gPool3p27_pool27Part0040
    gPool3p27_pool27Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0045 : BasePool := (.node gPool3p27_pool27Part0037
    gPool3p27_pool27Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0046 : BasePool := (.leaf ⟨((-145, -7250, 1450), (4250,
    1105, 5950), (-6050, 950,
    4145)), 4, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0047 : BasePool := (.leaf ⟨((-5835, 2520, 3780), (4536,
    3573, 4620), (-252, 5964, -4365)),
    0, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0048 : BasePool := (.node gPool3p27_pool27Part0046
    gPool3p27_pool27Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0049 : BasePool := (.leaf ⟨((765, -4080, 6120), (-5424,
    3843, 3240), (-4968, -4824,
    -2595)), 0, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0050 : BasePool := (.leaf ⟨((6525, -3480, 0), (-408,
    -765,
    7344), (-3456, -6480, -867)),
    0, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0051 : BasePool := (.node gPool3p27_pool27Part0049
    gPool3p27_pool27Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0052 : BasePool := (.node gPool3p27_pool27Part0048
    gPool3p27_pool27Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0053 : BasePool := (.leaf ⟨((1539, -6840, -2352), (-1080,
    -2595, 6840), (-7152,
    -1080, -1539)), 0, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0054 : BasePool := (.leaf ⟨((2763, 5700, 3816), (-516,
    4275,
    -6012), (-6840, 1980,
    1995)), 0, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0055 : BasePool := (.node gPool3p27_pool27Part0053
    gPool3p27_pool27Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0056 : BasePool := (.leaf ⟨((-6579, 2700, -2028), (3060,
    6645, -1080), (1428,
    -1800, -7029)), 0, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0057 : BasePool := (.leaf ⟨((4725, -5100, -2520), (-5484,
    -3213, -3780), (1512,
    4284, -5835)), 0, 4, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0058 : BasePool := (.node gPool3p27_pool27Part0056
    gPool3p27_pool27Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0059 : BasePool := (.node gPool3p27_pool27Part0055
    gPool3p27_pool27Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0060 : BasePool := (.node gPool3p27_pool27Part0052
    gPool3p27_pool27Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0061 : BasePool := (.node gPool3p27_pool27Part0045
    gPool3p27_pool27Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0062 : BasePool := (.node gPool3p27_pool27Part0030
    gPool3p27_pool27Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0063 : BasePool := (.leaf ⟨((-435, -5220,
    5220), (-4284, 4437, 4080), (-6012, -2784, -3285)), 0, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0064 : BasePool := (.leaf ⟨((-765, 6120, -4080),
    (3096, -3453, -5760), (-6672, -2304, -2205)), 0, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0065 : BasePool := (.node gPool3p27_pool27Part0063
    gPool3p27_pool27Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0066 : BasePool := (.leaf ⟨((4365, -4620,
    -3780), (-5964, -3573, -2520), (-252, 4536, -5835)), 0, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0067 : BasePool := (.leaf ⟨((3213, 5916,
    -3060), (-6180, 3915, 1080), (2484, 2088, 6645)), 0, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0068 : BasePool := (.node gPool3p27_pool27Part0066
    gPool3p27_pool27Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0069 : BasePool := (.node gPool3p27_pool27Part0065
    gPool3p27_pool27Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0070 : BasePool := (.leaf ⟨((-2805, -3060, 6120), (5364,
    3123, 4020), (-4248, 5964, 1035)), 0, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0071 : BasePool := (.leaf ⟨((6165, -4020, 720), (-3156,
    -5517, -3780), (2592, 2844, -6315)), 0, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0072 : BasePool := (.node gPool3p27_pool27Part0070
    gPool3p27_pool27Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0073 : BasePool := (.leaf ⟨((-3915, -5916, 2088), (-6180,
    3213, -2484), (1080, -3060, -6645)), 0, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0074 : BasePool := (.leaf ⟨((3555, 3696, -5328), (-240,
    6147, 4104), (6480, -1800, 3075)), 0, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0075 : BasePool := (.node gPool3p27_pool27Part0073
    gPool3p27_pool27Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0076 : BasePool := (.node gPool3p27_pool27Part0072
    gPool3p27_pool27Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0077 : BasePool := (.node gPool3p27_pool27Part0069
    gPool3p27_pool27Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0078 : BasePool := (.leaf ⟨((-3905, -4930, 3890), (6230,
    -2465, 3130), (-790, 4930, 5455)),
    4, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0079 : BasePool := (.leaf ⟨((335, -2270, 7030), (-6230,
    3695, 1490), (-3970, -5990, -1745)), 4, 0,
    6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0080 : BasePool := (.node gPool3p27_pool27Part0078
    gPool3p27_pool27Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0081 : BasePool := (.leaf ⟨((6305, -1010, 3730), (-1210,
    -7295, 70), (3670, -670, -6385)), 4, 0,
    6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0082 : BasePool := (.leaf ⟨((2465, 6970, -170), (-2030,
    545,
    -7090), (-6670, 2410, 2095)), 4, 0, 6,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0083 : BasePool := (.node gPool3p27_pool27Part0081
    gPool3p27_pool27Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0084 : BasePool := (.node gPool3p27_pool27Part0080
    gPool3p27_pool27Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0085 : BasePool := (.leaf ⟨((-2015, -6370, 3170), (6970,
    -1105, 2210), (-1430, 3590, 6305)),
    4, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0086 : BasePool := (.leaf ⟨((-2465, -3130, 6230), (-4930,
    5455, 790), (-4930, -3890, -3905)), 4,
    0, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0087 : BasePool := (.node gPool3p27_pool27Part0085
    gPool3p27_pool27Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0088 : BasePool := (.leaf ⟨((-1131, -7308, 0), (-5292,
    819,
    -5100), (5040, -780, -5355)), 0,
    1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0089 : BasePool := (.leaf ⟨((-405, 3060, -6720), (-1836,
    6477, 3060), (7152, 1836, 405)), 0, 1, 3,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0090 : BasePool := (.node gPool3p27_pool27Part0088
    gPool3p27_pool27Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0091 : BasePool := (.node gPool3p27_pool27Part0087
    gPool3p27_pool27Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0092 : BasePool := (.node gPool3p27_pool27Part0084
    gPool3p27_pool27Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0093 : BasePool := (.node gPool3p27_pool27Part0077
    gPool3p27_pool27Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0094 : BasePool := (.leaf ⟨((-6147, 504, -4080), (3960,
    -1245, -6120),
    (-1104, -7272, 765)), 0, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0095 : BasePool := (.leaf ⟨((387, -6984, 2400), (-6840,
    -1245, -2520), (2784,
    -2088, -6525)), 0, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0096 : BasePool := (.node gPool3p27_pool27Part0094
    gPool3p27_pool27Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0097 : BasePool := (.leaf ⟨((3723, -1836, 6120), (-4500,
    4275, 4020),
    (-4536, -5748, 1035)), 0, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0098 : BasePool := (.leaf ⟨((3213, 4284, -5100), (6660,
    -1995, 2520), (84,
    -5688, -4725)), 0, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0099 : BasePool := (.node gPool3p27_pool27Part0097
    gPool3p27_pool27Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0100 : BasePool := (.node gPool3p27_pool27Part0096
    gPool3p27_pool27Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0101 : BasePool := (.leaf ⟨((-765, -6120, 4080), (-3096,
    -3453,
    -5760), (6672, -2304, -2205)), 0, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0102 : BasePool := (.leaf ⟨((-1077, -7236, -1080),
    (-3780,
    1485,
    -6180), (6264, -348, -3915)), 0, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0103 : BasePool := (.node gPool3p27_pool27Part0101
    gPool3p27_pool27Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0104 : BasePool := (.leaf ⟨((5643, -4776, 180), (-3480,
    -3915, 5220), (-3276, -4068, -5235)), 0, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0105 : BasePool := (.leaf ⟨((1941, -4212, 5760), (2988,
    -4941, -4620), (6480, 3540, 405)), 0, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0106 : BasePool := (.node gPool3p27_pool27Part0104
    gPool3p27_pool27Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0107 : BasePool := (.node gPool3p27_pool27Part0103
    gPool3p27_pool27Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0108 : BasePool := (.node gPool3p27_pool27Part0100
    gPool3p27_pool27Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0109 : BasePool := (.leaf ⟨((387, 2400,
    -6984), (-2784, 6525, 2088), (6840, 2520, 1245)), 0, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0110 : BasePool := (.leaf ⟨((7293, 0, 1224),
    (-576, -6525, 3432), (1080, -3480, -6435)), 0, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0111 : BasePool := (.node gPool3p27_pool27Part0109
    gPool3p27_pool27Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0112 : BasePool := (.leaf ⟨((765, -6480,
    -3480), (2448, -3075, 6264), (-6936, -1800, 1827)), 0, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0113 : BasePool := (.leaf ⟨((2421, 6840,
    -1428), (-6120, 2805, 3060), (3372, 180, 6579)), 0, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0114 : BasePool := (.node gPool3p27_pool27Part0112
    gPool3p27_pool27Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0115 : BasePool := (.node gPool3p27_pool27Part0111
    gPool3p27_pool27Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0116 : BasePool := (.leaf ⟨((-6645,
    -180, -3240), (-972, 7155, 1596), (3096, 1860, -6453)), 0, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0117 : BasePool := (.leaf ⟨((-6315, 720,
    -3780), (2592, 6165, -3156), (2844, -4020, -5517)), 0, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0118 : BasePool := (.node gPool3p27_pool27Part0116
    gPool3p27_pool27Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0119 : BasePool := (.leaf ⟨((6435,
    -3480, -1080), (-3432, -6525, 576), (-1224, 0, -7293)), 0, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0120 : BasePool := (.leaf ⟨((5133, -5220,
    -1044), (4356, 3285, 4992), (-3060, -4080, 5355)), 0, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0121 : BasePool := (.node gPool3p27_pool27Part0119
    gPool3p27_pool27Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0122 : BasePool := (.node gPool3p27_pool27Part0118
    gPool3p27_pool27Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0123 : BasePool := (.node gPool3p27_pool27Part0115
    gPool3p27_pool27Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0124 : BasePool := (.node gPool3p27_pool27Part0108
    gPool3p27_pool27Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0125 : BasePool := (.node gPool3p27_pool27Part0093
    gPool3p27_pool27Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0126 : BasePool := (.node gPool3p27_pool27Part0062
    gPool3p27_pool27Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0127 : BasePool := (.leaf ⟨((5397, -5040, -396), (-4896,
    -5355, 1428), (-1260, -780,
    -7245)), 0, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0128 : BasePool := (.leaf ⟨((-5835, 3780, -2520), (-252,
    -4365, -5964), (-4536, -4620,
    3573)), 0, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0129 : BasePool := (.node gPool3p27_pool27Part0127
    gPool3p27_pool27Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0130 : BasePool := (.leaf ⟨((2781, -408, 6840), (-5592,
    4131, 2520), (-3960, -6120,
    1245)), 0, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0131 : BasePool := (.leaf ⟨((2325, 2700, -6480), (6804,
    -2547, 1380), (-1728, -6396,
    -3285)), 0, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0132 : BasePool := (.node gPool3p27_pool27Part0130
    gPool3p27_pool27Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0133 : BasePool := (.node gPool3p27_pool27Part0129
    gPool3p27_pool27Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0134 : BasePool := (.leaf ⟨((-483, -7056, -2160), (-2160,
    2205, -6720),
    (7056, 192, -2205)), 0, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0135 : BasePool := (.leaf ⟨((2547, 6804, 1380), (2700,
    -2325, 6480), (6396,
    -1728, -3285)), 0, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0136 : BasePool := (.node gPool3p27_pool27Part0134
    gPool3p27_pool27Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0137 : BasePool := (.leaf ⟨((3213, -4284, 5100), (-6660,
    -1995, 2520),
    (-84, -5688, -4725)), 0, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0138 : BasePool := (.leaf ⟨((-7317, 1056, -180), (-240,
    -405, 7380), (1044,
    7308, 435)), 0, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0139 : BasePool := (.node gPool3p27_pool27Part0137
    gPool3p27_pool27Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0140 : BasePool := (.node gPool3p27_pool27Part0136
    gPool3p27_pool27Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0141 : BasePool := (.node gPool3p27_pool27Part0133
    gPool3p27_pool27Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0142 : BasePool := (.leaf ⟨((405, -3540, 6480), (4236,
    5427,
    2700), (-6048, 3564, 2325)), 0, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0143 : BasePool := (.leaf ⟨((-4275, 4500, 4020), (1836,
    -3723, 6120),
    (5748, 4536, 1035)), 0, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0144 : BasePool := (.node gPool3p27_pool27Part0142
    gPool3p27_pool27Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0145 : BasePool := (.leaf ⟨((51, -5868, 4500), (-6732,
    -1899, -2400),
    (3060, -4080, -5355)), 0, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0146 : BasePool := (.leaf ⟨((3213, -2484, 6180), (-3060,
    -6645, -1080),
    (5916, -2088, -3915)), 0, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0147 : BasePool := (.node gPool3p27_pool27Part0145
    gPool3p27_pool27Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0148 : BasePool := (.node gPool3p27_pool27Part0144
    gPool3p27_pool27Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0149 : BasePool := (.leaf ⟨((-6477, 1836, -3060), (-3060,
    405, 6720), (1836, 7152, 405)), 0, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0150 : BasePool := (.leaf ⟨((-5835, 4284, 1512), (3780,
    3213,
    5484), (2520, 5100, -4725)), 0, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0151 : BasePool := (.node gPool3p27_pool27Part0149
    gPool3p27_pool27Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0152 : BasePool := (.leaf ⟨((1245, 3960, -6120), (-6840,
    2781,
    408), (2520, 5592, 4131)), 0, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0153 : BasePool := (.leaf ⟨((-2205, -6672, 2304), (-4080,
    -765, -6120),
    (5760, -3096, -3453)), 0, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0154 : BasePool := (.node gPool3p27_pool27Part0152
    gPool3p27_pool27Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0155 : BasePool := (.node gPool3p27_pool27Part0151
    gPool3p27_pool27Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0156 : BasePool := (.node gPool3p27_pool27Part0148
    gPool3p27_pool27Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0157 : BasePool := (.node gPool3p27_pool27Part0141
    gPool3p27_pool27Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0158 : BasePool := (.leaf ⟨((-1485, 348,
    -7236), (-6180, -3915, 1080), (-3780, 6264, 1077)), 0, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0159 : BasePool := (.leaf ⟨((3285, -4992,
    -4356), (-4080, -5355, 3060), (-5220, 1044, -5133)), 0, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0160 : BasePool := (.node gPool3p27_pool27Part0158
    gPool3p27_pool27Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0161 : BasePool := (.leaf ⟨((2205,
    -6720, -2160), (-6720, -2691, 1512), (-2160, 1512, -6909)), 0, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0162 : BasePool := (.leaf ⟨((3285,
    6396, 1728), (1380, -2547, 6804), (6480, -2700, -2325)), 0, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0163 : BasePool := (.node gPool3p27_pool27Part0161
    gPool3p27_pool27Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0164 : BasePool := (.node gPool3p27_pool27Part0160
    gPool3p27_pool27Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0165 : BasePool := (.leaf ⟨((-7125, 1188, 1584), (1980,
    4275, 5700), (0, 5916, -4437)), 0, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0166 : BasePool := (.leaf ⟨((1395,
    7020, 1860), (4500, 651, -5832), (-5700, 2232, -4149)), 0, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0167 : BasePool := (.node gPool3p27_pool27Part0165
    gPool3p27_pool27Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0168 : BasePool := (.leaf ⟨((405,
    -6720, 3060), (-240, 3051, 6732), (-7380, -468, -51)), 0, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0169 : BasePool := (.leaf ⟨((1395, 4500,
    -5700), (-7020, -651, -2232), (-1860, 5832, 4149)), 0, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0170 : BasePool := (.node gPool3p27_pool27Part0168
    gPool3p27_pool27Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0171 : BasePool := (.node gPool3p27_pool27Part0167
    gPool3p27_pool27Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0172 : BasePool := (.node gPool3p27_pool27Part0164
    gPool3p27_pool27Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0173 : BasePool := (.leaf ⟨((-2595, -6264, 2952), (-6840,
    1827, -2136), (1080, -3480, -6435)), 0, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0174 : BasePool := (.leaf ⟨((3285, 6396, -1728), (1380,
    -2547, -6804), (-6480, 2700, -2325)), 0, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0175 : BasePool := (.node gPool3p27_pool27Part0173
    gPool3p27_pool27Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0176 : BasePool := (.leaf ⟨((-4725, 5592, 1044), (3480,
    3915, -5220), (-4500, -2844, -5133)), 0, 6, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0177 : BasePool := (.leaf ⟨((765, -7272, -1104), (-6120,
    -1245, 3960), (-4080, 504, -6147)), 0, 6, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0178 : BasePool := (.node gPool3p27_pool27Part0176
    gPool3p27_pool27Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0179 : BasePool := (.node gPool3p27_pool27Part0175
    gPool3p27_pool27Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0180 : BasePool := (.leaf ⟨((145, -6910, 2630), (5510,
    1855,
    4570), (-4930, 1870, 5185)), 4, 0, 12,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0181 : BasePool := (.leaf ⟨((-3843, -4824, 4080), (3240,
    2595, 6120), (-5424, 4968, 765)), 0, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0182 : BasePool := (.node gPool3p27_pool27Part0180
    gPool3p27_pool27Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0183 : BasePool := (.leaf ⟨((2325, 0, 7020), (-5616,
    4437,
    1860), (-4212, -5916, 1395)), 0, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0184 : BasePool := (.leaf ⟨((2325, -2700, 6480), (-6804,
    -2547, 1380), (1728, -6396, -3285)), 0, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0185 : BasePool := (.node gPool3p27_pool27Part0183
    gPool3p27_pool27Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0186 : BasePool := (.node gPool3p27_pool27Part0182
    gPool3p27_pool27Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0187 : BasePool := (.node gPool3p27_pool27Part0179
    gPool3p27_pool27Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0188 : BasePool := (.node gPool3p27_pool27Part0172
    gPool3p27_pool27Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0189 : BasePool := (.node gPool3p27_pool27Part0157
    gPool3p27_pool27Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0190 : BasePool := (.leaf ⟨((-3243, 1476, -6480), (540,
    7245, 1380), (6624,
    132, -3285)), 0, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0191 : BasePool := (.leaf ⟨((3339, 6552, 780), (6552,
    -3189,
    -1260), (-780, 1260,
    -7245)), 0, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0192 : BasePool := (.node gPool3p27_pool27Part0190
    gPool3p27_pool27Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0193 : BasePool := (.leaf ⟨((1485, 3780, -6180), (7236,
    -1077, 1080), (-348,
    -6264, -3915)), 0, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0194 : BasePool := (.leaf ⟨((-7155, 1260, -1380), (1836,
    3723, -6120), (-348,
    -6264, -3915)), 0, 1, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0195 : BasePool := (.node gPool3p27_pool27Part0193
    gPool3p27_pool27Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0196 : BasePool := (.node gPool3p27_pool27Part0192
    gPool3p27_pool27Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0197 : BasePool := (.leaf ⟨((-2205, 2160, -6720), (7056,
    483,
    -2160), (-192, -7056, -2205)), 0, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0198 : BasePool := (.leaf ⟨((-2805, -6840, -180), (-1224,
    693,
    -7260), (6732, -2724, -1395)), 0, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0199 : BasePool := (.node gPool3p27_pool27Part0197
    gPool3p27_pool27Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0200 : BasePool := (.leaf ⟨((3213, -6516, -1380), (-3060,
    -2805, 6120), (-5916, -2088, -3915)), 0, 1, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0201 : BasePool := (.leaf ⟨((2781, 6840, 408), (-3960,
    1245,
    6120), (5592, -2520, 4131)), 0, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0202 : BasePool := (.node gPool3p27_pool27Part0200
    gPool3p27_pool27Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0203 : BasePool := (.node gPool3p27_pool27Part0199
    gPool3p27_pool27Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0204 : BasePool := (.node gPool3p27_pool27Part0196
    gPool3p27_pool27Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0205 : BasePool := (.leaf ⟨((1539, 6840,
    2352), (1080, -2595, 6840), (7152, -1080, -1539)), 0, 2, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0206 : BasePool := (.leaf ⟨((3285, -1380, 6480),
    (-132, -7245, -1476), (6624, 540, -3243)), 0, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0207 : BasePool := (.node gPool3p27_pool27Part0205
    gPool3p27_pool27Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0208 : BasePool := (.leaf ⟨((-3915, 6180, 1080),
    (-348, -1485, 7236), (6264, 3780, 1077)), 0, 2, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0209 : BasePool := (.leaf ⟨((3243, 540, 6624), (1476,
    -7245, -132), (6480, 1380, -3285)), 0, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0210 : BasePool := (.node gPool3p27_pool27Part0208
    gPool3p27_pool27Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0211 : BasePool := (.node gPool3p27_pool27Part0207
    gPool3p27_pool27Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0212 : BasePool := (.leaf ⟨((1899, 2400,
    -6732), (-4080, -5355, -3060), (-5868, 4500, -51)), 0, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0213 : BasePool := (.leaf ⟨((3723, -4500, 4536),
    (1836, -4275, -5748), (6120, 4020, -1035)), 0, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0214 : BasePool := (.node gPool3p27_pool27Part0212
    gPool3p27_pool27Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0215 : BasePool := (.leaf ⟨((3213, 6660, -84),
    (4284, -1995, 5688), (5100, -2520, -4725)), 0, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0216 : BasePool := (.leaf ⟨((5451, -4968, 540),
    (-4968, -5301, 1380), (-540, -1380, -7245)), 0, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0217 : BasePool := (.node gPool3p27_pool27Part0215
    gPool3p27_pool27Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0218 : BasePool := (.node gPool3p27_pool27Part0214
    gPool3p27_pool27Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0219 : BasePool := (.node gPool3p27_pool27Part0211
    gPool3p27_pool27Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0220 : BasePool := (.node gPool3p27_pool27Part0204
    gPool3p27_pool27Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0221 : BasePool := (.leaf ⟨((-3123, 5364, -4020), (-3060,
    2805, 6120), (5964, 4248, 1035)), 0, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0222 : BasePool := (.leaf ⟨((-3075, -6264, 2448), (-1800,
    -1827, -6936), (6480, -3480, -765)), 0, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0223 : BasePool := (.node gPool3p27_pool27Part0221
    gPool3p27_pool27Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0224 : BasePool := (.leaf ⟨((-5355, 4080, -3060), (-2400,
    1899, 6732), (4500, 5868, -51)), 0, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0225 : BasePool := (.leaf ⟨((435, 6012, -4284), (-5220,
    3285, 4080), (5220, 2784, 4437)), 0, 5, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0226 : BasePool := (.node gPool3p27_pool27Part0224
    gPool3p27_pool27Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0227 : BasePool := (.node gPool3p27_pool27Part0223
    gPool3p27_pool27Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0228 : BasePool := (.leaf ⟨((4275, -516, 6012), (5700,
    2763,
    -3816), (-1980, 6840, 1995)), 0, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0229 : BasePool := (.leaf ⟨((405, -7308, 1056), (7380,
    435,
    180), (-240, 1044, 7317)), 0, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0230 : BasePool := (.node gPool3p27_pool27Part0228
    gPool3p27_pool27Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0231 : BasePool := (.leaf ⟨((1395, -7020, -1860), (-4500,
    651, -5832), (5700, 2232, -4149)), 0, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0232 : BasePool := (.leaf ⟨((1245, 2520, -6840), (-6120,
    4131, 408), (3960, 5592, 2781)), 0, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0233 : BasePool := (.node gPool3p27_pool27Part0231
    gPool3p27_pool27Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0234 : BasePool := (.node gPool3p27_pool27Part0230
    gPool3p27_pool27Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0235 : BasePool := (.node gPool3p27_pool27Part0227
    gPool3p27_pool27Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0236 : BasePool := (.leaf ⟨((-405, 6480, 3540), (5760,
    -1941, 4212), (4620, 2988, -4941)), 0, 5,
    12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0237 : BasePool := (.leaf ⟨((3285, -132, 6624), (1380,
    7245,
    -540), (-6480, 1476, 3243)), 0, 5, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0238 : BasePool := (.node gPool3p27_pool27Part0236
    gPool3p27_pool27Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0239 : BasePool := (.leaf ⟨((1245, 7272, -504), (6120,
    -765,
    4080), (3960, -1104, -6147)), 0, 5, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0240 : BasePool := (.leaf ⟨((2205, 192, 7056), (6720,
    2205,
    -2160), (-2160, 7056, 483)), 0, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0241 : BasePool := (.node gPool3p27_pool27Part0239
    gPool3p27_pool27Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0242 : BasePool := (.node gPool3p27_pool27Part0238
    gPool3p27_pool27Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0243 : BasePool := (.leaf ⟨((-405, -6480, -3540), (-5760,
    -1941, 4212), (-4620, 2988, -4941)), 0,
    5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0244 : BasePool := (.leaf ⟨((1245, -2520, 6840), (6120,
    4131, 408), (-3960, 5592, 2781)), 0, 5, 13,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0245 : BasePool := (.node gPool3p27_pool27Part0243
    gPool3p27_pool27Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0246 : BasePool := (.leaf ⟨((3285, -6396, -1728), (-1380,
    -2547, 6804), (-6480, -2700, -2325)), 0,
    5, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0247 : BasePool := (.leaf ⟨((3915, 5724, -2568), (5220,
    -1293, 5076), (3480, -4500, -4725)), 0, 5,
    13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0248 : BasePool := (.node gPool3p27_pool27Part0246
    gPool3p27_pool27Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0249 : BasePool := (.node gPool3p27_pool27Part0245
    gPool3p27_pool27Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0250 : BasePool := (.node gPool3p27_pool27Part0242
    gPool3p27_pool27Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0251 : BasePool := (.node gPool3p27_pool27Part0235
    gPool3p27_pool27Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0252 : BasePool := (.node gPool3p27_pool27Part0220
    gPool3p27_pool27Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0253 : BasePool := (.node gPool3p27_pool27Part0189
    gPool3p27_pool27Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0254 : BasePool := (.node gPool3p27_pool27Part0126
    gPool3p27_pool27Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0255 : BasePool := (.leaf ⟨((1035, -5964, 4248),
    (4020, -3123, -5364), (6120, 3060, 2805)), 0, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0256 : BasePool := (.leaf ⟨((-2205, 2304, -6672),
    (-5760, 3453, 3096), (4080, 6120, 765)), 0, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0257 : BasePool := (.node gPool3p27_pool27Part0255
    gPool3p27_pool27Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0258 : BasePool := (.leaf ⟨((2205, 7056, 192),
    (2160, -483, -7056), (-6720, 2160, -2205)), 0, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0259 : BasePool := (.leaf ⟨((-405, -6480, 3540),
    (-5760, -1941, -4212), (4620, -2988, -4941)), 0, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0260 : BasePool := (.node gPool3p27_pool27Part0258
    gPool3p27_pool27Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0261 : BasePool := (.node gPool3p27_pool27Part0257
    gPool3p27_pool27Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0262 : BasePool := (.leaf ⟨((3285,
    6624, -132), (6480, -3243, -1476), (-1380, 540, -7245)), 0, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0263 : BasePool := (.leaf ⟨((-3521,
    -5678, 3170), (-2030, -2465, -6670), (6178, -4046, -385)), 2, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0264 : BasePool := (.node gPool3p27_pool27Part0262
    gPool3p27_pool27Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0265 : BasePool := (.leaf ⟨((497, 4046, -6170), (-6446,
    3247, 1610), (3590, 5270, 3745)), 2, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0266 : BasePool := (.leaf ⟨((-2639,
    -6902, 290), (-6070, 2465, 3430), (-3298, 986, -6545)), 2, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0267 : BasePool := (.node gPool3p27_pool27Part0265
    gPool3p27_pool27Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0268 : BasePool := (.node gPool3p27_pool27Part0264
    gPool3p27_pool27Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0269 : BasePool := (.node gPool3p27_pool27Part0261
    gPool3p27_pool27Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0270 : BasePool := (.leaf ⟨((5263, -5066, -1150), (-3866,
    -4913, 3950), (-3470, -2210, -6145)), 2, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0271 : BasePool := (.leaf ⟨((4801, -782, 5570), (1090,
    -7055, -1930), (5518, 2074, -4465)), 2, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0272 : BasePool := (.node gPool3p27_pool27Part0270
    gPool3p27_pool27Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0273 : BasePool := (.leaf ⟨((-6239, 3298, 2210), (3970,
    5185, 3470), (-2, 4114, -6145)), 2, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0274 : BasePool := (.leaf ⟨((-2207, -6326, -3130), (2774,
    -3793, 5710), (-6490, 530, 3505)), 2, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0275 : BasePool := (.node gPool3p27_pool27Part0273
    gPool3p27_pool27Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0276 : BasePool := (.node gPool3p27_pool27Part0272
    gPool3p27_pool27Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0277 : BasePool := (.leaf ⟨((1073, 4814, -5510), (5714,
    2927, 3670), (4570, -4790, -3295)), 2, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0278 : BasePool := (.leaf ⟨((-4577, 5614, 1490), (-2114,
    -3377, 6230), (5410, 3430, 3695)), 2, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0279 : BasePool := (.node gPool3p27_pool27Part0277
    gPool3p27_pool27Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0280 : BasePool := (.leaf ⟨((49, -4418, 5930), (-4610,
    -4655, -3430), (5782, -3674, -2785)), 2, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0281 : BasePool := (.leaf ⟨((5537, -4234, 2470), (-3034,
    -5887, -3290), (3850, 1450, -6145)), 2, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0282 : BasePool := (.node gPool3p27_pool27Part0280
    gPool3p27_pool27Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0283 : BasePool := (.node gPool3p27_pool27Part0279
    gPool3p27_pool27Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0284 : BasePool := (.node gPool3p27_pool27Part0276
    gPool3p27_pool27Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0285 : BasePool := (.node gPool3p27_pool27Part0269
    gPool3p27_pool27Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0286 : BasePool := (.leaf ⟨((-1615, 2330, -6830), (-6698,
    -3089, 530), (-2686, 6302,
    2785)), 2, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0287 : BasePool := (.leaf ⟨((-4961, 4930, 2402), (898,
    -2465, 6914), (5410, 4930, 1055)),
    2, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0288 : BasePool := (.node gPool3p27_pool27Part0286
    gPool3p27_pool27Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0289 : BasePool := (.leaf ⟨((847, 2890, -6754), (-1670,
    -6545, -3010), (-7154, 1870, -97)),
    2, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0290 : BasePool := (.leaf ⟨((-545, 6970, -2410), (-4454,
    1615, 5678), (5878, 1870, 4079)), 2, 2, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0291 : BasePool := (.node gPool3p27_pool27Part0289
    gPool3p27_pool27Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0292 : BasePool := (.node gPool3p27_pool27Part0288
    gPool3p27_pool27Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0293 : BasePool := (.leaf ⟨((-6145, 3470, -2210), (-4114,
    -5185, 3298), (-2, 3970, 6239)),
    2, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0294 : BasePool := (.leaf ⟨((3905, 6230, 790), (-154,
    1025,
    -7322), (-6278, 3850, 671)), 2, 2, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0295 : BasePool := (.node gPool3p27_pool27Part0293
    gPool3p27_pool27Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0296 : BasePool := (.leaf ⟨((2801, 6650, 1618), (3382,
    175,
    -6574), (-5950, 3230, -2975)), 2, 2, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0297 : BasePool := (.leaf ⟨((-2927, -4790, 4814), (-3670,
    -3295, -5510), (5714, -4570, -1073)), 2, 2, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0298 : BasePool := (.node gPool3p27_pool27Part0296
    gPool3p27_pool27Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0299 : BasePool := (.node gPool3p27_pool27Part0295
    gPool3p27_pool27Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0300 : BasePool := (.node gPool3p27_pool27Part0292
    gPool3p27_pool27Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0301 : BasePool := (.leaf ⟨((-2095, 5570, 4390), (446,
    -4465, 5878), (7078, 1930,
    929)), 2, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0302 : BasePool := (.leaf ⟨((-3857, -5510, 3074), (-2650,
    -1855, -6650), (5726, -4570,
    -1007)), 2, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0303 : BasePool := (.node gPool3p27_pool27Part0301
    gPool3p27_pool27Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0304 : BasePool := (.leaf ⟨((6463, -3590, -166), (3130,
    5455, 3890), (-1766,
    -3470, 6287)), 2, 2, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0305 : BasePool := (.leaf ⟨((-2737, -5830, 3634), (1190,
    -4255, -5930), (6766,
    -1610, 2513)), 2, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0306 : BasePool := (.node gPool3p27_pool27Part0304
    gPool3p27_pool27Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0307 : BasePool := (.node gPool3p27_pool27Part0303
    gPool3p27_pool27Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0308 : BasePool := (.leaf ⟨((1025, -4270, 5950), (7294,
    1135, -442),
    (-658, 5930, 4369)), 2, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0309 : BasePool := (.leaf ⟨((5249, -4930, -1682), (-5182,
    -5185, -974), (-530,
    1870, -7135)), 2, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0310 : BasePool := (.node gPool3p27_pool27Part0308
    gPool3p27_pool27Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0311 : BasePool := (.leaf ⟨((-5215, 4130, -3230), (1646,
    5615, 4522), (4978,
    2470, -4879)), 2, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0312 : BasePool := (.leaf ⟨((7009, -1850, -1462), (362,
    5375, -5066), (2330, 4730,
    5185)), 2, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0313 : BasePool := (.node gPool3p27_pool27Part0311
    gPool3p27_pool27Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0314 : BasePool := (.node gPool3p27_pool27Part0310
    gPool3p27_pool27Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0315 : BasePool := (.node gPool3p27_pool27Part0307
    gPool3p27_pool27Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0316 : BasePool := (.node gPool3p27_pool27Part0300
    gPool3p27_pool27Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0317 : BasePool := (.node gPool3p27_pool27Part0285
    gPool3p27_pool27Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0318 : BasePool := (.leaf ⟨((-2273, -1310, 6914),
    (6610, 2095, 2570), (-2414, 6970, 527)), 2, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0319 : BasePool := (.leaf ⟨((-6001, 4250, -782), (-2182,
    -1825, 6826), (3730, 5770, 2735)), 2, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0320 : BasePool := (.node gPool3p27_pool27Part0318
    gPool3p27_pool27Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0321 : BasePool := (.leaf ⟨((4369, 5950, -442), (658,
    -1025, -7294), (-5930, 4270, -1135)), 2, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0322 : BasePool := (.leaf ⟨((2785, -5930, -3430), (-5146,
    -4255, 3178), (-4522, 1190, -5729)), 2, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0323 : BasePool := (.node gPool3p27_pool27Part0321
    gPool3p27_pool27Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0324 : BasePool := (.node gPool3p27_pool27Part0320
    gPool3p27_pool27Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0325 : BasePool := (.leaf ⟨((143, -6790,
    2926), (4970, 2255, 4990), (-5474, 1870, 4607)), 2, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0326 : BasePool := (.leaf ⟨((-5249, 2410, -4618),
    (-4118, 2095, 5774), (3190, 6670, -145)), 2, 3, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0327 : BasePool := (.node gPool3p27_pool27Part0325
    gPool3p27_pool27Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0328 : BasePool := (.leaf ⟨((2735, 3470, -5930),
    (-6446, 3505, -922), (2378, 5510, 4321)), 2, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0329 : BasePool := (.leaf ⟨((-5423, 3190, -3886), (-4250,
    145, 6050), (2686, 6670, 1727)), 2, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0330 : BasePool := (.node gPool3p27_pool27Part0328
    gPool3p27_pool27Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0331 : BasePool := (.node gPool3p27_pool27Part0327
    gPool3p27_pool27Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0332 : BasePool := (.node gPool3p27_pool27Part0324
    gPool3p27_pool27Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0333 : BasePool := (.leaf ⟨((6895, -1910,
    -1870), (-1078, -6721, 2890), (-2446, -2422, -6545)), 2, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0334 : BasePool := (.leaf ⟨((-799, -4318,
    5950), (4130, -5215, -3230), (6082, 2974, 2975)), 2, 4, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0335 : BasePool := (.node gPool3p27_pool27Part0333
    gPool3p27_pool27Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0336 : BasePool := (.leaf ⟨((-6463, 2834,
    -2210), (-1534, 1937, 6970), (3250, 6550, -1105)), 2, 4, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0337 : BasePool := (.leaf ⟨((2111, 6902, -1610),
    (3430, -2465, -6070), (-6202, 986, -3905)), 2, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0338 : BasePool := (.node gPool3p27_pool27Part0336
    gPool3p27_pool27Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0339 : BasePool := (.node gPool3p27_pool27Part0335
    gPool3p27_pool27Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0340 : BasePool := (.leaf ⟨((-2735,
    3730, -5770), (782, -6001, -4250), (-6826, -2182, 1825)), 2, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0341 : BasePool := (.leaf ⟨((-4607,
    -5474, -1870), (-2926, 143, 6790), (-4990, 4970, -2255)), 2, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0342 : BasePool := (.node gPool3p27_pool27Part0340
    gPool3p27_pool27Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0343 : BasePool := (.leaf ⟨((-5759, 3862, 2570), (3590,
    6305, -1430), (-2938, 134, -6785)), 2, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0344 : BasePool := (.leaf ⟨((4913, -5434, -1010), (-5066,
    -3887, -3730), (2210, 3170, -6305)), 2, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0345 : BasePool := (.node gPool3p27_pool27Part0343
    gPool3p27_pool27Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0346 : BasePool := (.node gPool3p27_pool27Part0342
    gPool3p27_pool27Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0347 : BasePool := (.node gPool3p27_pool27Part0339
    gPool3p27_pool27Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0348 : BasePool := (.node gPool3p27_pool27Part0332
    gPool3p27_pool27Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0349 : BasePool := (.leaf ⟨((-2465, -6230, -3130),
    (-6902,
    1711, 2030), (-986, 3598,
    -6385)), 2, 4, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0350 : BasePool := (.leaf ⟨((-1745, 5410, 4730), (-3970,
    -4783, 4006), (5990, -1594,
    4033)), 2, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0351 : BasePool := (.node gPool3p27_pool27Part0349
    gPool3p27_pool27Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0352 : BasePool := (.leaf ⟨((2785, 6802, -814), (-6830,
    2689, -898), (-530, 1090,
    7295)), 2, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0353 : BasePool := (.leaf ⟨((-4495, -5770, 1090), (-3190,
    1247, -6554), (4930, -4454,
    -3247)), 2, 5, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0354 : BasePool := (.node gPool3p27_pool27Part0352
    gPool3p27_pool27Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0355 : BasePool := (.node gPool3p27_pool27Part0351
    gPool3p27_pool27Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0356 : BasePool := (.leaf ⟨((-1265, 6994, 2042), (4030,
    -1055, 6110),
    (6070, 2158, -3631)), 2, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0357 : BasePool := (.leaf ⟨((1105, -7250, 950), (-2210,
    -1247, -6946),
    (6970, 754, -2353)), 2, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0358 : BasePool := (.node gPool3p27_pool27Part0356
    gPool3p27_pool27Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0359 : BasePool := (.leaf ⟨((6545, -3142, -1406), (1190,
    -769, 7258),
    (-3230, -6650, -175)), 2, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0360 : BasePool := (.leaf ⟨((4495, -2330, 5390), (5510,
    -673, -4886), (2030,
    6986, 1327)), 2, 6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0361 : BasePool := (.node gPool3p27_pool27Part0359
    gPool3p27_pool27Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0362 : BasePool := (.node gPool3p27_pool27Part0358
    gPool3p27_pool27Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0363 : BasePool := (.node gPool3p27_pool27Part0355
    gPool3p27_pool27Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0364 : BasePool := (.leaf ⟨((-2465, -5474, -4318),
    (-2030,
    4945, -5110), (6670, -518, -3151)), 2, 6, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0365 : BasePool := (.leaf ⟨((545, -6238, 3934), (-6110,
    -2591,
    -3262), (4130, -3010, -5345)), 2, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0366 : BasePool := (.node gPool3p27_pool27Part0364
    gPool3p27_pool27Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0367 : BasePool := (.leaf ⟨((3695, 5990, -2270), (-4090,
    4223, 4486), (4930, -986, 5423)), 2, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0368 : BasePool := (.leaf ⟨((545, -7090, -2030), (-4130,
    1393,
    -5974), (6110, 1574, -3857)), 2, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0369 : BasePool := (.node gPool3p27_pool27Part0367
    gPool3p27_pool27Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0370 : BasePool := (.node gPool3p27_pool27Part0366
    gPool3p27_pool27Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0371 : BasePool := (.leaf ⟨((3695, 6386, 502),
    (-4930, 2465, 4930), (4090, -2798, 5489)), 2, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0372 : BasePool := (.leaf ⟨((-895, -7078, -1946),
    (-6490, 1679, -3122), (3430, 1330, -6415)), 2, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0373 : BasePool := (.node gPool3p27_pool27Part0371
    gPool3p27_pool27Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0374 : BasePool := (.leaf ⟨((-1025, -7322,
    -154), (-3850, 671, -6278), (6230, -790, -3905)), 2, 6, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0375 : BasePool := (.leaf ⟨((4145, 5630, 2410),
    (-6050, 3313, 2666), (950, -3466, 6463)), 2, 6, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0376 : BasePool := (.node gPool3p27_pool27Part0374
    gPool3p27_pool27Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0377 : BasePool := (.node gPool3p27_pool27Part0373
    gPool3p27_pool27Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0378 : BasePool := (.node gPool3p27_pool27Part0370
    gPool3p27_pool27Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0379 : BasePool := (.node gPool3p27_pool27Part0363
    gPool3p27_pool27Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0380 : BasePool := (.node gPool3p27_pool27Part0348
    gPool3p27_pool27Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0381 : BasePool := (.node gPool3p27_pool27Part0317
    gPool3p27_pool27Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0382 : BasePool := (.leaf ⟨((-2465, -4046, 5678), (-6670,
    -385, -3170), (2030, -6178, -3521)), 2,
    6, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0383 : BasePool := (.leaf ⟨((-2095, 1910, -6830), (4790,
    5633, 106), (5230, -4394, -2833)), 2, 6, 16,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0384 : BasePool := (.node gPool3p27_pool27Part0382
    gPool3p27_pool27Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0385 : BasePool := (.leaf ⟨((-4495, -5710, -1370), (4930,
    -4607, 3026), (-3190, 926, 6607)), 2, 6,
    16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0386 : BasePool := (.leaf ⟨((2975, -5446, -4022), (-5270,
    895, -5110), (4250, 4922, -3521)), 2, 6, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0387 : BasePool := (.node gPool3p27_pool27Part0385
    gPool3p27_pool27Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0388 : BasePool := (.node gPool3p27_pool27Part0384
    gPool3p27_pool27Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0389 : BasePool := (.leaf ⟨((-1615, -5962, 4066), (-6970,
    209, -2462), (1870, -4370,
    -5665)), 2, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0390 : BasePool := (.leaf ⟨((2465, 6914, 898), (-4930,
    1055,
    5410), (4930, -2402, 4961)),
    2, 6, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0391 : BasePool := (.node gPool3p27_pool27Part0389
    gPool3p27_pool27Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0392 : BasePool := (.leaf ⟨((6671, -2822, 1490), (2650,
    2975, -6230), (1778, 6154, 3695)),
    3, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0393 : BasePool := (.leaf ⟨((1073, -986, 7250), (7286,
    -527,
    -1150), (670, 7310, 895)), 3, 1, 3,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0394 : BasePool := (.node gPool3p27_pool27Part0392
    gPool3p27_pool27Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0395 : BasePool := (.node gPool3p27_pool27Part0391
    gPool3p27_pool27Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0396 : BasePool := (.node gPool3p27_pool27Part0388
    gPool3p27_pool27Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0397 : BasePool := (.leaf ⟨((2975, 5950, 3230), (-6082,
    799,
    4130), (2974, -4318,
    5215)), 3, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0398 : BasePool := (.leaf ⟨((-4607, 5474, 1870), (2926,
    143,
    6790), (4990, 4970, -2255)),
    3, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0399 : BasePool := (.node gPool3p27_pool27Part0397
    gPool3p27_pool27Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0400 : BasePool := (.leaf ⟨((6415, -3430, 1330), (3542,
    6481, -370), (-994, 958, 7265)), 3,
    1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0401 : BasePool := (.leaf ⟨((-6415, 1330, -3430), (-3122,
    1679, 6490), (1946, 7078, -895)), 3, 1, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0402 : BasePool := (.node gPool3p27_pool27Part0400
    gPool3p27_pool27Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0403 : BasePool := (.node gPool3p27_pool27Part0399
    gPool3p27_pool27Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0404 : BasePool := (.leaf ⟨((3103, 6554, 1450), (5146,
    -1297, -5150), (-4310, 3170, -5105)),
    3, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0405 : BasePool := (.leaf ⟨((-5425, 2650, -4270), (-5018,
    -3199, 4390), (-274, 6118, 4145)), 3, 1,
    11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0406 : BasePool := (.node gPool3p27_pool27Part0404
    gPool3p27_pool27Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0407 : BasePool := (.leaf ⟨((-2785, -5930, -3430),
    (-5782,
    49, 4610), (-3674, 4418, -4655)), 3,
    1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0408 : BasePool := (.leaf ⟨((3569, 6442, -670), (5770,
    -2815, 3670), (2942, -2294, -6385)), 3, 1, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0409 : BasePool := (.node gPool3p27_pool27Part0407
    gPool3p27_pool27Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0410 : BasePool := (.node gPool3p27_pool27Part0406
    gPool3p27_pool27Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0411 : BasePool := (.node gPool3p27_pool27Part0403
    gPool3p27_pool27Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0412 : BasePool := (.node gPool3p27_pool27Part0396
    gPool3p27_pool27Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0413 : BasePool := (.leaf ⟨((3745, 1610, -6170), (-4922,
    5279, -1610),
    (4054, 4922, 3745)), 3, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0414 : BasePool := (.leaf ⟨((2767, -6694, -1490), (-1094,
    -2017, 7030),
    (-6770, -2410, -1745)), 3, 1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0415 : BasePool := (.node gPool3p27_pool27Part0413
    gPool3p27_pool27Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0416 : BasePool := (.leaf ⟨((-3425, -6550, -230), (6298,
    -3361,
    1930), (-1814, 698, 7135)), 3, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0417 : BasePool := (.leaf ⟨((-527, -5986, -4310), (2414,
    -4223, 5570),
    (-6970, -1010, 2255)), 3, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0418 : BasePool := (.node gPool3p27_pool27Part0416
    gPool3p27_pool27Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0419 : BasePool := (.node gPool3p27_pool27Part0415
    gPool3p27_pool27Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0420 : BasePool := (.leaf ⟨((6001, -2182, 3730), (4250,
    1825, -5770), (782, 6826, 2735)), 3, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0421 : BasePool := (.leaf ⟨((-5455, 4930, -790), (1234,
    2465,
    6862), (4838, 4930, -2641)), 3, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0422 : BasePool := (.node gPool3p27_pool27Part0420
    gPool3p27_pool27Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0423 : BasePool := (.leaf ⟨((-5711, 4250, 2002), (4102,
    2975,
    5386), (2290, 5270, -4655)), 3, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0424 : BasePool := (.leaf ⟨((-3263, -6550, 1066), (-170,
    -1105, -7310),
    (6634, -3250, 337)), 3, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0425 : BasePool := (.node gPool3p27_pool27Part0423
    gPool3p27_pool27Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0426 : BasePool := (.node gPool3p27_pool27Part0422
    gPool3p27_pool27Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0427 : BasePool := (.node gPool3p27_pool27Part0419
    gPool3p27_pool27Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0428 : BasePool := (.leaf ⟨((4751, 5230, -2182),
    (-4318, 5185, 3026), (3670, -670, 6385)), 3, 2, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0429 : BasePool := (.leaf ⟨((-1265, -5830, -4370), (7274,
    -1265, -418), (-418, -4370, 5951)), 3, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0430 : BasePool := (.node gPool3p27_pool27Part0428
    gPool3p27_pool27Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0431 : BasePool := (.leaf ⟨((-497, 3590, -6446),
    (-6170, -3745, -1610), (-4046, 5270, 3247)), 3, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0432 : BasePool := (.leaf ⟨((5423, -4250, -2686),
    (-3190, 145, -6670), (3886, 6050, -1727)), 3, 2, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0433 : BasePool := (.node gPool3p27_pool27Part0431
    gPool3p27_pool27Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0434 : BasePool := (.node gPool3p27_pool27Part0430
    gPool3p27_pool27Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0435 : BasePool := (.leaf ⟨((2465,
    4930, -4930), (-6386, 3695, 502), (2798, 4090, 5489)), 3, 2, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0436 : BasePool := (.leaf ⟨((6305, -1430,
    3590), (-134, 6785, 2938), (-3862, -2570, 5759)), 3, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0437 : BasePool := (.node gPool3p27_pool27Part0435
    gPool3p27_pool27Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0438 : BasePool := (.leaf ⟨((-7183,
    1450, -994), (-1610, -7105, 1270), (-706, 1450, 7217)), 3, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0439 : BasePool := (.leaf ⟨((385, 7370,
    -470), (1466, 385, 7238), (7238, -470, -1441)), 3, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0440 : BasePool := (.node gPool3p27_pool27Part0438
    gPool3p27_pool27Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0441 : BasePool := (.node gPool3p27_pool27Part0437
    gPool3p27_pool27Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0442 : BasePool := (.node gPool3p27_pool27Part0434
    gPool3p27_pool27Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0443 : BasePool := (.node gPool3p27_pool27Part0427
    gPool3p27_pool27Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0444 : BasePool := (.node gPool3p27_pool27Part0412
    gPool3p27_pool27Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0445 : BasePool := (.leaf ⟨((2465, 4930, -4930), (-6914,
    1055, -2402), (-898, 5410, 4961)), 3, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0446 : BasePool := (.leaf ⟨((-3281, 4730, 4642), (-6358,
    -785, -3694), (-1870, -5630, 4415)), 3, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0447 : BasePool := (.node gPool3p27_pool27Part0445
    gPool3p27_pool27Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0448 : BasePool := (.leaf ⟨((-719, 170, -7358), (5258,
    5185,
    -394), (5150, -5270, -625)), 3, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0449 : BasePool := (.leaf ⟨((-3953, 2210, -5846), (1090,
    7055, 1930), (6154, 170, -4097)), 3, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0450 : BasePool := (.node gPool3p27_pool27Part0448
    gPool3p27_pool27Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0451 : BasePool := (.node gPool3p27_pool27Part0447
    gPool3p27_pool27Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0452 : BasePool := (.leaf ⟨((4495, -4930, 3190), (5234,
    5185, 638), (-2662, 1870, 6641)), 3, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0453 : BasePool := (.leaf ⟨((-7135, 1870, 530), (-974,
    -5185, 5182), (1682, 4930, 5249)), 3, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0454 : BasePool := (.node gPool3p27_pool27Part0452
    gPool3p27_pool27Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0455 : BasePool := (.leaf ⟨((847, -2890, 6754), (1670,
    -6545, -3010), (7154, 1870, -97)), 3, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0456 : BasePool := (.leaf ⟨((5345, -4970, 1190), (4886,
    4465, -3298), (1498, 3170, 6511)), 3, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0457 : BasePool := (.node gPool3p27_pool27Part0455
    gPool3p27_pool27Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0458 : BasePool := (.node gPool3p27_pool27Part0454
    gPool3p27_pool27Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0459 : BasePool := (.node gPool3p27_pool27Part0451
    gPool3p27_pool27Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0460 : BasePool := (.leaf ⟨((-3089, 530, -6698), (-6302,
    -2785, 2686), (-2330, 6830, 1615)), 3, 3,
    4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0461 : BasePool := (.leaf ⟨((5215, -4570, -2570), (4406,
    1855, 5642), (-2842, -5510, 4031)), 3, 3, 6,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0462 : BasePool := (.node gPool3p27_pool27Part0460
    gPool3p27_pool27Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0463 : BasePool := (.leaf ⟨((-6815, 2030, -2030), (-1666,
    -7055, -1462), (-2338, -890, 6959)), 3, 3,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0464 : BasePool := (.leaf ⟨((-3295, -6530, -1090),
    (-2206,
    -65, 7058), (-6242, 3470, -1919)), 3, 3, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0465 : BasePool := (.node gPool3p27_pool27Part0463
    gPool3p27_pool27Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0466 : BasePool := (.node gPool3p27_pool27Part0462
    gPool3p27_pool27Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0467 : BasePool := (.leaf ⟨((4433, -3590, 4706), (1210,
    6305, 3670), (-5794, -1430, 4367)),
    3, 3, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0468 : BasePool := (.leaf ⟨((-6385, 670, -3670), (-3026,
    -5185, 4318), (-2182, 5230, 4751)), 3, 3,
    11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0469 : BasePool := (.node gPool3p27_pool27Part0467
    gPool3p27_pool27Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0470 : BasePool := (.leaf ⟨((-4145, 5630, 2410), (2606,
    4255, -5458), (-5542, -2210, -4369)), 3,
    3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0471 : BasePool := (.leaf ⟨((-337, 3250, -6634), (7310,
    1105, 170), (1066, -6550, -3263)), 3, 3, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0472 : BasePool := (.node gPool3p27_pool27Part0470
    gPool3p27_pool27Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0473 : BasePool := (.node gPool3p27_pool27Part0469
    gPool3p27_pool27Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0474 : BasePool := (.node gPool3p27_pool27Part0466
    gPool3p27_pool27Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0475 : BasePool := (.node gPool3p27_pool27Part0459
    gPool3p27_pool27Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0476 : BasePool := (.leaf ⟨((-1441, 2350, -6862), (6862,
    -1825, -2066),
    (-2350, -6770, -1825)), 3, 3, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0477 : BasePool := (.leaf ⟨((3151, -6670, -518), (4318,
    2465, -5474),
    (5110, 2030, 4945)), 3, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0478 : BasePool := (.node gPool3p27_pool27Part0476
    gPool3p27_pool27Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0479 : BasePool := (.leaf ⟨((-3247, -5270, 4046), (1610,
    3745, 6170),
    (-6446, 3590, -497)), 3, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0480 : BasePool := (.leaf ⟨((-959, 5510, -4838), (3962,
    4495, 4334), (6170,
    -2030, -3535)), 3, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0481 : BasePool := (.node gPool3p27_pool27Part0479
    gPool3p27_pool27Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0482 : BasePool := (.node gPool3p27_pool27Part0478
    gPool3p27_pool27Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0483 : BasePool := (.leaf ⟨((5615, -4130, -2470), (1646,
    5215,
    -4978), (4522, 3230, 4879)), 3, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0484 : BasePool := (.leaf ⟨((-4607, -4990, 2926), (1870,
    2255, 6790),
    (-5474, 4970, -143)), 3, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0485 : BasePool := (.node gPool3p27_pool27Part0483
    gPool3p27_pool27Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0486 : BasePool := (.leaf ⟨((-5185, 4570, 2630), (-5066,
    -3295,
    -4262), (-1462, -4790, 5441)), 3, 3, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0487 : BasePool := (.leaf ⟨((65, -3470, 6530), (7058,
    -1919,
    -1090), (2206, 6242, 3295)), 3, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0488 : BasePool := (.node gPool3p27_pool27Part0486
    gPool3p27_pool27Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0489 : BasePool := (.node gPool3p27_pool27Part0485
    gPool3p27_pool27Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0490 : BasePool := (.node gPool3p27_pool27Part0482
    gPool3p27_pool27Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0491 : BasePool := (.leaf ⟨((545, -6110,
    4130), (-6238, -2591, -3010), (3934, -3262, -5345)), 3, 4, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0492 : BasePool := (.leaf ⟨((-2815, 5770,
    -3670), (6442, 3569, 670), (2294, -2942, -6385)), 3, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0493 : BasePool := (.node gPool3p27_pool27Part0491
    gPool3p27_pool27Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0494 : BasePool := (.leaf ⟨((-4801, 5518,
    -1090), (5570, 4465, -1930), (-782, -2074, -7055)), 3, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0495 : BasePool := (.leaf ⟨((-4097, -6154,
    -170), (1654, -1297, 7090), (-5930, 3890, 2095)), 3, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0496 : BasePool := (.node gPool3p27_pool27Part0494
    gPool3p27_pool27Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0497 : BasePool := (.node gPool3p27_pool27Part0493
    gPool3p27_pool27Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0498 : BasePool := (.leaf ⟨((4321, 5522, 2350), (4930,
    -1615, -5270), (-3422, 4646, -4625)), 3, 4, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0499 : BasePool := (.leaf ⟨((-1679, -7078, 1330), (6490,
    -895, 3430), (-3122, 1946, 6415)), 3, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0500 : BasePool := (.node gPool3p27_pool27Part0498
    gPool3p27_pool27Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0501 : BasePool := (.leaf ⟨((145, -5542, 4894), (-3190,
    4369, 5042), (-6670, -2210, -2305)), 3, 5, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0502 : BasePool := (.leaf ⟨((6655, -2182, 2374), (3190,
    5249, -4118), (-470, 4730, 5665)), 3, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0503 : BasePool := (.node gPool3p27_pool27Part0501
    gPool3p27_pool27Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0504 : BasePool := (.node gPool3p27_pool27Part0500
    gPool3p27_pool27Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0505 : BasePool := (.node gPool3p27_pool27Part0497
    gPool3p27_pool27Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0506 : BasePool := (.node gPool3p27_pool27Part0490
    gPool3p27_pool27Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0507 : BasePool := (.node gPool3p27_pool27Part0475
    gPool3p27_pool27Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0508 : BasePool := (.node gPool3p27_pool27Part0444
    gPool3p27_pool27Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0509 : BasePool := (.node gPool3p27_pool27Part0381
    gPool3p27_pool27Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p27_pool27Part0510 : BasePool := (.node gPool3p27_pool27Part0254
    gPool3p27_pool27Part0509)

/-- Generated certificate root. -/
noncomputable def pool27 : BasePool := gPool3p27_pool27Part0510

theorem pool27_ok : poolValid 17 29 dirs17 dirs29 pool27 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
