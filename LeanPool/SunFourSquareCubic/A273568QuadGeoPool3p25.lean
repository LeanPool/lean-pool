/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p25 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool25` for the quad geo pool3p25 case. -/
noncomputable abbrev gPool3p25_pool25_part_0000 : BasePool := (.leaf ⟨((1485, 4620, 5580), (3780,
    4365, -4620), (-6180, 3780, -1485)), 0, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0001 : BasePool := (.leaf ⟨((1485, 6180, 3780), (348,
    -3915,
    6264), (7236, -1080, -1077)), 0, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0002 : BasePool := (.node gPool3p25_pool25_part_0000
    gPool3p25_pool25_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0003 : BasePool := (.leaf ⟨((1293, 5220, 5076), (5724,
    -3915,
    2568), (4500, 3480, -4725)), 0, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0004 : BasePool := (.leaf ⟨((5355, -4896, -1428), (-5040,
    -5397,
    -396), (-780, 1260, -7245)), 0, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0005 : BasePool := (.node gPool3p25_pool25_part_0003
    gPool3p25_pool25_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0006 : BasePool := (.node gPool3p25_pool25_part_0002
    gPool3p25_pool25_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0007 : BasePool := (.leaf ⟨((3569, -5770, 2942),
    (-6442, -2815, 2294), (-670, -3670, -6385)), 1, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0008 : BasePool := (.leaf ⟨((-5185, 1094, -5158),
    (170, 7265, 1370), (5270, 842, -5119)), 1, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0009 : BasePool := (.node gPool3p25_pool25_part_0007
    gPool3p25_pool25_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0010 : BasePool := (.leaf ⟨((-2207, 2774, -6490),
    (6326, 3793, -530), (3130, -5710, -3505)), 4, 1, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0011 : BasePool := (.leaf ⟨((-3247, -6446, -1610),
    (4046, -497, -6170), (5270, -3590, 3745)), 4, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0012 : BasePool := (.node gPool3p25_pool25_part_0010
    gPool3p25_pool25_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0013 : BasePool := (.node gPool3p25_pool25_part_0009
    gPool3p25_pool25_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0014 : BasePool := (.node gPool3p25_pool25_part_0006
    gPool3p25_pool25_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0015 : BasePool := (.leaf ⟨((895, -6490, -3430), (-3850,
    2527, -5786), (6250, 2486, -3073)), 4, 6, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0016 : BasePool := (.leaf ⟨((3915, -5220, -3480), (5916,
    4437, 0), (2088, -2784, 6525)), 0, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0017 : BasePool := (.node gPool3p25_pool25_part_0015
    gPool3p25_pool25_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0018 : BasePool := (.leaf ⟨((-4437, -5916, 0), (4284,
    -3213,
    5100), (-4080, 3060, 5355)), 0, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0019 : BasePool := (.leaf ⟨((5185,
    -3026, 4318), (1870, -4607, -5474), (4930, 4930, -2465)), 1, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0020 : BasePool := (.node gPool3p25_pool25_part_0018
    gPool3p25_pool25_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0021 : BasePool := (.node gPool3p25_pool25_part_0017
    gPool3p25_pool25_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0022 : BasePool := (.leaf ⟨((-1395, 5700, 4500), (-4500,
    -4275, 4020), (5700, -1980, 4275)), 0, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0023 : BasePool := (.leaf ⟨((-4097, -5746, 2210), (2210,
    1105, 6970), (-5746, 4522, 1105)), 4, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0024 : BasePool := (.node gPool3p25_pool25_part_0022
    gPool3p25_pool25_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0025 : BasePool := (.leaf ⟨((-2465, 5678, 4046), (-4930,
    1615, -5270), (-4930, -4454, 3247)), 4, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0026 : BasePool := (.leaf ⟨((2805, -6120, -3060), (6120,
    3723, -1836), (3060, -1836, 6477)), 0, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0027 : BasePool := (.node gPool3p25_pool25_part_0025
    gPool3p25_pool25_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0028 : BasePool := (.node gPool3p25_pool25_part_0024
    gPool3p25_pool25_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0029 : BasePool := (.node gPool3p25_pool25_part_0021
    gPool3p25_pool25_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0030 : BasePool := (.node gPool3p25_pool25_part_0014
    gPool3p25_pool25_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0031 : BasePool := (.leaf ⟨((-5355, 3060, 4080), (-4620,
    -405, -5760), (-2160, -6720,
    2205)), 0, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0032 : BasePool := (.leaf ⟨((4913, 2210, 5066), (1666,
    -7055, 1462), (5270, 170, -5185)),
    1, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0033 : BasePool := (.node gPool3p25_pool25_part_0031
    gPool3p25_pool25_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0034 : BasePool := (.leaf ⟨((1105, 6902, 2414), (-170,
    2465,
    -6970), (-7310, 986, 527)), 4,
    6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0035 : BasePool := (.leaf ⟨((6895, 1870, -1910), (-2330,
    1615, -6830), (-1310, 6970, 2095)), 1, 0, 2,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0036 : BasePool := (.node gPool3p25_pool25_part_0034
    gPool3p25_pool25_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0037 : BasePool := (.node gPool3p25_pool25_part_0033
    gPool3p25_pool25_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0038 : BasePool := (.leaf ⟨((-1395, -5700, -4500), (4500,
    -4275, 4020), (-5700, -1980,
    4275)), 0, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0039 : BasePool := (.leaf ⟨((2805, -5580, -3960), (3060,
    -2805, 6120), (-6120, -3960,
    1245)), 0, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0040 : BasePool := (.node gPool3p25_pool25_part_0038
    gPool3p25_pool25_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0041 : BasePool := (.leaf ⟨((-2737, -3434, 5950), (-1190,
    6545, 3230), (-6766,
    238, -2975)), 4, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0042 : BasePool := (.leaf ⟨((-385, 3170, -6670), (-470,
    6655, 3190), (7370, 590,
    -145)), 1, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0043 : BasePool := (.node gPool3p25_pool25_part_0041
    gPool3p25_pool25_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0044 : BasePool := (.node gPool3p25_pool25_part_0040
    gPool3p25_pool25_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0045 : BasePool := (.node gPool3p25_pool25_part_0037
    gPool3p25_pool25_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0046 : BasePool := (.leaf ⟨((3505, -3130, -5710), (-3470,
    -6385,
    1370), (-5510, 2030, -4495)), 4, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0047 : BasePool := (.leaf ⟨((-3905, 4370, -4510), (6070,
    1265,
    -4030), (-1610, -5830, -4255)), 4, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0048 : BasePool := (.node gPool3p25_pool25_part_0046
    gPool3p25_pool25_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0049 : BasePool := (.leaf ⟨((765, 4080, -6120), (720,
    -6165, -4020), (-7320, -180, -1035)), 0, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0050 : BasePool := (.leaf ⟨((765, -4080, 6120), (-720,
    -6165,
    -4020), (7320, -180, -1035)), 0, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0051 : BasePool := (.node gPool3p25_pool25_part_0049
    gPool3p25_pool25_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0052 : BasePool := (.node gPool3p25_pool25_part_0048
    gPool3p25_pool25_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0053 : BasePool := (.leaf ⟨((3505, 3130, 5710),
    (3470, -6385, 1370), (5510, 2030, -4495)), 1, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0054 : BasePool := (.leaf ⟨((-1055, 6070, 4090), (4930,
    -2465, 4930), (5410, 3430, -3695)), 1, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0055 : BasePool := (.node gPool3p25_pool25_part_0053
    gPool3p25_pool25_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0056 : BasePool := (.leaf ⟨((-2465, -3430, -6070),
    (-4930, -3695, 4090), (-4930, 5410, -1055)), 4, 0, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0057 : BasePool := (.leaf ⟨((-5355, -3060, -4080),
    (4620, -405, -5760), (2160, -6720, 2205)), 0, 0, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0058 : BasePool := (.node gPool3p25_pool25_part_0056
    gPool3p25_pool25_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0059 : BasePool := (.node gPool3p25_pool25_part_0055
    gPool3p25_pool25_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0060 : BasePool := (.node gPool3p25_pool25_part_0052
    gPool3p25_pool25_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0061 : BasePool := (.node gPool3p25_pool25_part_0045
    gPool3p25_pool25_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0062 : BasePool := (.node gPool3p25_pool25_part_0030
    gPool3p25_pool25_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0063 : BasePool := (.leaf ⟨((-4437, 2784, -5220), (-4080,
    3285, 5220), (4284, 6012, -435)), 0, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0064 : BasePool := (.leaf ⟨((3213, 5484, 3780), (5100,
    -4725, 2520), (4284, 1512, -5835)), 0, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0065 : BasePool := (.node gPool3p25_pool25_part_0063
    gPool3p25_pool25_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0066 : BasePool := (.leaf ⟨((3723, -6120, -1836), (-6264,
    -3915, 348), (-1260, 1380, -7155)), 0, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0067 : BasePool := (.leaf ⟨((-765, -7320, -720), (408,
    -765,
    7344), (-7344, 720, 483)), 0, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0068 : BasePool := (.node gPool3p25_pool25_part_0066
    gPool3p25_pool25_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0069 : BasePool := (.node gPool3p25_pool25_part_0065
    gPool3p25_pool25_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0070 : BasePool := (.leaf ⟨((3723, -4500, -4536), (1836,
    -4275, 5748), (-6120, -4020, -1035)), 0, 2, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0071 : BasePool := (.leaf ⟨((4365, 4620, 3780), (-1428,
    5355, -4896), (-5796, 2160, 4053)), 0, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0072 : BasePool := (.node gPool3p25_pool25_part_0070
    gPool3p25_pool25_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0073 : BasePool := (.leaf ⟨((-6915, 2520, 720), (936,
    477,
    7320), (2448, 6936, -765)), 0, 4, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0074 : BasePool := (.leaf ⟨((-2805, 2088, -6516), (-6120,
    -3915, 1380), (-3060, 5916, 3213)), 0, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0075 : BasePool := (.node gPool3p25_pool25_part_0073
    gPool3p25_pool25_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0076 : BasePool := (.node gPool3p25_pool25_part_0072
    gPool3p25_pool25_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0077 : BasePool := (.node gPool3p25_pool25_part_0069
    gPool3p25_pool25_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0078 : BasePool := (.leaf ⟨((-2805, 6516, 2088), (3060,
    3213, -5916), (-6120, -1380,
    -3915)), 0, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0079 : BasePool := (.leaf ⟨((1035, -5748, -4536), (-4020,
    -4275, 4500), (-6120, 1836,
    -3723)), 0, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0080 : BasePool := (.node gPool3p25_pool25_part_0078
    gPool3p25_pool25_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0081 : BasePool := (.leaf ⟨((2205, 6720, -2160), (5760,
    -405, 4620), (4080,
    -3060, -5355)), 0, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0082 : BasePool := (.leaf ⟨((-4097, 5746, -2210), (-2210,
    1105, 6970), (5746,
    4522, 1105)), 1, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0083 : BasePool := (.node gPool3p25_pool25_part_0081
    gPool3p25_pool25_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0084 : BasePool := (.node gPool3p25_pool25_part_0080
    gPool3p25_pool25_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0085 : BasePool := (.leaf ⟨((1615, -6970, -1870), (7174,
    1343, 1190),
    (-782, -2074, 7055)), 4, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0086 : BasePool := (.leaf ⟨((-693, -1224, 7260), (-6840,
    2805, -180), (-2724,
    -6732, -1395)), 0, 1, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0087 : BasePool := (.node gPool3p25_pool25_part_0085
    gPool3p25_pool25_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0088 : BasePool := (.leaf ⟨((-6645, 3240, 180), (-3096,
    -6453, 1860), (972,
    1596, 7155)), 0, 1, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0089 : BasePool := (.leaf ⟨((-1077, 6264, -3780), (1080,
    3915, 6180), (7236, 348,
    -1485)), 0, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0090 : BasePool := (.node gPool3p25_pool25_part_0088
    gPool3p25_pool25_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0091 : BasePool := (.node gPool3p25_pool25_part_0087
    gPool3p25_pool25_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0092 : BasePool := (.node gPool3p25_pool25_part_0084
    gPool3p25_pool25_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0093 : BasePool := (.node gPool3p25_pool25_part_0077
    gPool3p25_pool25_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0094 : BasePool := (.leaf ⟨((3243, 6624, 540), (6480,
    -3285, 1380), (1476, -132, -7245)), 0, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0095 : BasePool := (.leaf ⟨((4365, -3780, 4620), (5796,
    4053,
    -2160), (-1428, 4896, 5355)), 0, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0096 : BasePool := (.node gPool3p25_pool25_part_0094
    gPool3p25_pool25_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0097 : BasePool := (.leaf ⟨((-3453, -6120, -2304), (3096,
    765, -6672), (5760, -4080, 2205)), 0, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0098 : BasePool := (.leaf ⟨((-3123, 4020, -5364), (-5964,
    1035,
    4248), (3060, 6120, 2805)), 0, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0099 : BasePool := (.node gPool3p25_pool25_part_0097
    gPool3p25_pool25_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0100 : BasePool := (.node gPool3p25_pool25_part_0096
    gPool3p25_pool25_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0101 : BasePool := (.leaf ⟨((-819, -6660, 3108), (6660,
    -1995, -2520), (3108, 2520, 6219)), 0, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0102 : BasePool := (.leaf ⟨((-3339, 3240, 5748), (-1800,
    -6645,
    2700), (6348, -180, 3789)), 0, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0103 : BasePool := (.node gPool3p25_pool25_part_0101
    gPool3p25_pool25_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0104 : BasePool := (.leaf ⟨((-3339, -1800, 6348), (-3240,
    6645, 180), (-5748, -2700, -3789)), 0, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0105 : BasePool := (.leaf ⟨((-4131, -2520, 5592), (-6120,
    1245,
    -3960), (408, -6840, -2781)), 0, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0106 : BasePool := (.node gPool3p25_pool25_part_0104
    gPool3p25_pool25_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0107 : BasePool := (.node gPool3p25_pool25_part_0103
    gPool3p25_pool25_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0108 : BasePool := (.node gPool3p25_pool25_part_0100
    gPool3p25_pool25_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0109 : BasePool := (.leaf ⟨((-4437, -1860,
    -5616), (-5916, 1395, 4212), (0, 7020, -2325)), 0, 2, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0110 : BasePool := (.leaf ⟨((-3453, 6120, 2304),
    (-3096, 765, -6672), (-5760, -4080, 2205)), 0, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0111 : BasePool := (.node gPool3p25_pool25_part_0109
    gPool3p25_pool25_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0112 : BasePool := (.leaf ⟨((4149, -5700,
    -2232), (-1860, 1395, -7020), (5832, 4500, -651)), 0, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0113 : BasePool := (.leaf ⟨((-2325, -6480,
    2700), (6048, -405, 4236), (-3564, 3540, 5427)), 0, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0114 : BasePool := (.node gPool3p25_pool25_part_0112
    gPool3p25_pool25_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0115 : BasePool := (.node gPool3p25_pool25_part_0111
    gPool3p25_pool25_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0116 : BasePool := (.leaf ⟨((-5235, 5220, 180), (-4068,
    -3915, -4776), (-3276, -3480, 5643)), 0, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0117 : BasePool := (.leaf ⟨((-1131, 5040, -5292), (0,
    -5355,
    -5100), (-7308, -780, 819)), 0, 3, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0118 : BasePool := (.node gPool3p25_pool25_part_0116
    gPool3p25_pool25_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0119 : BasePool := (.leaf ⟨((-4275, -4020, 4500), (-5748,
    1035, -4536), (1836, -6120, -3723)), 0, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0120 : BasePool := (.leaf ⟨((405, -6480, -3540), (6048,
    2325, -3564), (4236, -2700, 5427)), 0, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0121 : BasePool := (.node gPool3p25_pool25_part_0119
    gPool3p25_pool25_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0122 : BasePool := (.node gPool3p25_pool25_part_0118
    gPool3p25_pool25_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0123 : BasePool := (.node gPool3p25_pool25_part_0115
    gPool3p25_pool25_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0124 : BasePool := (.node gPool3p25_pool25_part_0108
    gPool3p25_pool25_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0125 : BasePool := (.node gPool3p25_pool25_part_0093
    gPool3p25_pool25_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0126 : BasePool := (.node gPool3p25_pool25_part_0062
    gPool3p25_pool25_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0127 : BasePool := (.leaf ⟨((1485, -6180, -3780), (-348,
    -3915, 6264), (-7236,
    -1080, -1077)), 0, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0128 : BasePool := (.leaf ⟨((-4725, 4500, -3480), (-1044,
    -5133, -5220), (-5592,
    -2844, 3915)), 0, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0129 : BasePool := (.node gPool3p25_pool25_part_0127
    gPool3p25_pool25_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0130 : BasePool := (.leaf ⟨((-1827, -6264, 3480), (1800,
    3075, 6480), (-6936,
    2448, 765)), 0, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0131 : BasePool := (.leaf ⟨((3453, 3096, 5760), (6120,
    765,
    -4080), (-2304, 6672,
    -2205)), 0, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0132 : BasePool := (.node gPool3p25_pool25_part_0130
    gPool3p25_pool25_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0133 : BasePool := (.node gPool3p25_pool25_part_0129
    gPool3p25_pool25_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0134 : BasePool := (.leaf ⟨((-405, -5760, 4620), (-6480,
    -1941, -2988),
    (3540, -4212, -4941)), 0, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0135 : BasePool := (.leaf ⟨((765, -5424, 4968), (4080,
    -3843, -4824),
    (6120, 3240, 2595)), 0, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0136 : BasePool := (.node gPool3p25_pool25_part_0134
    gPool3p25_pool25_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0137 : BasePool := (.leaf ⟨((-5355, -2400, -4500),
    (-4080,
    -1899,
    5868), (-3060, 6732, 51)), 0, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0138 : BasePool := (.leaf ⟨((-3555, -6288, 1584), (-4080,
    765, -6120),
    (5040, -3816, -3837)), 0, 6, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0139 : BasePool := (.node gPool3p25_pool25_part_0137
    gPool3p25_pool25_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0140 : BasePool := (.node gPool3p25_pool25_part_0136
    gPool3p25_pool25_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0141 : BasePool := (.node gPool3p25_pool25_part_0133
    gPool3p25_pool25_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0142 : BasePool := (.leaf ⟨((6511, 3298, -1190),
    (3010, -6545, -1670), (-1798, 986, -7105)), 1, 1, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0143 : BasePool := (.leaf ⟨((-4159, -5062, -3430),
    (-4970, 5215, -1670), (3562, 1366, -6335)), 1, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0144 : BasePool := (.node gPool3p25_pool25_part_0142
    gPool3p25_pool25_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0145 : BasePool := (.leaf ⟨((3841, 6238,
    -1010), (5150, -3775, -3730), (-3662, 1234, -6305)), 1, 1, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0146 : BasePool := (.leaf ⟨((-2609, -362,
    6910), (6890, 545, 2630), (-638, 7366, 145)), 1, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0147 : BasePool := (.node gPool3p25_pool25_part_0145
    gPool3p25_pool25_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0148 : BasePool := (.node gPool3p25_pool25_part_0144
    gPool3p25_pool25_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0149 : BasePool := (.leaf ⟨((1601,
    -6082, 3890), (5710, 3505, 3130), (-4418, 2326, 5455)), 1, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0150 : BasePool := (.leaf ⟨((3311, -5410,
    -3802), (6398, 3695, 314), (1670, -3430, 6335)), 1, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0151 : BasePool := (.node gPool3p25_pool25_part_0149
    gPool3p25_pool25_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0152 : BasePool := (.leaf ⟨((-1745,
    -6770, 2410), (7166, -1825, 62), (538, 2350, 6991)), 1, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0153 : BasePool := (.leaf ⟨((1343, -7174,
    1190), (-7126, -1057, 1670), (-1450, -1450, -7105)), 1, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0154 : BasePool := (.node gPool3p25_pool25_part_0152
    gPool3p25_pool25_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0155 : BasePool := (.node gPool3p25_pool25_part_0151
    gPool3p25_pool25_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0156 : BasePool := (.node gPool3p25_pool25_part_0148
    gPool3p25_pool25_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0157 : BasePool := (.node gPool3p25_pool25_part_0141
    gPool3p25_pool25_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0158 : BasePool := (.leaf ⟨((-5215, -5062, -1366), (4970,
    -4159, -3562), (1670, -3430, 6335)), 1, 5, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0159 : BasePool := (.leaf ⟨((3695, 6398, 314), (-5410,
    3311,
    -3802), (-3430, 1670, 6335)), 1, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0160 : BasePool := (.node gPool3p25_pool25_part_0158
    gPool3p25_pool25_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0161 : BasePool := (.leaf ⟨((-4625, 5626, 1282), (5770,
    4495, 1090), (50, 1682, -7201)), 1, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0162 : BasePool := (.leaf ⟨((-1105, 950, 7250), (-170,
    7327,
    -986), (-7310, -314, -1073)), 1, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0163 : BasePool := (.node gPool3p25_pool25_part_0161
    gPool3p25_pool25_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0164 : BasePool := (.node gPool3p25_pool25_part_0160
    gPool3p25_pool25_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0165 : BasePool := (.leaf ⟨((6607, 3026, 1370), (926,
    -4607,
    5710), (3190, -4930, -4495)), 4, 1, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0166 : BasePool := (.leaf ⟨((-545, 6890, 2630), (-362,
    2609,
    -6910), (-7366, -638, 145)), 4, 1, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0167 : BasePool := (.node gPool3p25_pool25_part_0165
    gPool3p25_pool25_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0168 : BasePool := (.leaf ⟨((-6529, -3422, -590), (590,
    145,
    -7370), (3422, -6554, 145)), 4, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0169 : BasePool := (.leaf ⟨((5345, 3010, -4130), (3262,
    2591, 6110), (3934, -6238, 545)), 4, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0170 : BasePool := (.node gPool3p25_pool25_part_0168
    gPool3p25_pool25_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0171 : BasePool := (.node gPool3p25_pool25_part_0167
    gPool3p25_pool25_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0172 : BasePool := (.node gPool3p25_pool25_part_0164
    gPool3p25_pool25_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0173 : BasePool := (.leaf ⟨((-4495, -5510, -2030),
    (-4522,
    4879, -3230), (3746, -722, -6335)), 4, 1, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0174 : BasePool := (.leaf ⟨((1777, -2014, 6890), (-2014,
    6673, 2470), (-6890, -2470, 1055)), 4, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0175 : BasePool := (.node gPool3p25_pool25_part_0173
    gPool3p25_pool25_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0176 : BasePool := (.leaf ⟨((2639, -5198, -4550), (6670,
    3185, 230), (1798, -4186, 5825)), 4, 1, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0177 : BasePool := (.leaf ⟨((-6847, -2546, 1150), (-754,
    -1247, -7250), (2690, -6830, 895)), 4, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0178 : BasePool := (.node gPool3p25_pool25_part_0176
    gPool3p25_pool25_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0179 : BasePool := (.node gPool3p25_pool25_part_0175
    gPool3p25_pool25_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0180 : BasePool := (.leaf ⟨((-3247, -4046, -5270), (2254,
    4847, -5110), (6250, -3850, -895)), 4, 1,
    16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0181 : BasePool := (.leaf ⟨((1615, -4930, 5270), (782,
    -5249, -5150), (7174, 1682, -625)), 4, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0182 : BasePool := (.node gPool3p25_pool25_part_0180
    gPool3p25_pool25_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0183 : BasePool := (.leaf ⟨((-2465, -6670, 2030), (-5678,
    671, -4690), (4046, -3122, -5345)), 4, 1, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0184 : BasePool := (.leaf ⟨((-527, -6970, 2414), (4310,
    -2255, -5570), (5986, 1010, 4223)), 4, 2, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0185 : BasePool := (.node gPool3p25_pool25_part_0183
    gPool3p25_pool25_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0186 : BasePool := (.node gPool3p25_pool25_part_0182
    gPool3p25_pool25_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0187 : BasePool := (.node gPool3p25_pool25_part_0179
    gPool3p25_pool25_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0188 : BasePool := (.node gPool3p25_pool25_part_0172
    gPool3p25_pool25_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0189 : BasePool := (.node gPool3p25_pool25_part_0157
    gPool3p25_pool25_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0190 : BasePool := (.leaf ⟨((-3857, 6110, 1574), (-2030,
    545,
    -7090), (-5974, -4130, 1393)), 4, 2, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0191 : BasePool := (.leaf ⟨((-3295, 3670, -5510), (3046,
    6305,
    2378), (5878, -1210, -4321)), 4, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0192 : BasePool := (.node gPool3p25_pool25_part_0190
    gPool3p25_pool25_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0193 : BasePool := (.leaf ⟨((-2431, 6970, 442), (-6358,
    -2015,
    -3194), (-2890, -1430, 6655)), 4, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0194 : BasePool := (.leaf ⟨((-3679, 5110, -3878), (4522,
    -1105,
    -5746), (-4550, -5230, -2575)), 4, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0195 : BasePool := (.node gPool3p25_pool25_part_0193
    gPool3p25_pool25_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0196 : BasePool := (.node gPool3p25_pool25_part_0192
    gPool3p25_pool25_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0197 : BasePool := (.leaf ⟨((3185, 6670, -230),
    (5474, -2465, 4318), (3818, -2030, -5999)), 4, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0198 : BasePool := (.leaf ⟨((-3409, 2062, -6230),
    (-4990, 3745, 3970), (4262, 6034, -335)), 4, 4, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0199 : BasePool := (.node gPool3p25_pool25_part_0197
    gPool3p25_pool25_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0200 : BasePool := (.leaf ⟨((6815, -2870, 70),
    (-2842, -6719, 1210), (-406, -1142, -7295)), 4, 4, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0201 : BasePool := (.leaf ⟨((-5215, -4406, 2842),
    (4570, -1855, 5510), (-2570, 5642, 4031)), 4, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0202 : BasePool := (.node gPool3p25_pool25_part_0200
    gPool3p25_pool25_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0203 : BasePool := (.node gPool3p25_pool25_part_0199
    gPool3p25_pool25_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0204 : BasePool := (.node gPool3p25_pool25_part_0196
    gPool3p25_pool25_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0205 : BasePool := (.leaf ⟨((-1615, -5678, -4454), (1870,
    4079, -5878), (6970, -2410, 545)), 4, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0206 : BasePool := (.leaf ⟨((-5185, -4586, 2602), (-5270,
    4625, -2350), (-170, -3502, -6511)), 4, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0207 : BasePool := (.node gPool3p25_pool25_part_0205
    gPool3p25_pool25_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0208 : BasePool := (.leaf ⟨((-1615, -6698, 2686), (6970,
    -2161, -1198), (1870, 2270, 6785)), 4, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0209 : BasePool := (.leaf ⟨((2975, 1666, 6562), (-6770,
    785,
    2870), (-50, -7162, 1841)), 4, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0210 : BasePool := (.node gPool3p25_pool25_part_0208
    gPool3p25_pool25_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0211 : BasePool := (.node gPool3p25_pool25_part_0207
    gPool3p25_pool25_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0212 : BasePool := (.leaf ⟨((-765, 2448, -6936), (4080,
    -5661, -2448), (-6120, -4080, -765)), 0, 5, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0213 : BasePool := (.leaf ⟨((-765, -7344, -408), (4080,
    -765, 6120), (-6120, 408, 4131)), 0, 6, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0214 : BasePool := (.node gPool3p25_pool25_part_0212
    gPool3p25_pool25_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0215 : BasePool := (.leaf ⟨((4913, -2210, -5066), (-1666,
    -7055, 1462), (-5270, 170, -5185)), 4, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0216 : BasePool := (.leaf ⟨((-1615, -1630, -7030), (5270,
    4655, -2290), (4930, -5510, 145)), 1, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0217 : BasePool := (.node gPool3p25_pool25_part_0215
    gPool3p25_pool25_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0218 : BasePool := (.node gPool3p25_pool25_part_0214
    gPool3p25_pool25_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0219 : BasePool := (.node gPool3p25_pool25_part_0211
    gPool3p25_pool25_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0220 : BasePool := (.node gPool3p25_pool25_part_0204
    gPool3p25_pool25_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0221 : BasePool := (.leaf ⟨((-765, -2448, 6936), (6480,
    3075, 1800), (-3480, 6264,
    1827)), 0, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0222 : BasePool := (.leaf ⟨((2805, -5580, 3960), (3060,
    -2805, -6120), (6120, 3960, 1245)),
    0, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0223 : BasePool := (.node gPool3p25_pool25_part_0221
    gPool3p25_pool25_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0224 : BasePool := (.leaf ⟨((3295, 5510, -3670), (-1090,
    4495, 5770), (6530, -2030,
    2815)), 4, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0225 : BasePool := (.leaf ⟨((-6813, 1584, -2400), (720,
    6915, 2520), (2784, 2088, -6525)),
    0, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0226 : BasePool := (.node gPool3p25_pool25_part_0224
    gPool3p25_pool25_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0227 : BasePool := (.node gPool3p25_pool25_part_0223
    gPool3p25_pool25_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0228 : BasePool := (.leaf ⟨((-6915, -2088, 1584), (-2520,
    6525, -2400), (-720,
    -2784, -6813)), 0, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0229 : BasePool := (.leaf ⟨((-5423, 4930, -986), (-2270,
    -3695, -5990), (-4486,
    -4090, 4223)), 1, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0230 : BasePool := (.node gPool3p25_pool25_part_0228
    gPool3p25_pool25_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0231 : BasePool := (.leaf ⟨((5729, 1190, -4522), (3178,
    4255, 5146), (3430,
    -5930, 2785)), 1, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0232 : BasePool := (.leaf ⟨((-6529, 3422, 590), (-590,
    145,
    -7370), (-3422, -6554,
    145)), 1, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0233 : BasePool := (.node gPool3p25_pool25_part_0231
    gPool3p25_pool25_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0234 : BasePool := (.node gPool3p25_pool25_part_0230
    gPool3p25_pool25_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0235 : BasePool := (.node gPool3p25_pool25_part_0227
    gPool3p25_pool25_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0236 : BasePool := (.leaf ⟨((-1615, 5678, 4454), (-1870,
    4079,
    -5878), (-6970, -2410, 545)), 1, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0237 : BasePool := (.leaf ⟨((895, -2690, -6830), (-1150,
    -6847,
    2546), (-7250, 754, -1247)), 1, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0238 : BasePool := (.node gPool3p25_pool25_part_0236
    gPool3p25_pool25_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0239 : BasePool := (.leaf ⟨((-5489, 2798, -4090), (4930,
    2465,
    -4930), (-502, -6386, -3695)), 4, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0240 : BasePool := (.leaf ⟨((2977, -2914, 6110), (2914,
    -5473,
    -4030), (6110, 4030, -1055)), 4, 1, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0241 : BasePool := (.node gPool3p25_pool25_part_0239
    gPool3p25_pool25_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0242 : BasePool := (.node gPool3p25_pool25_part_0238
    gPool3p25_pool25_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0243 : BasePool := (.leaf ⟨((-1199, 470, -7282),
    (-4618, 5665, 1126), (5650, 4730, -625)), 4, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0244 : BasePool := (.leaf ⟨((5729, -1190, 4522), (-3178,
    4255, 5146), (-3430, -5930, 2785)), 4, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0245 : BasePool := (.node gPool3p25_pool25_part_0243
    gPool3p25_pool25_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0246 : BasePool := (.leaf ⟨((-4321, -5510, -2378),
    (-3422, -145, 6554), (-4930, 4930, -2465)), 4, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0247 : BasePool := (.leaf ⟨((5887, 290, 4466), (-1450,
    7105, 1450), (-4234, -2030, 5713)), 4, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0248 : BasePool := (.node gPool3p25_pool25_part_0246
    gPool3p25_pool25_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0249 : BasePool := (.node gPool3p25_pool25_part_0245
    gPool3p25_pool25_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0250 : BasePool := (.node gPool3p25_pool25_part_0242
    gPool3p25_pool25_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0251 : BasePool := (.node gPool3p25_pool25_part_0235
    gPool3p25_pool25_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0252 : BasePool := (.node gPool3p25_pool25_part_0220
    gPool3p25_pool25_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0253 : BasePool := (.node gPool3p25_pool25_part_0189
    gPool3p25_pool25_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0254 : BasePool := (.node gPool3p25_pool25_part_0126
    gPool3p25_pool25_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0255 : BasePool := (.leaf ⟨((5713, -4234, 2030), (4466,
    5887, -290), (-1450, 1450, 7105)), 4, 4,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0256 : BasePool := (.leaf ⟨((5423, -4930, 986), (2686,
    1615,
    -6698), (4250, 5270, 2975)), 1, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0257 : BasePool := (.node gPool3p25_pool25_part_0255
    gPool3p25_pool25_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0258 : BasePool := (.leaf ⟨((-4607, 1870, -5474), (-3026,
    5185, 4318), (4930, 4930, -2465)), 1, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0259 : BasePool := (.leaf ⟨((527, -7310, -986), (2414,
    1105,
    -6902), (6970, 170, 2465)), 4, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0260 : BasePool := (.node gPool3p25_pool25_part_0258
    gPool3p25_pool25_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0261 : BasePool := (.node gPool3p25_pool25_part_0257
    gPool3p25_pool25_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0262 : BasePool := (.leaf ⟨((2975, -6562, -1666), (-3230,
    -2975, 5950), (-5950, -1666, -4063)), 1, 5, 0,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0263 : BasePool := (.leaf ⟨((2431, -6358, -2890), (6358,
    3281, -1870), (2890, -1870, 6545)), 4, 4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0264 : BasePool := (.node gPool3p25_pool25_part_0262
    gPool3p25_pool25_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0265 : BasePool := (.leaf ⟨((6895, -1910, 1870), (-1310,
    2095, 6970), (-2330, -6830, 1615)), 1, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0266 : BasePool := (.leaf ⟨((-1055, -6110, 4030), (6890,
    545, 2630), (-2470, 4130, 5615)), 1, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0267 : BasePool := (.node gPool3p25_pool25_part_0265
    gPool3p25_pool25_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0268 : BasePool := (.node gPool3p25_pool25_part_0264
    gPool3p25_pool25_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0269 : BasePool := (.node gPool3p25_pool25_part_0261
    gPool3p25_pool25_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0270 : BasePool := (.leaf ⟨((-1855, 6910, 1870), (5510,
    145,
    4930), (4570, 2630, -5185)), 4,
    0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0271 : BasePool := (.leaf ⟨((-2205, 4080, 5760), (-2160,
    5355, -4620), (-6720, -3060, -405)), 0, 0, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0272 : BasePool := (.node gPool3p25_pool25_part_0270
    gPool3p25_pool25_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0273 : BasePool := (.leaf ⟨((1105, 5950, -4250), (-6550,
    -1105, -3250), (-3250, 4250, 5105)), 1, 0,
    3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0274 : BasePool := (.leaf ⟨((-2465, 6070, 3430), (4930,
    -1055, 5410), (4930, 4090, -3695)), 1, 0, 17,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0275 : BasePool := (.node gPool3p25_pool25_part_0273
    gPool3p25_pool25_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0276 : BasePool := (.node gPool3p25_pool25_part_0272
    gPool3p25_pool25_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0277 : BasePool := (.leaf ⟨((4495, 5270, -2590), (-4930,
    1615, -5270), (-3190, 4930, 4495)),
    4, 0, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0278 : BasePool := (.leaf ⟨((5345, -2030, 4690), (70,
    6815,
    2870), (-5110, -2030, 4945)), 4, 0, 14,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0279 : BasePool := (.node gPool3p25_pool25_part_0277
    gPool3p25_pool25_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0280 : BasePool := (.leaf ⟨((-1105, -6530, -3290),
    (-6970,
    -65, 2470), (-2210, 3470, -6145)), 4, 0,
    17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0281 : BasePool := (.leaf ⟨((-6545, 2570, -2290), (-1870,
    -6785, -2270), (-2890, -1430, 6655)), 4, 0,
    17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0282 : BasePool := (.node gPool3p25_pool25_part_0280
    gPool3p25_pool25_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0283 : BasePool := (.node gPool3p25_pool25_part_0279
    gPool3p25_pool25_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0284 : BasePool := (.node gPool3p25_pool25_part_0276
    gPool3p25_pool25_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0285 : BasePool := (.node gPool3p25_pool25_part_0269
    gPool3p25_pool25_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0286 : BasePool := (.leaf ⟨((2589, -2448, 6480), (4752,
    5661, 240),
    (-5040, 4080, 3555)), 0, 1, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0287 : BasePool := (.leaf ⟨((2133, 7044, 720), (6180,
    -1485,
    -3780), (-3456,
    1692, -6315)), 0, 1, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0288 : BasePool := (.node gPool3p25_pool25_part_0286
    gPool3p25_pool25_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0289 : BasePool := (.leaf ⟨((3573, 5964, -2520), (4620,
    -4365, -3780),
    (-4536, 252, -5835)), 0, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0290 : BasePool := (.leaf ⟨((435, -7380, 180), (7308,
    405,
    -1056), (1044,
    240, 7317)), 0, 2, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0291 : BasePool := (.node gPool3p25_pool25_part_0289
    gPool3p25_pool25_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0292 : BasePool := (.node gPool3p25_pool25_part_0288
    gPool3p25_pool25_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0293 : BasePool := (.leaf ⟨((-7317, -180, -1056), (1044,
    435, -7308),
    (240, -7380, -405)), 0, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0294 : BasePool := (.leaf ⟨((5355, -4080, 3060), (3648,
    6165, 1836), (-3564,
    180, 6477)), 0, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0295 : BasePool := (.node gPool3p25_pool25_part_0293
    gPool3p25_pool25_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0296 : BasePool := (.leaf ⟨((-5661, 4080, 2448), (-4080,
    -2205, -5760),
    (-2448, -5760, 3939)), 0, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0297 : BasePool := (.leaf ⟨((-1485, -4620, 5580), (-2676,
    5643, 3960),
    (-6732, -1224, -2805)), 0, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0298 : BasePool := (.node gPool3p25_pool25_part_0296
    gPool3p25_pool25_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0299 : BasePool := (.node gPool3p25_pool25_part_0295
    gPool3p25_pool25_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0300 : BasePool := (.node gPool3p25_pool25_part_0292
    gPool3p25_pool25_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0301 : BasePool := (.leaf ⟨((51, 6732, -3060),
    (-468, -3051, -6720), (-7380, 240, 405)), 0, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0302 : BasePool := (.leaf ⟨((-6579, 3372, 180), (-1428,
    -2421, -6840), (-3060, -6120, 2805)), 0, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0303 : BasePool := (.node gPool3p25_pool25_part_0301
    gPool3p25_pool25_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0304 : BasePool := (.leaf ⟨((-3075, 4104, -5328),
    (-1800, -6147, -3696), (-6480, -240, 3555)), 0, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0305 : BasePool := (.leaf ⟨((1035, 7308, -456), (180,
    435, 7380), (7320, -1044, -117)), 0, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0306 : BasePool := (.node gPool3p25_pool25_part_0304
    gPool3p25_pool25_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0307 : BasePool := (.node gPool3p25_pool25_part_0303
    gPool3p25_pool25_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0308 : BasePool := (.leaf ⟨((-2595, -6840, 1080),
    (-1080, 1539, 7152), (-6840, 2352, -1539)), 0, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0309 : BasePool := (.leaf ⟨((7155, -1596, 972), (1860,
    6453, -3096), (-180, 3240, 6645)), 0, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0310 : BasePool := (.node gPool3p25_pool25_part_0308
    gPool3p25_pool25_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0311 : BasePool := (.leaf ⟨((-5355, 2400, -4500),
    (-4080, -5931, 1692), (-3060, 3708, 5619)), 0, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0312 : BasePool := (.leaf ⟨((-5355, 3060, -4080),
    (4500, 51, -5868), (-2400, -6732, -1899)), 0, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0313 : BasePool := (.node gPool3p25_pool25_part_0311
    gPool3p25_pool25_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0314 : BasePool := (.node gPool3p25_pool25_part_0310
    gPool3p25_pool25_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0315 : BasePool := (.node gPool3p25_pool25_part_0307
    gPool3p25_pool25_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0316 : BasePool := (.node gPool3p25_pool25_part_0300
    gPool3p25_pool25_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0317 : BasePool := (.node gPool3p25_pool25_part_0285
    gPool3p25_pool25_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0318 : BasePool := (.leaf ⟨((4725, -5100, -2520), (84,
    -3213, 6660), (-5688, -4284, -1995)), 0, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0319 : BasePool := (.leaf ⟨((-2595, 6840, 1080), (6264,
    1827, 3480), (2952, 2136, -6435)), 0, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0320 : BasePool := (.node gPool3p25_pool25_part_0318
    gPool3p25_pool25_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0321 : BasePool := (.leaf ⟨((-5397, 2304, 4500), (-720,
    6165, -4020), (-5004, -3372, -4275)), 0, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0322 : BasePool := (.leaf ⟨((4971, 5328, -1260), (5472,
    -4779, 1380), (180, -1860, -7155)), 0, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0323 : BasePool := (.node gPool3p25_pool25_part_0321
    gPool3p25_pool25_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0324 : BasePool := (.node gPool3p25_pool25_part_0320
    gPool3p25_pool25_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0325 : BasePool := (.leaf ⟨((3723, -1836, 6120), (-1260,
    -7155, -1380), (6264, -348, -3915)), 0, 1,
    13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0326 : BasePool := (.leaf ⟨((-1539, -7152, 1080), (2352,
    -1539, -6840), (6840, -1080, 2595)), 0, 1, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0327 : BasePool := (.node gPool3p25_pool25_part_0325
    gPool3p25_pool25_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0328 : BasePool := (.leaf ⟨((3915, -1380, 6120), (348,
    -7155, -1836), (6264, 1260, -3723)), 0, 2, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0329 : BasePool := (.leaf ⟨((-435, -5220, 5220), (-4572,
    -3915, -4296), (5796, -3480, -2997)), 0, 2, 6,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0330 : BasePool := (.node gPool3p25_pool25_part_0328
    gPool3p25_pool25_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0331 : BasePool := (.node gPool3p25_pool25_part_0327
    gPool3p25_pool25_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0332 : BasePool := (.node gPool3p25_pool25_part_0324
    gPool3p25_pool25_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0333 : BasePool := (.leaf ⟨((3837, -5040, 3816), (1584,
    -3555, -6288), (6120, 4080,
    -765)), 0, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0334 : BasePool := (.leaf ⟨((-1941, -6480, -2988),
    (-5760,
    -405, 4620), (-4212, 3540,
    -4941)), 0, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0335 : BasePool := (.node gPool3p25_pool25_part_0333
    gPool3p25_pool25_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0336 : BasePool := (.leaf ⟨((2325, 7020, 0), (-4212,
    1395,
    5916), (5616, -1860,
    4437)), 0, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0337 : BasePool := (.leaf ⟨((-693, 7260, 1224), (-2724,
    -1395, 6732), (6840, 180, 2805)), 0,
    3, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0338 : BasePool := (.node gPool3p25_pool25_part_0336
    gPool3p25_pool25_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0339 : BasePool := (.node gPool3p25_pool25_part_0335
    gPool3p25_pool25_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0340 : BasePool := (.leaf ⟨((-6477, 3060, 1836), (-3564,
    -5355, -3648), (-180, -4080,
    6165)), 0, 3, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0341 : BasePool := (.leaf ⟨((4941, 4620, -2988), (-3540,
    -405, -6480), (-4212, 5760,
    1941)), 0, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0342 : BasePool := (.node gPool3p25_pool25_part_0340
    gPool3p25_pool25_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0343 : BasePool := (.leaf ⟨((-483, 2160, -7056), (7056,
    2205, 192), (2160, -6720,
    -2205)), 0, 3, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0344 : BasePool := (.leaf ⟨((-3789, 180, -6348), (-2700,
    6645, 1800), (5748, 3240,
    -3339)), 0, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0345 : BasePool := (.node gPool3p25_pool25_part_0343
    gPool3p25_pool25_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0346 : BasePool := (.node gPool3p25_pool25_part_0342
    gPool3p25_pool25_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0347 : BasePool := (.node gPool3p25_pool25_part_0339
    gPool3p25_pool25_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0348 : BasePool := (.node gPool3p25_pool25_part_0332
    gPool3p25_pool25_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0349 : BasePool := (.leaf ⟨((-1245, 2520, -6840), (2088,
    -6525, -2784), (-6984, -2400, 387)), 0, 3, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0350 : BasePool := (.leaf ⟨((51, 4500, -5868), (3060,
    -5355,
    -4080), (-6732, -2400, -1899)), 0, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0351 : BasePool := (.node gPool3p25_pool25_part_0349
    gPool3p25_pool25_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0352 : BasePool := (.leaf ⟨((-1899, -5868, 4080), (-6732,
    51, -3060), (2400, -4500, -5355)), 0, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0353 : BasePool := (.leaf ⟨((477, -6936, -2520), (-7320,
    -765,
    720), (-936, 2448, -6915)), 0, 4, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0354 : BasePool := (.node gPool3p25_pool25_part_0352
    gPool3p25_pool25_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0355 : BasePool := (.node gPool3p25_pool25_part_0351
    gPool3p25_pool25_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0356 : BasePool := (.leaf ⟨((1827, -2136, 6840), (3480,
    6435, 1080), (-6264, 2952, 2595)), 0, 4, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0357 : BasePool := (.leaf ⟨((-3075, 1800, -6480), (-6264,
    1827,
    3480), (2448, 6936, 765)), 0, 4, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0358 : BasePool := (.node gPool3p25_pool25_part_0356
    gPool3p25_pool25_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0359 : BasePool := (.leaf ⟨((765, -7320, 720), (-6936,
    -477,
    2520), (-2448, -936, -6915)), 0, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0360 : BasePool := (.leaf ⟨((-2205, -4080, 5760), (4080,
    -5661,
    -2448), (5760, 2448, 3939)), 0, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0361 : BasePool := (.node gPool3p25_pool25_part_0359
    gPool3p25_pool25_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0362 : BasePool := (.node gPool3p25_pool25_part_0358
    gPool3p25_pool25_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0363 : BasePool := (.node gPool3p25_pool25_part_0355
    gPool3p25_pool25_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0364 : BasePool := (.leaf ⟨((1485, 7212,
    -684), (4620, -405, 5760), (5580, -1584, -4587)), 0, 5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0365 : BasePool := (.leaf ⟨((-3915, -6264, 348),
    (1080, -1077, -7236), (6180, -3780, 1485)), 0, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0366 : BasePool := (.node gPool3p25_pool25_part_0364
    gPool3p25_pool25_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0367 : BasePool := (.leaf ⟨((-2595, 6264,
    2952), (6840, 1827, 2136), (1080, 3480, -6435)), 0, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0368 : BasePool := (.leaf ⟨((2205, -2160, 6720),
    (2160, 6909, 1512), (-6720, 1512, 2691)), 0, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0369 : BasePool := (.node gPool3p25_pool25_part_0367
    gPool3p25_pool25_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0370 : BasePool := (.node gPool3p25_pool25_part_0366
    gPool3p25_pool25_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0371 : BasePool := (.leaf ⟨((-4725,
    -5076, -2568), (-4500, 1293, 5724), (-3480, 5220, -3915)), 0, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0372 : BasePool := (.leaf ⟨((-2805,
    -5580, 3960), (3060, -4851, -4668), (6120, -132, 4149)), 0, 5, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0373 : BasePool := (.node gPool3p25_pool25_part_0371
    gPool3p25_pool25_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0374 : BasePool := (.leaf ⟨((435,
    -5796, -4572), (-5220, 2997, -4296), (5220, 3480, -3915)), 0, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0375 : BasePool := (.leaf ⟨((-3915,
    -5592, -2844), (-3480, 4725, -4500), (5220, -1044, -5133)), 0, 6, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0376 : BasePool := (.node gPool3p25_pool25_part_0374
    gPool3p25_pool25_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0377 : BasePool := (.node gPool3p25_pool25_part_0373
    gPool3p25_pool25_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0378 : BasePool := (.node gPool3p25_pool25_part_0370
    gPool3p25_pool25_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0379 : BasePool := (.node gPool3p25_pool25_part_0363
    gPool3p25_pool25_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0380 : BasePool := (.node gPool3p25_pool25_part_0348
    gPool3p25_pool25_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0381 : BasePool := (.node gPool3p25_pool25_part_0317
    gPool3p25_pool25_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0382 : BasePool := (.leaf ⟨((-4725, -5484, 1512), (-5100,
    3213, -4284), (2520, -3780,
    -5835)), 0, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0383 : BasePool := (.leaf ⟨((-2207, -6326, 3130), (2774,
    -3793, -5710), (6490, -530,
    3505)), 1, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0384 : BasePool := (.node gPool3p25_pool25_part_0382
    gPool3p25_pool25_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0385 : BasePool := (.leaf ⟨((3103, -3746, -5570), (754,
    -5903, 4390), (-6670,
    -2410, -2095)), 1, 1, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0386 : BasePool := (.leaf ⟨((4223, -4486, -4090), (-986,
    -5423, 4930), (-5990,
    -2270, -3695)), 1, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0387 : BasePool := (.node gPool3p25_pool25_part_0385
    gPool3p25_pool25_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0388 : BasePool := (.node gPool3p25_pool25_part_0384
    gPool3p25_pool25_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0389 : BasePool := (.leaf ⟨((6145, -3290, 2470), (-4102,
    -4561,
    4130), (-314, -4802, -5615)), 1, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0390 : BasePool := (.leaf ⟨((1841, -7162, 50), (2870,
    785,
    6770),
    (-6562, -1666, 2975)), 1, 1, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0391 : BasePool := (.node gPool3p25_pool25_part_0389
    gPool3p25_pool25_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0392 : BasePool := (.leaf ⟨((-3199, 5018, -4390), (-2650,
    -5425,
    -4270), (-6118, -274, 4145)), 1, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0393 : BasePool := (.leaf ⟨((5423, -2686, 4250), (-3886,
    1727,
    6050), (-3190, -6670, -145)), 1, 1, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0394 : BasePool := (.node gPool3p25_pool25_part_0392
    gPool3p25_pool25_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0395 : BasePool := (.node gPool3p25_pool25_part_0391
    gPool3p25_pool25_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0396 : BasePool := (.node gPool3p25_pool25_part_0388
    gPool3p25_pool25_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0397 : BasePool := (.leaf ⟨((3137, 4466,
    -4990), (-2066, 5887, 3970), (6370, -290, 3745)), 1, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0398 : BasePool := (.leaf ⟨((3841, -3662, -5150),
    (-1010, -6305, 3730), (-6238, -1234, -3775)), 1, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0399 : BasePool := (.node gPool3p25_pool25_part_0397
    gPool3p25_pool25_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0400 : BasePool := (.leaf ⟨((6833, -2506,
    1310), (2806, 6433, -2330), (-350, 2650, 6895)), 1, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0401 : BasePool := (.leaf ⟨((-7009, -562, -2290),
    (-2270, -335, 7030), (-638, 7366, 145)), 1, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0402 : BasePool := (.node gPool3p25_pool25_part_0400
    gPool3p25_pool25_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0403 : BasePool := (.node gPool3p25_pool25_part_0399
    gPool3p25_pool25_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0404 : BasePool := (.leaf ⟨((-3247,
    -2746, 6050), (4454, 4097, 4250), (-4930, 5510, -145)), 1, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0405 : BasePool := (.leaf ⟨((-4255, 5630,
    2210), (2606, 4145, -5542), (-5458, -2410, -4369)), 1, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0406 : BasePool := (.node gPool3p25_pool25_part_0404
    gPool3p25_pool25_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0407 : BasePool := (.leaf ⟨((-3679,
    4550, -4522), (3878, -2575, -5746), (-5110, -5230, -1105)), 1, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0408 : BasePool := (.leaf ⟨((3775,
    -4730, -4250), (6074, 4145, 782), (1882, -3890, 6001)), 1, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0409 : BasePool := (.node gPool3p25_pool25_part_0407
    gPool3p25_pool25_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0410 : BasePool := (.node gPool3p25_pool25_part_0406
    gPool3p25_pool25_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0411 : BasePool := (.node gPool3p25_pool25_part_0403
    gPool3p25_pool25_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0412 : BasePool := (.node gPool3p25_pool25_part_0396
    gPool3p25_pool25_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0413 : BasePool := (.leaf ⟨((-1327, -5950, -4186), (6370,
    1105, -3590), (3514, -4250, 4927)), 1, 2, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0414 : BasePool := (.leaf ⟨((3247, 4930, -4454), (1090,
    4495, 5770), (6554, -3190, 1247)), 1, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0415 : BasePool := (.node gPool3p25_pool25_part_0413
    gPool3p25_pool25_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0416 : BasePool := (.leaf ⟨((1265, -6070, -4030), (7286,
    1055, 698), (2, -4090, 6161)), 1, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0417 : BasePool := (.leaf ⟨((-2815, 6530, 2030), (-2414,
    1105, -6902), (-6398, -3290, 1711)), 1, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0418 : BasePool := (.node gPool3p25_pool25_part_0416
    gPool3p25_pool25_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0419 : BasePool := (.node gPool3p25_pool25_part_0415
    gPool3p25_pool25_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0420 : BasePool := (.leaf ⟨((1855, -5930, -4010), (7126,
    1135, 1618), (-682, -4270, 5999)), 1, 2,
    9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0421 : BasePool := (.leaf ⟨((-5185, 5270, 170), (394,
    625,
    -7358), (-5258, -5150, -719)), 1, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0422 : BasePool := (.node gPool3p25_pool25_part_0420
    gPool3p25_pool25_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0423 : BasePool := (.leaf ⟨((3487, -3890, -5234), (6050,
    4145, 950), (2434, -4730, 5137)), 1, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0424 : BasePool := (.leaf ⟨((-6385, 2030, -3130), (-1954,
    -7105, -622), (-3178, 290, 6671)), 1, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0425 : BasePool := (.node gPool3p25_pool25_part_0423
    gPool3p25_pool25_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0426 : BasePool := (.node gPool3p25_pool25_part_0422
    gPool3p25_pool25_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0427 : BasePool := (.node gPool3p25_pool25_part_0419
    gPool3p25_pool25_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0428 : BasePool := (.leaf ⟨((-6305, 3670, 1210), (-3046,
    -3295, -5878), (-2378, -5510,
    4321)), 1, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0429 : BasePool := (.leaf ⟨((-3617, 6250, 1594), (3190,
    145,
    6670), (5606, 3950, -2767)),
    1, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0430 : BasePool := (.node gPool3p25_pool25_part_0428
    gPool3p25_pool25_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0431 : BasePool := (.leaf ⟨((1247, -5770, 4454), (3190,
    4495, 4930), (-6554, 1090, 3247)),
    1, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0432 : BasePool := (.leaf ⟨((-4223, 6070, -86), (-1370,
    -1055, -7190), (-5914, -4090, 1727)), 1, 3,
    6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0433 : BasePool := (.node gPool3p25_pool25_part_0431
    gPool3p25_pool25_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0434 : BasePool := (.node gPool3p25_pool25_part_0430
    gPool3p25_pool25_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0435 : BasePool := (.leaf ⟨((6433, -2330, 2806), (2650,
    6895, -350), (-2506, 1310, 6833)),
    1, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0436 : BasePool := (.leaf ⟨((-6929, -1010, -2378), (2578,
    -2255, -6554), (170, -6970, 2465)), 1, 3,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0437 : BasePool := (.node gPool3p25_pool25_part_0435
    gPool3p25_pool25_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0438 : BasePool := (.leaf ⟨((-3857, -5510, -3074), (5590,
    -4655, 1330), (-2926, -1630, 6593)), 1,
    3, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0439 : BasePool := (.leaf ⟨((-6721, 1910, -2422), (-1078,
    -6895, -2446), (-2890, -1870, 6545)), 1, 3,
    14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0440 : BasePool := (.node gPool3p25_pool25_part_0438
    gPool3p25_pool25_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0441 : BasePool := (.node gPool3p25_pool25_part_0437
    gPool3p25_pool25_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0442 : BasePool := (.node gPool3p25_pool25_part_0434
    gPool3p25_pool25_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0443 : BasePool := (.node gPool3p25_pool25_part_0427
    gPool3p25_pool25_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0444 : BasePool := (.node gPool3p25_pool25_part_0412
    gPool3p25_pool25_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0445 : BasePool := (.leaf ⟨((833, -1870, 7106), (-7150,
    -1855,
    350), (1694, -6910, -2017)), 1, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0446 : BasePool := (.leaf ⟨((6769, -2750, -1142), (-1358,
    -5375,
    4894), (-2650, -4270, -5425)), 1, 3, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0447 : BasePool := (.node gPool3p25_pool25_part_0445
    gPool3p25_pool25_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0448 : BasePool := (.leaf ⟨((175, -6650, -3230), (3382,
    -2801, 5950), (-6574, -1618, 2975)), 1, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0449 : BasePool := (.leaf ⟨((-2465, 6970, -170), (2378,
    671,
    -6970), (-6554, -2378, -2465)), 1, 4, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0450 : BasePool := (.node gPool3p25_pool25_part_0448
    gPool3p25_pool25_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0451 : BasePool := (.node gPool3p25_pool25_part_0447
    gPool3p25_pool25_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0452 : BasePool := (.leaf ⟨((-6145, 2210, 3470),
    (2, 6239, -3970), (-4114, -3298, -5185)), 1, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0453 : BasePool := (.leaf ⟨((-1055, -7310, 370), (3218,
    -799, -6610), (6574, -782, 3295)), 1, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0454 : BasePool := (.node gPool3p25_pool25_part_0452
    gPool3p25_pool25_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0455 : BasePool := (.leaf ⟨((-6671, 3178, -290), (-3130,
    -6385, 2030), (622, 1954, 7105)), 1, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0456 : BasePool := (.leaf ⟨((-1247, -6554, 3190), (5546,
    1247,
    4730), (-4730, 3190, 4705)), 1, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0457 : BasePool := (.node gPool3p25_pool25_part_0455
    gPool3p25_pool25_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0458 : BasePool := (.node gPool3p25_pool25_part_0454
    gPool3p25_pool25_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0459 : BasePool := (.node gPool3p25_pool25_part_0451
    gPool3p25_pool25_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0460 : BasePool := (.leaf ⟨((5215, -4970,
    -1670), (-5062, -4159, -3430), (1366, 3562, -6335)), 1, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0461 : BasePool := (.leaf ⟨((-5455, 3590,
    3470), (-2858, 1969, -6530), (-4094, -6158, -65)), 1, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0462 : BasePool := (.node gPool3p25_pool25_part_0460
    gPool3p25_pool25_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0463 : BasePool := (.leaf ⟨((1615, 4930,
    -5270), (5522, -4321, -2350), (-4646, -3422, -4625)), 1, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0464 : BasePool := (.leaf ⟨((3775, -5150,
    3730), (-6238, -3841, 1010), (1234, -3662, -6305)), 1, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0465 : BasePool := (.node gPool3p25_pool25_part_0463
    gPool3p25_pool25_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0466 : BasePool := (.node gPool3p25_pool25_part_0462
    gPool3p25_pool25_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0467 : BasePool := (.leaf ⟨((-97, -6754, -3010), (7154,
    -847, 1670), (-1870, -2890, 6545)), 1, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0468 : BasePool := (.leaf ⟨((-1745, -5990, 3970), (-6518,
    -401, -3470), (3026, -4318, -5185)), 1, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0469 : BasePool := (.node gPool3p25_pool25_part_0467
    gPool3p25_pool25_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0470 : BasePool := (.leaf ⟨((-785, -6770, -2870), (-7342,
    881, -70), (406, 2842, -6815)), 1, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0471 : BasePool := (.leaf ⟨((145, 7390, -230), (3422,
    -271,
    -6550), (-6554, 22, -3425)), 1, 4, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0472 : BasePool := (.node gPool3p25_pool25_part_0470
    gPool3p25_pool25_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0473 : BasePool := (.node gPool3p25_pool25_part_0469
    gPool3p25_pool25_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0474 : BasePool := (.node gPool3p25_pool25_part_0466
    gPool3p25_pool25_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0475 : BasePool := (.node gPool3p25_pool25_part_0459
    gPool3p25_pool25_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0476 : BasePool := (.leaf ⟨((6239, -3502, -1870), (-1870,
    -5665, 4370), (-3502, -3214,
    -5665)), 1, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0477 : BasePool := (.leaf ⟨((6785, -2686, -1198), (1870,
    1615, 6970), (-2270, -6698,
    2161)), 1, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0478 : BasePool := (.node gPool3p25_pool25_part_0476
    gPool3p25_pool25_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0479 : BasePool := (.leaf ⟨((1615, -782, 7174), (-1630,
    -7201, -418), (7030, -1490,
    -1745)), 1, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0480 : BasePool := (.leaf ⟨((1135, 7126, 1618), (-5930,
    1855, -4010), (-4270, -682,
    5999)), 1, 5, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0481 : BasePool := (.node gPool3p25_pool25_part_0479
    gPool3p25_pool25_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0482 : BasePool := (.node gPool3p25_pool25_part_0478
    gPool3p25_pool25_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0483 : BasePool := (.leaf ⟨((-4495, 4334, 3962), (2030,
    -3535, 6170),
    (5510, 4838, 959)), 1, 5, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0484 : BasePool := (.leaf ⟨((145, 6250, -3950), (3190,
    -3617, -5606), (-6670,
    -1594, -2767)), 1, 5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0485 : BasePool := (.node gPool3p25_pool25_part_0483
    gPool3p25_pool25_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0486 : BasePool := (.leaf ⟨((-4495, 5858, -406), (-5390,
    -4319, -2642),
    (-2330, -1310, 6895)), 1, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0487 : BasePool := (.leaf ⟨((1055, 7190, 1370), (-4090,
    1727, -5914),
    (-6070, 86, 4223)), 1, 5, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0488 : BasePool := (.node gPool3p25_pool25_part_0486
    gPool3p25_pool25_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0489 : BasePool := (.node gPool3p25_pool25_part_0485
    gPool3p25_pool25_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0490 : BasePool := (.node gPool3p25_pool25_part_0482
    gPool3p25_pool25_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0491 : BasePool := (.leaf ⟨((-1855, -2650, 6650),
    (-5930, 4417, 106), (-4010, -5306, -3233)), 1, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0492 : BasePool := (.leaf ⟨((145, -5510, 4930), (4250,
    4097, 4454), (-6050, 2746, 3247)), 1, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0493 : BasePool := (.node gPool3p25_pool25_part_0491
    gPool3p25_pool25_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0494 : BasePool := (.leaf ⟨((4895, 4730, -2890), (-5350,
    3023, -4114), (-1450, 4814, 5423)), 1, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0495 : BasePool := (.leaf ⟨((-2095, -7090, 170), (-3890,
    1297,
    6154), (-5930, 1654, -4097)), 1, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0496 : BasePool := (.node gPool3p25_pool25_part_0494
    gPool3p25_pool25_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0497 : BasePool := (.node gPool3p25_pool25_part_0493
    gPool3p25_pool25_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0498 : BasePool := (.leaf ⟨((4895, -5350, -1450),
    (-1450, -3103, 6554), (-5350, -4054, -3103)), 1, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0499 : BasePool := (.leaf ⟨((2015, 6998, 1286), (1430,
    911, -7198), (-6970, 2210, -1105)), 1, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0500 : BasePool := (.node gPool3p25_pool25_part_0498
    gPool3p25_pool25_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0501 : BasePool := (.leaf ⟨((335, 6914, -2602), (-2270,
    2575, 6550), (7030, 502, 2239)), 1, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0502 : BasePool := (.leaf ⟨((4145, -4270, -4390), (5950,
    4063,
    1666), (1450, -4466, 5713)), 1, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0503 : BasePool := (.node gPool3p25_pool25_part_0501
    gPool3p25_pool25_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0504 : BasePool := (.node gPool3p25_pool25_part_0500
    gPool3p25_pool25_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0505 : BasePool := (.node gPool3p25_pool25_part_0497
    gPool3p25_pool25_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0506 : BasePool := (.node gPool3p25_pool25_part_0490
    gPool3p25_pool25_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0507 : BasePool := (.node gPool3p25_pool25_part_0475
    gPool3p25_pool25_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0508 : BasePool := (.node gPool3p25_pool25_part_0444
    gPool3p25_pool25_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0509 : BasePool := (.node gPool3p25_pool25_part_0381
    gPool3p25_pool25_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p25_pool25_part_0510 : BasePool := (.node gPool3p25_pool25_part_0254
    gPool3p25_pool25_part_0509)

/-- Generated certificate root. -/
noncomputable def pool25 : BasePool := gPool3p25_pool25_part_0510

theorem pool25_ok : poolValid 17 29 dirs17 dirs29 pool25 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
