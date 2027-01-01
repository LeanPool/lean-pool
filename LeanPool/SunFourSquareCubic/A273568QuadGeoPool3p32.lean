/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p32 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool32` for the quad geo pool3p32 case. -/
noncomputable abbrev gPool3p32_pool32_part_0000 : BasePool := (.leaf ⟨((833, 1870, 7106), (-7106,
    -1615, 1258), (1870, -6970, 1615)), 3, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0001 : BasePool := (.leaf ⟨((-6001, -170, -4318), (4250,
    1105,
    -5950), (782, -7310, -799)), 3, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0002 : BasePool := (.node gPool3p32_pool32_part_0000
    gPool3p32_pool32_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0003 : BasePool := (.leaf ⟨((-405, -6480, -3540), (240,
    -3555,
    6480), (-7380, 240, 405)), 0, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0004 : BasePool := (.leaf ⟨((-1395, 7260, -180), (7020,
    1395, 1860),
    (1860, 180, -7155)), 0, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0005 : BasePool := (.node gPool3p32_pool32_part_0003
    gPool3p32_pool32_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0006 : BasePool := (.node gPool3p32_pool32_part_0002
    gPool3p32_pool32_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0007 : BasePool := (.leaf ⟨((-625, 5270, 5150), (5650,
    -2975,
    3730), (4730, 4250, -3775)), 1, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0008 : BasePool := (.leaf ⟨((-4255, -4510, -4030),
    (-1610,
    -3905,
    6070), (-5830, 4370, 1265)), 1, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0009 : BasePool := (.node gPool3p32_pool32_part_0007
    gPool3p32_pool32_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0010 : BasePool := (.leaf ⟨((-2975, 3730, 5650), (4250,
    -3775, 4730), (5270, 5150, -625)), 1, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0011 : BasePool := (.leaf ⟨((7295, 1010, 670), (1210,
    -6305,
    -3670), (70, 3730, -6385)), 2, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0012 : BasePool := (.node gPool3p32_pool32_part_0010
    gPool3p32_pool32_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0013 : BasePool := (.node gPool3p32_pool32_part_0009
    gPool3p32_pool32_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0014 : BasePool := (.node gPool3p32_pool32_part_0006
    gPool3p32_pool32_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0015 : BasePool := (.leaf ⟨((-4895, -5150,
    -2050), (5350, -5105, 50), (-1450, -1450, 7105)), 2, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0016 : BasePool := (.leaf ⟨((4465, -5570,
    -1930), (4970, 2255, 4990), (-3170, -4310, 5105)), 2, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0017 : BasePool := (.node gPool3p32_pool32_part_0015
    gPool3p32_pool32_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0018 : BasePool := (.leaf ⟨((-7055,
    -2210, 170), (-1190, 4255, 5930), (-1870, 5630, -4415)), 2, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0019 : BasePool := (.leaf ⟨((-2785, 6830,
    530), (3430, 895, 6490), (5930, 2690, -3505)), 1, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0020 : BasePool := (.node gPool3p32_pool32_part_0018
    gPool3p32_pool32_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0021 : BasePool := (.node gPool3p32_pool32_part_0017
    gPool3p32_pool32_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0022 : BasePool := (.leaf ⟨((-5185,
    5270, 170), (3970, 3745, 4990), (3470, 3590, -5455)), 1, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0023 : BasePool := (.leaf ⟨((-1105, 7250,
    950), (4250, -145, 6050), (5950, 1450, -4145)), 1, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0024 : BasePool := (.node gPool3p32_pool32_part_0022
    gPool3p32_pool32_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0025 : BasePool := (.leaf ⟨((-6655, -3190,
    -470), (590, -145, -7370), (3170, -6670, 385)), 2, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0026 : BasePool := (.leaf ⟨((-7105, -2030, 290),
    (-1670, 6335, 3430), (-1190, 3230, -6545)), 3, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0027 : BasePool := (.node gPool3p32_pool32_part_0025
    gPool3p32_pool32_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0028 : BasePool := (.node gPool3p32_pool32_part_0024
    gPool3p32_pool32_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0029 : BasePool := (.node gPool3p32_pool32_part_0021
    gPool3p32_pool32_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0030 : BasePool := (.node gPool3p32_pool32_part_0014
    gPool3p32_pool32_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0031 : BasePool := (.leaf ⟨((-385, 6670, 3170), (-7370,
    -145, -590), (-470, -3190, 6655)), 3, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0032 : BasePool := (.leaf ⟨((-3775, 4250, 4730), (3730,
    -2975, 5650), (5150, 5270, -625)), 1, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0033 : BasePool := (.node gPool3p32_pool32_part_0031
    gPool3p32_pool32_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0034 : BasePool := (.leaf ⟨((1055, 7310, -370), (-7190,
    1105, 1330), (1370, 170, 7265)), 1, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0035 : BasePool := (.leaf ⟨((-1135,
    4730, 5570), (4270, -4145, 4390), (5930, 3890, -2095)), 1, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0036 : BasePool := (.node gPool3p32_pool32_part_0034
    gPool3p32_pool32_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0037 : BasePool := (.node gPool3p32_pool32_part_0033
    gPool3p32_pool32_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0038 : BasePool := (.leaf ⟨((2575, 6550, -2270), (5230,
    -3425, -3950), (-4550, -230, -5825)), 1, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0039 : BasePool := (.leaf ⟨((-1025, 6230, 3850), (-5950,
    -2975, 3230), (4270, -2650, 5425)), 3, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0040 : BasePool := (.node gPool3p32_pool32_part_0038
    gPool3p32_pool32_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0041 : BasePool := (.leaf ⟨((-1055, -4090, -6070),
    (-5410,
    -3695, 3430), (-4930, 4930, -2465)), 4, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0042 : BasePool := (.leaf ⟨((-545, 6110, 4130), (6890,
    -1055, 2470), (2630, 4030, -5615)), 4, 0, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0043 : BasePool := (.node gPool3p32_pool32_part_0041
    gPool3p32_pool32_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0044 : BasePool := (.node gPool3p32_pool32_part_0040
    gPool3p32_pool32_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0045 : BasePool := (.node gPool3p32_pool32_part_0037
    gPool3p32_pool32_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0046 : BasePool := (.leaf ⟨((-785, 2870, 6770), (5630,
    -4145, 2410), (4730, 5410, -1745)), 4, 0,
    11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0047 : BasePool := (.leaf ⟨((2735, -3470, -5930), (-5770,
    2305, -4010), (3730, 6110, -1855)), 4, 0, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0048 : BasePool := (.node gPool3p32_pool32_part_0046
    gPool3p32_pool32_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0049 : BasePool := (.leaf ⟨((4365, 4620, 3780), (5964,
    -3573, -2520), (252, 4536, -5835)), 0, 1, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0050 : BasePool := (.leaf ⟨((-5427, -3540, -3564), (4236,
    -405, -6048), (2700, -6480, 2325)), 0, 3, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0051 : BasePool := (.node gPool3p32_pool32_part_0049
    gPool3p32_pool32_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0052 : BasePool := (.node gPool3p32_pool32_part_0048
    gPool3p32_pool32_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0053 : BasePool := (.leaf ⟨((-6165, -4080, 180), (-2784,
    4437, 5220), (-2988, 4284, -5235)),
    0, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0054 : BasePool := (.leaf ⟨((765, -4968, 5424), (-6120,
    2595, 3240), (-4080, -4824, -3843)), 0, 6,
    18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0055 : BasePool := (.node gPool3p32_pool32_part_0053
    gPool3p32_pool32_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0056 : BasePool := (.leaf ⟨((-2575, 5230, 4550), (-6550,
    -3425, 230), (2270, -3950, 5825)), 3, 0,
    8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0057 : BasePool := (.leaf ⟨((-6145, -2210, -3470),
    (-3290,
    -1105, 6530), (-2470, 6970, -65)), 4, 0, 2,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0058 : BasePool := (.node gPool3p32_pool32_part_0056
    gPool3p32_pool32_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0059 : BasePool := (.node gPool3p32_pool32_part_0055
    gPool3p32_pool32_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0060 : BasePool := (.node gPool3p32_pool32_part_0052
    gPool3p32_pool32_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0061 : BasePool := (.node gPool3p32_pool32_part_0045
    gPool3p32_pool32_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0062 : BasePool := (.node gPool3p32_pool32_part_0030
    gPool3p32_pool32_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0063 : BasePool := (.leaf ⟨((-145, 3190, 6670), (590,
    6655,
    -3170),
    (-7370, 470, -385)), 4, 0, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0064 : BasePool := (.leaf ⟨((477, 6936, -2520), (7320,
    -765,
    -720), (-936,
    -2448, -6915)), 0, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0065 : BasePool := (.node gPool3p32_pool32_part_0063
    gPool3p32_pool32_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0066 : BasePool := (.leaf ⟨((-819, 3108, 6660), (3108,
    6219,
    -2520),
    (-6660, 2520, -1995)), 0, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0067 : BasePool := (.leaf ⟨((3285, -4080, -5220), (-4992,
    -5355, 1044),
    (-4356, 3060, -5133)), 0, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0068 : BasePool := (.node gPool3p32_pool32_part_0066
    gPool3p32_pool32_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0069 : BasePool := (.node gPool3p32_pool32_part_0065
    gPool3p32_pool32_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0070 : BasePool := (.leaf ⟨((1995, 2520, 6660), (5688,
    -4725,
    84), (4284, 5100, -3213)), 0, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0071 : BasePool := (.leaf ⟨((-4437, -5220, -2784),
    (-4284,
    5235, -2988),
    (4080, -180, -6165)), 0, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0072 : BasePool := (.node gPool3p32_pool32_part_0070
    gPool3p32_pool32_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0073 : BasePool := (.leaf ⟨((3213, -6180, -2484), (-5916,
    -3915,
    2088), (-3060, 1080, -6645)), 0, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0074 : BasePool := (.leaf ⟨((-3285, 4080, 5220), (-2784,
    4437,
    -5220), (-6012, -4284, -435)), 0, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0075 : BasePool := (.node gPool3p32_pool32_part_0073
    gPool3p32_pool32_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0076 : BasePool := (.node gPool3p32_pool32_part_0072
    gPool3p32_pool32_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0077 : BasePool := (.node gPool3p32_pool32_part_0069
    gPool3p32_pool32_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0078 : BasePool := (.leaf ⟨((-4851, -3132,
    -4620), (2268, -6699, 2160), (-5100, 0, 5355)), 0, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0079 : BasePool := (.leaf ⟨((3723, 4536, -4500),
    (6120, -1035, 4020), (1836, -5748, -4275)), 0, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0080 : BasePool := (.node gPool3p32_pool32_part_0078
    gPool3p32_pool32_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0081 : BasePool := (.leaf ⟨((6525, 2088,
    2784), (2520, 1245, -6840), (-2400, 6984, 387)), 0, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0082 : BasePool := (.leaf ⟨((-2325, -4212,
    -5616), (-7020, 1395, 1860), (0, 5916, -4437)), 0, 5, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0083 : BasePool := (.node gPool3p32_pool32_part_0081
    gPool3p32_pool32_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0084 : BasePool := (.node gPool3p32_pool32_part_0080
    gPool3p32_pool32_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0085 : BasePool := (.leaf ⟨((-5355, -3564, -3648), (3060,
    -6477, 1836), (-4080, -180, 6165)), 0, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0086 : BasePool := (.leaf ⟨((7295, 1010, -670), (1210,
    -6305, 3670), (-70, -3730, -6385)), 1, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0087 : BasePool := (.node gPool3p32_pool32_part_0085
    gPool3p32_pool32_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0088 : BasePool := (.leaf ⟨((5345, 4130, 3010), (-4970,
    5215, 1670), (-1190, -3230, 6545)), 2, 0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0089 : BasePool := (.leaf ⟨((4275, 1980, 5700), (1188,
    -7125, 1584), (5916, 0, -4437)), 0, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0090 : BasePool := (.node gPool3p32_pool32_part_0088
    gPool3p32_pool32_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0091 : BasePool := (.node gPool3p32_pool32_part_0087
    gPool3p32_pool32_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0092 : BasePool := (.node gPool3p32_pool32_part_0084
    gPool3p32_pool32_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0093 : BasePool := (.node gPool3p32_pool32_part_0077
    gPool3p32_pool32_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0094 : BasePool := (.leaf ⟨((5397, 5040, 396), (4896,
    -5355,
    1428), (1260, -780, -7245)), 0, 2, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0095 : BasePool := (.leaf ⟨((-6579, -2700, 2028), (-3060,
    6645, -1080), (-1428, -1800, -7029)), 0, 2, 17,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0096 : BasePool := (.node gPool3p32_pool32_part_0094
    gPool3p32_pool32_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0097 : BasePool := (.leaf ⟨((-6165, -180, -4080), (2988,
    -5235, -4284), (-2784, -5220, 4437)), 0, 3,
    4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0098 : BasePool := (.leaf ⟨((-3573, -4620, -4536), (5964,
    -4365, -252), (-2520, -3780, 5835)), 0, 3, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0099 : BasePool := (.node gPool3p32_pool32_part_0097
    gPool3p32_pool32_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0100 : BasePool := (.node gPool3p32_pool32_part_0096
    gPool3p32_pool32_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0101 : BasePool := (.leaf ⟨((5835, 2520, -3780), (-1512,
    -4725, -5484), (-4284, 5100,
    -3213)), 0, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0102 : BasePool := (.leaf ⟨((4149, 3960, 4668), (6120,
    -2805, -3060), (132, 5580, -4851)),
    0, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0103 : BasePool := (.node gPool3p32_pool32_part_0101
    gPool3p32_pool32_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0104 : BasePool := (.leaf ⟨((5397, -4896, -1260), (-5040,
    -5355, -780), (-396, 1428,
    -7245)), 0, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0105 : BasePool := (.leaf ⟨((6453, 1596, 3240), (1860,
    -7155, -180), (3096, 972, -6645)),
    0, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0106 : BasePool := (.node gPool3p32_pool32_part_0104
    gPool3p32_pool32_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0107 : BasePool := (.node gPool3p32_pool32_part_0103
    gPool3p32_pool32_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0108 : BasePool := (.node gPool3p32_pool32_part_0100
    gPool3p32_pool32_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0109 : BasePool := (.leaf ⟨((-765, 6120, 4080), (-3816,
    -3837, 5040),
    (6288, -1584, 3555)), 0, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0110 : BasePool := (.leaf ⟨((-1995, 6012, 3816), (-1980,
    -4275, 5700),
    (6840, 516, 2763)), 0, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0111 : BasePool := (.node gPool3p32_pool32_part_0109
    gPool3p32_pool32_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0112 : BasePool := (.leaf ⟨((-2805, 4248, 5364), (6120,
    -1035, 4020),
    (3060, 5964, -3123)), 0, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0113 : BasePool := (.leaf ⟨((1035, -2484, -6888), (180,
    6963, -2484), (7320,
    180, 1035)), 0, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0114 : BasePool := (.node gPool3p32_pool32_part_0112
    gPool3p32_pool32_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0115 : BasePool := (.node gPool3p32_pool32_part_0111
    gPool3p32_pool32_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0116 : BasePool := (.leaf ⟨((-2325, -4212, 5616), (-7020,
    1395,
    -1860), (0, -5916, -4437)), 0, 6, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0117 : BasePool := (.leaf ⟨((-4275, -4500, 4020), (-1836,
    -3723,
    -6120), (5748, -4536, 1035)), 0, 1, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0118 : BasePool := (.node gPool3p32_pool32_part_0116
    gPool3p32_pool32_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0119 : BasePool := (.leaf ⟨((-3573, -4536, -4620),
    (-2520,
    5835, -3780), (5964, -252, -4365)), 0, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0120 : BasePool := (.leaf ⟨((-7155, -1260, 1380), (-1836,
    3723, -6120), (348, -6264, -3915)), 0, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0121 : BasePool := (.node gPool3p32_pool32_part_0119
    gPool3p32_pool32_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0122 : BasePool := (.node gPool3p32_pool32_part_0118
    gPool3p32_pool32_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0123 : BasePool := (.node gPool3p32_pool32_part_0115
    gPool3p32_pool32_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0124 : BasePool := (.node gPool3p32_pool32_part_0108
    gPool3p32_pool32_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0125 : BasePool := (.node gPool3p32_pool32_part_0093
    gPool3p32_pool32_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0126 : BasePool := (.node gPool3p32_pool32_part_0062
    gPool3p32_pool32_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0127 : BasePool := (.leaf ⟨((6435, 1224, 3432), (1080,
    -7293, 576), (3480, 0, -6525)), 0, 5, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0128 : BasePool := (.leaf ⟨((-7125, -1188, -1584),
    (-1980,
    4275, 5700), (0, 5916, -4437)), 0, 5, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0129 : BasePool := (.node gPool3p32_pool32_part_0127
    gPool3p32_pool32_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0130 : BasePool := (.leaf ⟨((-2639, -6902, -290), (-3590,
    1105, 6370), (-5902, 2414, -3745)), 1, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0131 : BasePool := (.leaf ⟨((497, 4046, 6170), (-6446,
    3247,
    -1610), (-3590, -5270, 3745)), 1, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0132 : BasePool := (.node gPool3p32_pool32_part_0130
    gPool3p32_pool32_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0133 : BasePool := (.node gPool3p32_pool32_part_0129
    gPool3p32_pool32_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0134 : BasePool := (.leaf ⟨((-7057, -826, -2050), (874,
    -7343, -50), (-2030, -290, 7105)), 1, 1, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0135 : BasePool := (.leaf ⟨((3073, -5786, 3430), (-2486,
    2527, 6490), (-6250, -3850, -895)), 1, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0136 : BasePool := (.node gPool3p32_pool32_part_0134
    gPool3p32_pool32_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0137 : BasePool := (.leaf ⟨((-6655, -2290, 2270), (2878,
    -1871, 6550), (-1454, 6778, 2575)), 1, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0138 : BasePool := (.leaf ⟨((-1777, 6914, -1930), (-4786,
    -2623, -4990), (-5350, 50, 5105)), 1, 1, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0139 : BasePool := (.node gPool3p32_pool32_part_0137
    gPool3p32_pool32_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0140 : BasePool := (.node gPool3p32_pool32_part_0136
    gPool3p32_pool32_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0141 : BasePool := (.node gPool3p32_pool32_part_0133
    gPool3p32_pool32_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0142 : BasePool := (.leaf ⟨((1777, 4786, 5350), (6914,
    -2623, 50), (1930, 4990, -5105)), 1, 1, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0143 : BasePool := (.leaf ⟨((1343, 5174, -5110), (-7174,
    1793, -70), (1190, 4970, 5345)), 1, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0144 : BasePool := (.node gPool3p32_pool32_part_0142
    gPool3p32_pool32_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0145 : BasePool := (.leaf ⟨((-4321, -4930, 3422), (2078,
    -5185, -4846), (5630, -1870, 4415)), 1, 2, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0146 : BasePool := (.leaf ⟨((-5263, -3010, -4234),
    (-4690,
    5345, 2030), (2234, 4130, -5713)), 1, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0147 : BasePool := (.node gPool3p32_pool32_part_0145
    gPool3p32_pool32_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0148 : BasePool := (.node gPool3p32_pool32_part_0144
    gPool3p32_pool32_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0149 : BasePool := (.leaf ⟨((929, -1930, -7078), (5878,
    4465, -446), (4390, -5570, 2095)), 1, 2, 9,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0150 : BasePool := (.leaf ⟨((-5777, -3890, -2486), (4510,
    -3905, -4370), (986, -4930, 5423)), 1, 2, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0151 : BasePool := (.node gPool3p32_pool32_part_0149
    gPool3p32_pool32_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0152 : BasePool := (.leaf ⟨((6815, -70, 2870), (-406,
    7295,
    1142), (-2842, -1210, 6719)), 1, 2, 11,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0153 : BasePool := (.leaf ⟨((4063, 4270, -4466), (5950,
    -4145, 1450), (-1666, -4390, -5713)), 1, 2, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0154 : BasePool := (.node gPool3p32_pool32_part_0152
    gPool3p32_pool32_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0155 : BasePool := (.node gPool3p32_pool32_part_0151
    gPool3p32_pool32_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0156 : BasePool := (.node gPool3p32_pool32_part_0148
    gPool3p32_pool32_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0157 : BasePool := (.node gPool3p32_pool32_part_0141
    gPool3p32_pool32_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0158 : BasePool := (.leaf ⟨((1615, 1870, 6970), (-2686,
    6785, -1198), (-6698,
    -2270, 2161)), 1, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0159 : BasePool := (.leaf ⟨((-1025, 4270, 5950), (-2674,
    5375, -4318), (-6818,
    -2750, 799)), 1, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0160 : BasePool := (.node gPool3p32_pool32_part_0158
    gPool3p32_pool32_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0161 : BasePool := (.leaf ⟨((-65, 6970, 2470), (-6694,
    -1105, 2942), (3142,
    -2210, 6319)), 1, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0162 : BasePool := (.leaf ⟨((-1871, 6550, 2878), (-6778,
    -2575, 1454), (2290, -2270,
    6655)), 1, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0163 : BasePool := (.node gPool3p32_pool32_part_0161
    gPool3p32_pool32_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0164 : BasePool := (.node gPool3p32_pool32_part_0160
    gPool3p32_pool32_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0165 : BasePool := (.leaf ⟨((5345, 4130, -3010), (3934,
    -545, 6238), (3262,
    -6110, -2591)), 1, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0166 : BasePool := (.leaf ⟨((3505, 3130, 5710), (2326,
    5455,
    -4418), (-6082, 3890,
    1601)), 1, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0167 : BasePool := (.node gPool3p32_pool32_part_0165
    gPool3p32_pool32_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0168 : BasePool := (.leaf ⟨((-1423, 7250, 314), (-2290,
    -145, -7030), (-6886, -1450,
    2273)), 1, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0169 : BasePool := (.leaf ⟨((-6335, -1670, 3430), (1366,
    5215, 5062), (-3562, 4970, -4159)),
    1, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0170 : BasePool := (.node gPool3p32_pool32_part_0168
    gPool3p32_pool32_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0171 : BasePool := (.node gPool3p32_pool32_part_0167
    gPool3p32_pool32_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0172 : BasePool := (.node gPool3p32_pool32_part_0164
    gPool3p32_pool32_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0173 : BasePool := (.leaf ⟨((1937, -6550, 2834), (6970,
    1105, -2210), (1534,
    3250, 6463)), 1, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0174 : BasePool := (.leaf ⟨((-5215, 4970, 1670), (-106,
    2255, -7042), (-5242, -4990,
    -1519)), 1, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0175 : BasePool := (.node gPool3p32_pool32_part_0173
    gPool3p32_pool32_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0176 : BasePool := (.leaf ⟨((-1121, -2030, -7022), (1778,
    6815, -2254), (7090,
    -2030, -545)), 1, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0177 : BasePool := (.leaf ⟨((-97, -3010, -6754), (-1870,
    6545, -2890), (7154, 1670,
    -847)), 1, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0178 : BasePool := (.node gPool3p32_pool32_part_0176
    gPool3p32_pool32_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0179 : BasePool := (.node gPool3p32_pool32_part_0175
    gPool3p32_pool32_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0180 : BasePool := (.leaf ⟨((1423, 2290, 6886), (-7250,
    145,
    1450), (314,
    -7030, 2273)), 1, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0181 : BasePool := (.leaf ⟨((-1615, -4930, 5270), (2914,
    4495, 5098), (-6602, 3190,
    961)), 1, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0182 : BasePool := (.node gPool3p32_pool32_part_0180
    gPool3p32_pool32_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0183 : BasePool := (.leaf ⟨((-2095, 6830, 1910), (-3134,
    895, -6638), (-6362, -2690,
    2641)), 1, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0184 : BasePool := (.leaf ⟨((5185, -4730, -2330), (-5066,
    -5375, -362), (-1462, 1850,
    -7009)), 1, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0185 : BasePool := (.node gPool3p32_pool32_part_0183
    gPool3p32_pool32_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0186 : BasePool := (.node gPool3p32_pool32_part_0182
    gPool3p32_pool32_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0187 : BasePool := (.node gPool3p32_pool32_part_0179
    gPool3p32_pool32_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0188 : BasePool := (.node gPool3p32_pool32_part_0172
    gPool3p32_pool32_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0189 : BasePool := (.node gPool3p32_pool32_part_0157
    gPool3p32_pool32_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0190 : BasePool := (.leaf ⟨((-4879, -2470, -4978),
    (4522, -5615, -1646), (-3230, -4130, 5215)), 1, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0191 : BasePool := (.leaf ⟨((-4607, 4990, 2926),
    (-1870, 2255, -6790), (-5474, -4970, -143)), 1, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0192 : BasePool := (.node gPool3p32_pool32_part_0190
    gPool3p32_pool32_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0193 : BasePool := (.leaf ⟨((-719, -7358,
    -170), (5150, -625, 5270), (-5258, 394, 5185)), 1, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0194 : BasePool := (.leaf ⟨((-545, 2410, 6970),
    (-5878, 4079, -1870), (-4454, -5678, 1615)), 1, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0195 : BasePool := (.node gPool3p32_pool32_part_0193
    gPool3p32_pool32_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0196 : BasePool := (.node gPool3p32_pool32_part_0192
    gPool3p32_pool32_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0197 : BasePool := (.leaf ⟨((4495,
    3190, 4930), (-5098, -961, 5270), (2914, -6602, 1615)), 1, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0198 : BasePool := (.leaf ⟨((-6929, -2378,
    -1010), (170, 2465, -6970), (2578, -6554, -2255)), 1, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0199 : BasePool := (.node gPool3p32_pool32_part_0197
    gPool3p32_pool32_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0200 : BasePool := (.leaf ⟨((2641,
    -6638, -1910), (2690, -895, 6830), (-6362, -3134, 2095)), 1, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0201 : BasePool := (.leaf ⟨((6305, 3170,
    2210), (-3730, 3887, 5066), (1010, -5434, 4913)), 1, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0202 : BasePool := (.node gPool3p32_pool32_part_0200
    gPool3p32_pool32_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0203 : BasePool := (.node gPool3p32_pool32_part_0199
    gPool3p32_pool32_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0204 : BasePool := (.node gPool3p32_pool32_part_0196
    gPool3p32_pool32_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0205 : BasePool := (.leaf ⟨((-5345, -4130, 3010), (2030,
    -5713, -4234), (4690, -2234, 5263)), 1, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0206 : BasePool := (.leaf ⟨((4145, 6050, 950), (-3890,
    3487,
    -5234), (-4730, 2434, 5137)), 1, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0207 : BasePool := (.node gPool3p32_pool32_part_0205
    gPool3p32_pool32_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0208 : BasePool := (.leaf ⟨((2465, 6902, 986), (-3430,
    2111,
    -6202), (-6070, 1610, 3905)), 1, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0209 : BasePool := (.leaf ⟨((-4255,
    -5830, 1610), (-1190, 2737, 6766), (-5930, 3634, -2513)), 1, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0210 : BasePool := (.node gPool3p32_pool32_part_0208
    gPool3p32_pool32_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0211 : BasePool := (.node gPool3p32_pool32_part_0207
    gPool3p32_pool32_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0212 : BasePool := (.leaf ⟨((3425, -22, 6554), (-6550,
    -271,
    3422), (230, -7390, -145)), 1, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0213 : BasePool := (.leaf ⟨((-1055,
    2158, 6994), (-6110, 3631, -2042), (-4030, -6070, 1265)), 1, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0214 : BasePool := (.node gPool3p32_pool32_part_0212
    gPool3p32_pool32_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0215 : BasePool := (.leaf ⟨((-4895, -5150, 2050), (2050,
    -4223, -5714), (5150, -3214, 4223)), 1, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0216 : BasePool := (.leaf ⟨((2015, 4718, -5326), (-3170,
    5551, 3718), (6370, 1270, 3535)), 1, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0217 : BasePool := (.node gPool3p32_pool32_part_0215
    gPool3p32_pool32_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0218 : BasePool := (.node gPool3p32_pool32_part_0214
    gPool3p32_pool32_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0219 : BasePool := (.node gPool3p32_pool32_part_0211
    gPool3p32_pool32_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0220 : BasePool := (.node gPool3p32_pool32_part_0204
    gPool3p32_pool32_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0221 : BasePool := (.leaf ⟨((-1105, -4954, 5378), (-170,
    5455, 4990), (-7310, 622, -929)),
    1, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0222 : BasePool := (.leaf ⟨((1135, 442, 7294), (-5930,
    4369,
    658), (-4270, -5950, 1025)), 1, 6, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0223 : BasePool := (.node gPool3p32_pool32_part_0221
    gPool3p32_pool32_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0224 : BasePool := (.leaf ⟨((-2095, -6970, 1310), (-2570,
    -527, -6914), (6610, -2414, -2273)), 1, 6,
    3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0225 : BasePool := (.leaf ⟨((4495, 4522, -3746), (5510,
    -4879, 722), (-2030, -3230, -6335)), 1, 6, 3,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0226 : BasePool := (.node gPool3p32_pool32_part_0224
    gPool3p32_pool32_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0227 : BasePool := (.node gPool3p32_pool32_part_0223
    gPool3p32_pool32_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0228 : BasePool := (.leaf ⟨((385, 6538, -3434), (-7370,
    559,
    238), (470, 3410, 6545)), 1, 6,
    4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0229 : BasePool := (.leaf ⟨((-145, 6050, 4250), (-6670,
    1727, -2686), (-3190, -3886, 5423)), 1, 6, 4,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0230 : BasePool := (.node gPool3p32_pool32_part_0228
    gPool3p32_pool32_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0231 : BasePool := (.leaf ⟨((-3505, 5510, 3470), (-5930,
    -1073, -4286), (-2690, -4814, 4927)), 1, 6,
    8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0232 : BasePool := (.leaf ⟨((-4655, -5510, 1630), (5590,
    -3857, 2926), (-1330, 3074, 6593)), 1, 6, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0233 : BasePool := (.node gPool3p32_pool32_part_0231
    gPool3p32_pool32_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0234 : BasePool := (.node gPool3p32_pool32_part_0230
    gPool3p32_pool32_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0235 : BasePool := (.node gPool3p32_pool32_part_0227
    gPool3p32_pool32_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0236 : BasePool := (.leaf ⟨((5615, 4802, 314), (4130,
    -4561,
    -4102), (-2470, 3290,
    -6145)), 1, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0237 : BasePool := (.leaf ⟨((-2095, 3890, 5930), (-7090,
    -1297, -1654), (170, -6154,
    4097)), 1, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0238 : BasePool := (.node gPool3p32_pool32_part_0236
    gPool3p32_pool32_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0239 : BasePool := (.leaf ⟨((-3745, -4054, 4922), (6170,
    -3745, 1610), (1610, 4922,
    5279)), 1, 6, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0240 : BasePool := (.leaf ⟨((-4975, 638, -5434), (2750,
    6641, -1738), (4730, -3190,
    -4705)), 1, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0241 : BasePool := (.node gPool3p32_pool32_part_0239
    gPool3p32_pool32_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0242 : BasePool := (.node gPool3p32_pool32_part_0238
    gPool3p32_pool32_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0243 : BasePool := (.leaf ⟨((1105, 5950, -4250), (-6370,
    -1327, -3514),
    (-3590, 4186, 4927)), 1, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0244 : BasePool := (.leaf ⟨((-3505, 2690, 5930), (-3470,
    4927, -4286),
    (-5510, -4814, -1073)), 1, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0245 : BasePool := (.node gPool3p32_pool32_part_0243
    gPool3p32_pool32_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0246 : BasePool := (.leaf ⟨((1025, -7294, -658), (-4270,
    -1135,
    5930), (-5950, -442, -4369)), 1, 6, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0247 : BasePool := (.leaf ⟨((-5665, -4618, -1126), (470,
    1199,
    -7282), (4730, -5650, -625)), 1, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0248 : BasePool := (.node gPool3p32_pool32_part_0246
    gPool3p32_pool32_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0249 : BasePool := (.node gPool3p32_pool32_part_0245
    gPool3p32_pool32_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0250 : BasePool := (.node gPool3p32_pool32_part_0242
    gPool3p32_pool32_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0251 : BasePool := (.node gPool3p32_pool32_part_0235
    gPool3p32_pool32_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0252 : BasePool := (.node gPool3p32_pool32_part_0220
    gPool3p32_pool32_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0253 : BasePool := (.node gPool3p32_pool32_part_0189
    gPool3p32_pool32_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0254 : BasePool := (.node gPool3p32_pool32_part_0126
    gPool3p32_pool32_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0255 : BasePool := (.leaf ⟨((-4255, -4030, -4510), (2210,
    4097, -5746), (5630, -4654, -1153)), 1, 6, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0256 : BasePool := (.leaf ⟨((-1105, -6970, 2210), (6550,
    -1937, -2834), (3250, 1534, 6463)), 1, 6, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0257 : BasePool := (.node gPool3p32_pool32_part_0255
    gPool3p32_pool32_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0258 : BasePool := (.leaf ⟨((1615, -4646, -5522), (-5270,
    -4625, 2350), (-4930, 3422, -4321)), 1, 6, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0259 : BasePool := (.leaf ⟨((7009, 1462, 1850), (2330,
    -5185, -4730), (362, 5066, -5375)), 2, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0260 : BasePool := (.node gPool3p32_pool32_part_0258
    gPool3p32_pool32_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0261 : BasePool := (.node gPool3p32_pool32_part_0257
    gPool3p32_pool32_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0262 : BasePool := (.leaf ⟨((1489, -6998, -1870), (-5510,
    145, -4930), (4702, 2386, -5185)), 2, 1,
    4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0263 : BasePool := (.leaf ⟨((-6593, -3074, -1330), (2926,
    -3857, -5590), (1630, -5510, 4655)), 2, 1, 11,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0264 : BasePool := (.node gPool3p32_pool32_part_0262
    gPool3p32_pool32_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0265 : BasePool := (.leaf ⟨((1615, 6970, -1870), (5962,
    -209, 4370), (4066, -2462, -5665)), 2, 1, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0266 : BasePool := (.leaf ⟨((1247, 2210, 6946), (7250,
    -1105, -950), (754, 6970, -2353)), 2, 2, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0267 : BasePool := (.node gPool3p32_pool32_part_0265
    gPool3p32_pool32_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0268 : BasePool := (.node gPool3p32_pool32_part_0264
    gPool3p32_pool32_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0269 : BasePool := (.node gPool3p32_pool32_part_0261
    gPool3p32_pool32_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0270 : BasePool := (.leaf ⟨((-5489, 4930, -502), (-2798,
    -2465, 6386), (4090, 4930, 3695)),
    2, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0271 : BasePool := (.leaf ⟨((5729, 1190, 4522), (3178,
    4255,
    -5146), (-3430, 5930, 2785)), 2, 2, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0272 : BasePool := (.node gPool3p32_pool32_part_0270
    gPool3p32_pool32_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0273 : BasePool := (.leaf ⟨((847, 70, 7346), (1210,
    -7295,
    -70), (7246, 1210, -847)), 2, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0274 : BasePool := (.leaf ⟨((-527, 6970, 2414), (2570,
    -2095, 6610), (6914, 1310, -2273)), 2, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0275 : BasePool := (.node gPool3p32_pool32_part_0273
    gPool3p32_pool32_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0276 : BasePool := (.node gPool3p32_pool32_part_0272
    gPool3p32_pool32_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0277 : BasePool := (.leaf ⟨((-6815, -2870, -70), (406,
    -785,
    -7342), (2842, -6770, 881)), 2, 2, 10,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0278 : BasePool := (.leaf ⟨((3151, 6670, 518), (-4318,
    2465,
    -5474), (-5110, 2030, 4945)), 2, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0279 : BasePool := (.node gPool3p32_pool32_part_0277
    gPool3p32_pool32_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0280 : BasePool := (.leaf ⟨((-4495, -5770, 1090), (-5626,
    4625, 1282), (-1682, -50, -7201)), 2, 2, 12,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0281 : BasePool := (.leaf ⟨((1055, -4030, -6110), (-6994,
    1265, -2042), (2158, 6070, -3631)), 2, 2, 13,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0282 : BasePool := (.node gPool3p32_pool32_part_0280
    gPool3p32_pool32_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0283 : BasePool := (.node gPool3p32_pool32_part_0279
    gPool3p32_pool32_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0284 : BasePool := (.node gPool3p32_pool32_part_0276
    gPool3p32_pool32_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0285 : BasePool := (.node gPool3p32_pool32_part_0269
    gPool3p32_pool32_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0286 : BasePool := (.leaf ⟨((-2785, -3430, -5930),
    (-3674,
    -4655, 4418),
    (-5782, 4610, 49)), 2, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0287 : BasePool := (.leaf ⟨((4465, 1930, 5570), (2074,
    -7055, 782), (5518,
    1090, -4801)), 2, 2, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0288 : BasePool := (.node gPool3p32_pool32_part_0286
    gPool3p32_pool32_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0289 : BasePool := (.leaf ⟨((-6239, -2210, -3298), (-2,
    6145, -4114),
    (3970, -3470, -5185)), 2, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0290 : BasePool := (.leaf ⟨((-5185, 5270, -170), (4586,
    4625, 3502), (2602,
    2350, -6511)), 2, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0291 : BasePool := (.node gPool3p32_pool32_part_0289
    gPool3p32_pool32_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0292 : BasePool := (.node gPool3p32_pool32_part_0288
    gPool3p32_pool32_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0293 : BasePool := (.leaf ⟨((-2575, -5230, -4550),
    (-2114,
    5215,
    -4798), (6602, -370, -3311)), 2, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0294 : BasePool := (.leaf ⟨((1969, -6530, 2858), (6158,
    65,
    -4094),
    (3590, 3470, 5455)), 2, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0295 : BasePool := (.node gPool3p32_pool32_part_0293
    gPool3p32_pool32_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0296 : BasePool := (.leaf ⟨((-3103, -6670, 754), (-3470,
    2305, 6110),
    (-5746, 2210, -4097)), 2, 3, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0297 : BasePool := (.leaf ⟨((-463, -1666, -7190), (-6034,
    -4063, 1330),
    (-4250, 5950, -1105)), 2, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0298 : BasePool := (.node gPool3p32_pool32_part_0296
    gPool3p32_pool32_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0299 : BasePool := (.node gPool3p32_pool32_part_0295
    gPool3p32_pool32_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0300 : BasePool := (.node gPool3p32_pool32_part_0292
    gPool3p32_pool32_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0301 : BasePool := (.leaf ⟨((2977, 2914, 6110),
    (-2914, -5473, 4030), (6110, -4030, -1055)), 2, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0302 : BasePool := (.leaf ⟨((-5119, -5158, -1370),
    (5270, -5185, -170), (-842, -1094, 7265)), 2, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0303 : BasePool := (.node gPool3p32_pool32_part_0301
    gPool3p32_pool32_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0304 : BasePool := (.leaf ⟨((2575, -4550,
    -5230), (3878, -3679, 5110), (-5746, -4522, 1105)), 2, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0305 : BasePool := (.leaf ⟨((-3425, 6550, 230),
    (-6298, -3361, 1930), (1814, 698, 7135)), 2, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0306 : BasePool := (.node gPool3p32_pool32_part_0304
    gPool3p32_pool32_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0307 : BasePool := (.node gPool3p32_pool32_part_0303
    gPool3p32_pool32_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0308 : BasePool := (.leaf ⟨((6463, 166,
    3590), (1766, 6287, -3470), (-3130, 3890, 5455)), 2, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0309 : BasePool := (.leaf ⟨((-2527, 5786, 3850),
    (2486, -3073, 6250), (6490, 3430, -895)), 2, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0310 : BasePool := (.node gPool3p32_pool32_part_0308
    gPool3p32_pool32_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0311 : BasePool := (.leaf ⟨((4033, 4006, 4730),
    (-1594, -4783, 5410), (5990, -3970, -1745)), 2, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0312 : BasePool := (.leaf ⟨((-4495, 5510, -2030),
    (3962, 959, -6170), (-4334, -4838, -3535)), 2, 4, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0313 : BasePool := (.node gPool3p32_pool32_part_0311
    gPool3p32_pool32_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0314 : BasePool := (.node gPool3p32_pool32_part_0310
    gPool3p32_pool32_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0315 : BasePool := (.node gPool3p32_pool32_part_0307
    gPool3p32_pool32_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0316 : BasePool := (.node gPool3p32_pool32_part_0300
    gPool3p32_pool32_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0317 : BasePool := (.node gPool3p32_pool32_part_0285
    gPool3p32_pool32_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0318 : BasePool := (.leaf ⟨((-4465, -1930, -5570),
    (-5878,
    929, 4390), (-446, 7078, -2095)), 2, 4, 15,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0319 : BasePool := (.leaf ⟨((-385, 4046, 6178), (6670,
    -2465, 2030), (3170, 5678, -3521)), 2, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0320 : BasePool := (.node gPool3p32_pool32_part_0318
    gPool3p32_pool32_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0321 : BasePool := (.leaf ⟨((2785, -3674, -5782), (-3430,
    4655, -4610), (5930, 4418, 49)), 2, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0322 : BasePool := (.leaf ⟨((-3535, -3718, 5326), (-1270,
    -5551, -4718), (6370, -3170, 2015)), 2, 5, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0323 : BasePool := (.node gPool3p32_pool32_part_0321
    gPool3p32_pool32_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0324 : BasePool := (.node gPool3p32_pool32_part_0320
    gPool3p32_pool32_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0325 : BasePool := (.leaf ⟨((335, -7366, 562), (7030,
    145,
    -2290), (2270, 638, 7009)), 2, 5, 11,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0326 : BasePool := (.leaf ⟨((4145, 3890, -4730), (-6050,
    3487, -2434), (950, 5234, 5137)), 2, 5, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0327 : BasePool := (.node gPool3p32_pool32_part_0325
    gPool3p32_pool32_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0328 : BasePool := (.leaf ⟨((-5665, 4118, 2374), (4730,
    5249, 2182), (-470, 3190, -6655)), 2, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0329 : BasePool := (.leaf ⟨((545, 2030, 7090), (-6110,
    -3857, 1574), (4130, -5974, 1393)), 2, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0330 : BasePool := (.node gPool3p32_pool32_part_0328
    gPool3p32_pool32_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0331 : BasePool := (.node gPool3p32_pool32_part_0327
    gPool3p32_pool32_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0332 : BasePool := (.node gPool3p32_pool32_part_0324
    gPool3p32_pool32_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0333 : BasePool := (.leaf ⟨((-3905, 5458, -3106), (-3890,
    769, 6242), (4930, 4930, 2465)),
    2, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0334 : BasePool := (.leaf ⟨((2465, -5626, -4118), (170,
    4415, -5930), (6970, 1882, 1601)), 2, 5,
    17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0335 : BasePool := (.node gPool3p32_pool32_part_0333
    gPool3p32_pool32_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0336 : BasePool := (.leaf ⟨((2815, -6398, 2414), (2030,
    -1711, -6902), (6530, 3290, 1105)), 2,
    6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0337 : BasePool := (.leaf ⟨((1855, 6766, -2338), (-3730,
    2975, 5650), (6110, -238, 4159)), 2, 6, 3,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0338 : BasePool := (.node gPool3p32_pool32_part_0336
    gPool3p32_pool32_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0339 : BasePool := (.node gPool3p32_pool32_part_0335
    gPool3p32_pool32_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0340 : BasePool := (.leaf ⟨((-1105, 170, -7310), (6550,
    -3263, -1066), (-3250, -6634, 337)),
    2, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0341 : BasePool := (.leaf ⟨((6545, 290, 3430), (-1870,
    -5887, 4066), (2890, -4466, -5137)), 2, 6,
    17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0342 : BasePool := (.node gPool3p32_pool32_part_0340
    gPool3p32_pool32_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0343 : BasePool := (.leaf ⟨((2975, 6374, -2282), (-5270,
    3745, 3590), (4250, 182, 6049)), 2, 6,
    18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0344 : BasePool := (.leaf ⟨((2017, 7106, -350), (1694,
    -833,
    -7150), (-6910, 1870, -1855)), 3, 1, 2,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0345 : BasePool := (.node gPool3p32_pool32_part_0343
    gPool3p32_pool32_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0346 : BasePool := (.node gPool3p32_pool32_part_0342
    gPool3p32_pool32_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0347 : BasePool := (.node gPool3p32_pool32_part_0339
    gPool3p32_pool32_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0348 : BasePool := (.node gPool3p32_pool32_part_0332
    gPool3p32_pool32_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0349 : BasePool := (.leaf ⟨((-6593, -2074, -2630),
    (-2326,
    -1343, 6890),
    (-2410, 6970, 545)), 3, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0350 : BasePool := (.leaf ⟨((-7327, -986, 170), (-614,
    5423,
    4990), (-790,
    4930, -5455)), 3, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0351 : BasePool := (.node gPool3p32_pool32_part_0349
    gPool3p32_pool32_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0352 : BasePool := (.leaf ⟨((-6463, -2834, 2210), (1534,
    1937, 6970), (-3250,
    6550, -1105)), 3, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0353 : BasePool := (.leaf ⟨((-2591, -6238, 3010), (-6110,
    545, -4130), (3262, -3934,
    -5345)), 3, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0354 : BasePool := (.node gPool3p32_pool32_part_0352
    gPool3p32_pool32_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0355 : BasePool := (.node gPool3p32_pool32_part_0351
    gPool3p32_pool32_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0356 : BasePool := (.leaf ⟨((-335, -7030, -2270), (2602,
    -2239, 6550),
    (-6914, -502, 2575)), 3, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0357 : BasePool := (.leaf ⟨((4303, 5654, 2050), (4954,
    -1903, -5150), (-3410,
    4370, -4895)), 3, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0358 : BasePool := (.node gPool3p32_pool32_part_0356
    gPool3p32_pool32_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0359 : BasePool := (.leaf ⟨((-6607, -926, -3190), (3026,
    -4607, -4930),
    (-1370, -5710, 4495)), 3, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0360 : BasePool := (.leaf ⟨((1183, -7006, 2050), (7294,
    1217, -50), (-290,
    2030, 7105)), 3, 1, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0361 : BasePool := (.node gPool3p32_pool32_part_0359
    gPool3p32_pool32_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0362 : BasePool := (.node gPool3p32_pool32_part_0358
    gPool3p32_pool32_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0363 : BasePool := (.node gPool3p32_pool32_part_0355
    gPool3p32_pool32_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0364 : BasePool := (.leaf ⟨((-1121, 7022, -2030), (-7090,
    -545, 2030), (1778, 2254, 6815)), 3, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0365 : BasePool := (.leaf ⟨((-1745, 5990, 3970), (6518,
    -401,
    3470), (3026, 4318, -5185)), 3, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0366 : BasePool := (.node gPool3p32_pool32_part_0364
    gPool3p32_pool32_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0367 : BasePool := (.leaf ⟨((-1441, -7238, 470), (470,
    385,
    7370), (-7238, 1466, 385)), 3, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0368 : BasePool := (.leaf ⟨((7009, 1850, 1462), (-362,
    5375,
    -5066),
    (-2330, 4730, 5185)), 3, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0369 : BasePool := (.node gPool3p32_pool32_part_0367
    gPool3p32_pool32_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0370 : BasePool := (.node gPool3p32_pool32_part_0366
    gPool3p32_pool32_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0371 : BasePool := (.leaf ⟨((-2975, 3230, 5950), (-5006,
    -5425, 442), (4558, -3850, 4369)), 3, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0372 : BasePool := (.leaf ⟨((4753, 4250, -3746), (-5110,
    1105,
    -5230), (-2446, 5950, 3647)), 3, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0373 : BasePool := (.node gPool3p32_pool32_part_0371
    gPool3p32_pool32_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0374 : BasePool := (.leaf ⟨((2609, 1870, 6662), (6862,
    -1615,
    -2234), (890, 6970, -2305)), 3, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0375 : BasePool := (.leaf ⟨((-4847, -3850, -4046),
    (-5110,
    895, 5270),
    (-2254, 6250, -3247)), 3, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0376 : BasePool := (.node gPool3p32_pool32_part_0374
    gPool3p32_pool32_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0377 : BasePool := (.node gPool3p32_pool32_part_0373
    gPool3p32_pool32_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0378 : BasePool := (.node gPool3p32_pool32_part_0370
    gPool3p32_pool32_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0379 : BasePool := (.node gPool3p32_pool32_part_0363
    gPool3p32_pool32_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0380 : BasePool := (.node gPool3p32_pool32_part_0348
    gPool3p32_pool32_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0381 : BasePool := (.node gPool3p32_pool32_part_0317
    gPool3p32_pool32_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0382 : BasePool := (.leaf ⟨((6511, 1190, 3298), (-1798,
    7105, 986), (-3010, -1670, 6545)), 3, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0383 : BasePool := (.leaf ⟨((1265,
    -4370, -5830), (6866, -1265, 2438), (-2438, -5830, 3841)), 3, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0384 : BasePool := (.node gPool3p32_pool32_part_0382
    gPool3p32_pool32_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0385 : BasePool := (.leaf ⟨((-2849, 6530, -1982), (-6818,
    -2815, 526), (-290, 2030, 7105)), 3, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0386 : BasePool := (.leaf ⟨((3313, 6050, -2666), (-5630,
    4145, 2410), (3466, 950, 6463)), 3, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0387 : BasePool := (.node gPool3p32_pool32_part_0385
    gPool3p32_pool32_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0388 : BasePool := (.node gPool3p32_pool32_part_0384
    gPool3p32_pool32_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0389 : BasePool := (.leaf ⟨((2305, -6970, -890), (2234,
    1615, -6862), (6662, 1870, 2609)), 3, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0390 : BasePool := (.leaf ⟨((-2095, 6970, 1310), (-5626,
    -2465, 4118), (4318, 170, 6001)), 3, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0391 : BasePool := (.node gPool3p32_pool32_part_0389
    gPool3p32_pool32_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0392 : BasePool := (.leaf ⟨((1727, 6670, -2686), (-6050,
    -145, -4250), (-3886, 3190, 5423)), 3, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0393 : BasePool := (.leaf ⟨((-4751, -3670, 4318), (-2182,
    6385, 3026), (-5230, 670, -5185)), 3, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0394 : BasePool := (.node gPool3p32_pool32_part_0392
    gPool3p32_pool32_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0395 : BasePool := (.node gPool3p32_pool32_part_0391
    gPool3p32_pool32_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0396 : BasePool := (.node gPool3p32_pool32_part_0388
    gPool3p32_pool32_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0397 : BasePool := (.leaf ⟨((-5423, -4930, -986), (4990,
    -5455, -170), (-614, -790, 7327)), 3, 3,
    4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0398 : BasePool := (.leaf ⟨((-559, -3410, -6538), (-238,
    -6545, 3434), (-7370, 470, 385)), 3, 3, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0399 : BasePool := (.node gPool3p32_pool32_part_0397
    gPool3p32_pool32_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0400 : BasePool := (.leaf ⟨((-3425, -5230, -3950), (4114,
    -5185, 3298), (-5102, -670, 5311)), 3, 3, 6,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0401 : BasePool := (.leaf ⟨((-2543, 5510, -4226), (-6250,
    145, 3950), (3026, 4930, 4607)), 3, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0402 : BasePool := (.node gPool3p32_pool32_part_0400
    gPool3p32_pool32_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0403 : BasePool := (.node gPool3p32_pool32_part_0399
    gPool3p32_pool32_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0404 : BasePool := (.leaf ⟨((-2431, 6970, -442), (1142,
    -65,
    -7306), (-6890, -2470, -1055)), 3, 3,
    12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0405 : BasePool := (.leaf ⟨((1105, -6370, -3590), (-2414,
    -3745, 5902), (-6902, 290, -2639)), 3, 3, 17,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0406 : BasePool := (.node gPool3p32_pool32_part_0404
    gPool3p32_pool32_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0407 : BasePool := (.leaf ⟨((-527, 4310, 5986), (6970,
    2255,
    -1010), (-2414, 5570, -4223)), 3, 3,
    18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0408 : BasePool := (.leaf ⟨((-2639, 6902, -290), (6070,
    2465, 3430), (3298, 986, -6545)), 3, 4, 2,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0409 : BasePool := (.node gPool3p32_pool32_part_0407
    gPool3p32_pool32_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0410 : BasePool := (.node gPool3p32_pool32_part_0406
    gPool3p32_pool32_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0411 : BasePool := (.node gPool3p32_pool32_part_0403
    gPool3p32_pool32_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0412 : BasePool := (.node gPool3p32_pool32_part_0396
    gPool3p32_pool32_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0413 : BasePool := (.leaf ⟨((671, -5678, -4690), (-6670,
    -2465, 2030),
    (-3122, 4046, -5345)), 3, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0414 : BasePool := (.leaf ⟨((-1711, -6902, 2030), (-6230,
    2465, 3130),
    (-3598, -986, -6385)), 3, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0415 : BasePool := (.node gPool3p32_pool32_part_0413
    gPool3p32_pool32_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0416 : BasePool := (.leaf ⟨((5713, 4466, 1450), (-1666,
    4063, -5950),
    (-4390, 4270, 4145)), 3, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0417 : BasePool := (.leaf ⟨((1199, 4618, -5650), (-470,
    -5665, -4730),
    (-7282, 1126, -625)), 3, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0418 : BasePool := (.node gPool3p32_pool32_part_0416
    gPool3p32_pool32_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0419 : BasePool := (.node gPool3p32_pool32_part_0415
    gPool3p32_pool32_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0420 : BasePool := (.leaf ⟨((-2017, -1694, -6910),
    (-7106,
    833, 1870), (350, 7150, -1855)), 3, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0421 : BasePool := (.leaf ⟨((-1247, -754, -7250), (-6946,
    2353,
    950), (2210, 6970, -1105)), 3, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0422 : BasePool := (.node gPool3p32_pool32_part_0420
    gPool3p32_pool32_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0423 : BasePool := (.leaf ⟨((-401, 6518, -3470), (5990,
    -1745,
    -3970), (-4318, -3026, -5185)), 3, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0424 : BasePool := (.leaf ⟨((4625, 3502, 4586), (-2350,
    6511,
    -2602), (-5270, 170, 5185)), 3, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0425 : BasePool := (.node gPool3p32_pool32_part_0423
    gPool3p32_pool32_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0426 : BasePool := (.node gPool3p32_pool32_part_0422
    gPool3p32_pool32_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0427 : BasePool := (.node gPool3p32_pool32_part_0419
    gPool3p32_pool32_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0428 : BasePool := (.leaf ⟨((-1105, -7310,
    170), (7250, -1073, 986), (-950, 314, 7327)), 3, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0429 : BasePool := (.leaf ⟨((-1055, 4682, 5626),
    (-7190, 401, -1682), (-1370, -5710, 4495)), 3, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0430 : BasePool := (.node gPool3p32_pool32_part_0428
    gPool3p32_pool32_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0431 : BasePool := (.leaf ⟨((2015, 5326, 4718),
    (-6370, 3535, -1270), (-3170, -3718, 5551)), 3, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0432 : BasePool := (.leaf ⟨((5105, 1450, 5150), (4310,
    3103, -5146), (-3170, 6554, 1297)), 3, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0433 : BasePool := (.node gPool3p32_pool32_part_0431
    gPool3p32_pool32_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0434 : BasePool := (.node gPool3p32_pool32_part_0430
    gPool3p32_pool32_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0435 : BasePool := (.leaf ⟨((-3505, -530,
    -6490), (-5710, 3793, 2774), (3130, 6326, -2207)), 3, 5, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0436 : BasePool := (.leaf ⟨((-6655, -3170,
    590), (-2270, 5567, 4306), (-2290, 3694, -5983)), 3, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0437 : BasePool := (.node gPool3p32_pool32_part_0435
    gPool3p32_pool32_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0438 : BasePool := (.leaf ⟨((1615,
    -2914, -6602), (4930, -4495, 3190), (-5270, -5098, 961)), 3, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0439 : BasePool := (.leaf ⟨((6545, 3430,
    290), (2890, -5137, -4466), (-1870, 4066, -5887)), 3, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0440 : BasePool := (.node gPool3p32_pool32_part_0438
    gPool3p32_pool32_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0441 : BasePool := (.node gPool3p32_pool32_part_0437
    gPool3p32_pool32_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0442 : BasePool := (.node gPool3p32_pool32_part_0434
    gPool3p32_pool32_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0443 : BasePool := (.node gPool3p32_pool32_part_0427
    gPool3p32_pool32_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0444 : BasePool := (.node gPool3p32_pool32_part_0412
    gPool3p32_pool32_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0445 : BasePool := (.leaf ⟨((-2975, -6574, 1618), (-3230,
    -175, -6650), (5950, -3382, -2801)), 3,
    5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0446 : BasePool := (.leaf ⟨((4465, -5518, 2074), (5570,
    4801, 782), (-1930, 1090, 7055)), 3, 6, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0447 : BasePool := (.node gPool3p32_pool32_part_0445
    gPool3p32_pool32_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0448 : BasePool := (.leaf ⟨((-1105, 5950, 4250), (-1330,
    4063, -6034), (-7190, -1666, 463)), 3, 6, 3,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0449 : BasePool := (.leaf ⟨((545, 7366, 362), (-2630,
    -145,
    6910), (6890, -638, 2609)), 3, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0450 : BasePool := (.node gPool3p32_pool32_part_0448
    gPool3p32_pool32_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0451 : BasePool := (.node gPool3p32_pool32_part_0447
    gPool3p32_pool32_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0452 : BasePool := (.leaf ⟨((2785, -814, 6802), (-530,
    7295,
    1090), (-6830, -898, 2689)), 3, 6, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0453 : BasePool := (.leaf ⟨((2735, -6446, 2378), (3470,
    3505, 5510), (-5930, -922, 4321)), 3, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0454 : BasePool := (.node gPool3p32_pool32_part_0452
    gPool3p32_pool32_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0455 : BasePool := (.leaf ⟨((335, 2602, 6914), (-7030,
    2239,
    -502), (-2270, -6550, 2575)), 3, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0456 : BasePool := (.leaf ⟨((4145, -5630, -2410), (6050,
    3313, 2666), (-950, -3466, 6463)), 3, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0457 : BasePool := (.node gPool3p32_pool32_part_0455
    gPool3p32_pool32_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0458 : BasePool := (.node gPool3p32_pool32_part_0454
    gPool3p32_pool32_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0459 : BasePool := (.node gPool3p32_pool32_part_0451
    gPool3p32_pool32_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0460 : BasePool := (.leaf ⟨((1105, -6550, 3250), (6970,
    1937, 1534), (-2210, 2834, 6463)), 3, 6,
    17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0461 : BasePool := (.leaf ⟨((-4255, -1190, -5930), (3178,
    5729, -3430), (5146, -4522, -2785)), 4, 1, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0462 : BasePool := (.node gPool3p32_pool32_part_0460
    gPool3p32_pool32_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0463 : BasePool := (.leaf ⟨((-6049, -2282, -3590), (4250,
    -2975, -5270), (182, -6374, 3745)), 4, 1,
    10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0464 : BasePool := (.leaf ⟨((-2975, 6650, -1270), (6698,
    2689, -1610), (-986, -1798, -7105)), 4, 1, 17,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0465 : BasePool := (.node gPool3p32_pool32_part_0463
    gPool3p32_pool32_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0466 : BasePool := (.node gPool3p32_pool32_part_0462
    gPool3p32_pool32_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0467 : BasePool := (.leaf ⟨((1615, -7030, -1630), (-1258,
    -1919, 7030), (-7106, -1258,
    -1615)), 4, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0468 : BasePool := (.leaf ⟨((6545, 3010, -1670), (3298,
    -6511, 1190), (-986, -1798,
    -7105)), 4, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0469 : BasePool := (.node gPool3p32_pool32_part_0467
    gPool3p32_pool32_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0470 : BasePool := (.leaf ⟨((-5185, -170, -5270), (-3674,
    -5185, 3782), (-3782,
    5270, 3551)), 4, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0471 : BasePool := (.leaf ⟨((1727, -7190, -86), (-4090,
    -1055, 6070), (-5914, -1370,
    -4223)), 4, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0472 : BasePool := (.node gPool3p32_pool32_part_0470
    gPool3p32_pool32_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0473 : BasePool := (.node gPool3p32_pool32_part_0469
    gPool3p32_pool32_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0474 : BasePool := (.node gPool3p32_pool32_part_0466
    gPool3p32_pool32_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0475 : BasePool := (.node gPool3p32_pool32_part_0459
    gPool3p32_pool32_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0476 : BasePool := (.leaf ⟨((-4495, -2330, -5390), (406,
    -6895, 2642), (-5858, 1310, 4319)), 4, 3, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0477 : BasePool := (.leaf ⟨((-847, -1670, -7154), (-2890,
    -6545, 1870), (-6754, 3010, 97)), 4, 3, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0478 : BasePool := (.node gPool3p32_pool32_part_0476
    gPool3p32_pool32_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0479 : BasePool := (.leaf ⟨((6671, 3130, 622), (-3178,
    6385, 1954), (290, -2030, 7105)), 4, 3, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0480 : BasePool := (.leaf ⟨((-847, 1210, 7246), (-70,
    -7295,
    1210), (7346, 70, 847)), 4, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0481 : BasePool := (.node gPool3p32_pool32_part_0479
    gPool3p32_pool32_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0482 : BasePool := (.node gPool3p32_pool32_part_0478
    gPool3p32_pool32_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0483 : BasePool := (.leaf ⟨((-4159, -4970, 3562), (5062,
    -5215, -1366), (3430, 1670, 6335)), 4, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0484 : BasePool := (.leaf ⟨((2975, -6230, 2650), (-6154,
    -3695, -1778), (2822, -1490, -6671)), 4, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0485 : BasePool := (.node gPool3p32_pool32_part_0483
    gPool3p32_pool32_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0486 : BasePool := (.leaf ⟨((929, 5878, 4390),
    (1930, -4465, 5570), (7078, 446, -2095)), 4, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0487 : BasePool := (.leaf ⟨((-2273, 314, -7030), (6886,
    -1423, -2290), (-1450, -7250, 145)), 4, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0488 : BasePool := (.node gPool3p32_pool32_part_0486
    gPool3p32_pool32_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0489 : BasePool := (.node gPool3p32_pool32_part_0485
    gPool3p32_pool32_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0490 : BasePool := (.node gPool3p32_pool32_part_0482
    gPool3p32_pool32_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0491 : BasePool := (.leaf ⟨((-401,
    6518, 3470), (5990, -1745, 3970), (4318, 3026, -5185)), 4, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0492 : BasePool := (.leaf ⟨((3185, 6670,
    -230), (-5198, 2639, 4550), (4186, -1798, 5825)), 4, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0493 : BasePool := (.node gPool3p32_pool32_part_0491
    gPool3p32_pool32_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0494 : BasePool := (.leaf ⟨((-5665,
    -4730, -470), (-4118, 5249, -3190), (2374, -2182, -6655)), 4, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0495 : BasePool := (.leaf ⟨((49, -5782,
    4610), (-5930, -2785, -3430), (4418, -3674, -4655)), 4, 4, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0496 : BasePool := (.node gPool3p32_pool32_part_0494
    gPool3p32_pool32_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0497 : BasePool := (.node gPool3p32_pool32_part_0493
    gPool3p32_pool32_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0498 : BasePool := (.leaf ⟨((5809, 4538, 590), (-4310,
    5105,
    3170), (1538, -2834, 6655)), 4, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0499 : BasePool := (.leaf ⟨((-6305,
    -1210, -3670), (2378, 4321, -5510), (3046, -5878, -3295)), 4, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0500 : BasePool := (.node gPool3p32_pool32_part_0498
    gPool3p32_pool32_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0501 : BasePool := (.leaf ⟨((-5423, -4486, 2270), (986,
    -4223, -5990), (4930, -4090, 3695)), 4, 4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0502 : BasePool := (.leaf ⟨((3425, -5378, -3746), (-3950,
    1679, -6022), (5230, 4790, -2095)), 4, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0503 : BasePool := (.node gPool3p32_pool32_part_0501
    gPool3p32_pool32_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0504 : BasePool := (.node gPool3p32_pool32_part_0500
    gPool3p32_pool32_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0505 : BasePool := (.node gPool3p32_pool32_part_0497
    gPool3p32_pool32_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0506 : BasePool := (.node gPool3p32_pool32_part_0490
    gPool3p32_pool32_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0507 : BasePool := (.node gPool3p32_pool32_part_0475
    gPool3p32_pool32_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0508 : BasePool := (.node gPool3p32_pool32_part_0444
    gPool3p32_pool32_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0509 : BasePool := (.node gPool3p32_pool32_part_0381
    gPool3p32_pool32_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p32_pool32_part_0510 : BasePool := (.node gPool3p32_pool32_part_0254
    gPool3p32_pool32_part_0509)

/-- Generated certificate root. -/
noncomputable def pool32 : BasePool := gPool3p32_pool32_part_0510

theorem pool32_ok : poolValid 17 29 dirs17 dirs29 pool32 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
