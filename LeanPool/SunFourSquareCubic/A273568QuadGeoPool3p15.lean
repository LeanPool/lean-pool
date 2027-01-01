/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p15 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool15` for the quad geo pool3p15 case. -/
noncomputable abbrev gPool3p15_pool15_part_0000 : BasePool := (.leaf ⟨((4495, 5390, -2330), (3190,
    -4705, -4730), (-4930, 1870, -5185)), 3, 0, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0001 : BasePool := (.leaf ⟨((3745, 6170, -1610), (6370,
    -3535, 1270), (290, -2030, -7105)), 3, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0002 : BasePool := (.node gPool3p15_pool15_part_0000
    gPool3p15_pool15_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0003 : BasePool := (.leaf ⟨((4145, -3890, 4730),
    (-4390, 2095, 5570), (-4270, -5930, -1135)), 3, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0004 : BasePool := (.leaf ⟨((-1105, -2210, -6970),
    (-3290, -6145, 2470), (-6530, 3470, -65)), 3, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0005 : BasePool := (.node gPool3p15_pool15_part_0003
    gPool3p15_pool15_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0006 : BasePool := (.node gPool3p15_pool15_part_0002
    gPool3p15_pool15_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0007 : BasePool := (.leaf ⟨((-1105,
    6370, 3590), (-6970, -2015, 1430), (2210, -3170, 6305)), 3, 0, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0008 : BasePool := (.leaf ⟨((-7055, 170,
    2210), (2030, -2465, 6670), (890, 6970, 2305)), 4, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0009 : BasePool := (.node gPool3p15_pool15_part_0007
    gPool3p15_pool15_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0010 : BasePool := (.leaf ⟨((-5185, -170,
    -5270), (-5230, 1105, 5110), (670, 7310, -895)), 4, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0011 : BasePool := (.leaf ⟨((7105, -2050, 50),
    (-1450, -4895, 5350), (-1450, -5150, -5105)), 4, 0, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0012 : BasePool := (.node gPool3p15_pool15_part_0010
    gPool3p15_pool15_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0013 : BasePool := (.node gPool3p15_pool15_part_0009
    gPool3p15_pool15_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0014 : BasePool := (.node gPool3p15_pool15_part_0006
    gPool3p15_pool15_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0015 : BasePool := (.leaf ⟨((-6305, 1430, 3590), (3170,
    -2015, 6370), (2210, 6970, 1105)), 4, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0016 : BasePool := (.leaf ⟨((-6655, -2270, 2290), (1430,
    -6785, -2570), (2890, -1870, 6545)), 4, 0, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0017 : BasePool := (.node gPool3p15_pool15_part_0015
    gPool3p15_pool15_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0018 : BasePool := (.leaf ⟨((-1035, -180, -7320), (-2484,
    6963, 180), (6888, 2484, -1035)), 0, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0019 : BasePool := (.leaf ⟨((-6147, 4080, 504), (1104,
    765,
    7272), (3960, 6120, -1245)), 0, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0020 : BasePool := (.node gPool3p15_pool15_part_0018
    gPool3p15_pool15_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0021 : BasePool := (.node gPool3p15_pool15_part_0017
    gPool3p15_pool15_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0022 : BasePool := (.leaf ⟨((51, 6732, 3060), (5868,
    -1899,
    4080), (4500, 2400, -5355)), 0, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0023 : BasePool := (.leaf ⟨((-6645, 3060, -1080), (2484,
    3213, -6180), (-2088, -5916, -3915)), 0, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0024 : BasePool := (.node gPool3p15_pool15_part_0022
    gPool3p15_pool15_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0025 : BasePool := (.leaf ⟨((-435, -5220, -5220), (5796,
    2997, -3480), (4572, -4296, 3915)), 0, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0026 : BasePool := (.leaf ⟨((5355, 3060, 4080), (-1044,
    -5133, 5220), (4992, -4356, -3285)), 0, 4, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0027 : BasePool := (.node gPool3p15_pool15_part_0025
    gPool3p15_pool15_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0028 : BasePool := (.node gPool3p15_pool15_part_0024
    gPool3p15_pool15_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0029 : BasePool := (.node gPool3p15_pool15_part_0021
    gPool3p15_pool15_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0030 : BasePool := (.node gPool3p15_pool15_part_0014
    gPool3p15_pool15_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0031 : BasePool := (.leaf ⟨((-4053, -5796, -2160), (3780,
    -4365, 4620), (-4896, 1428,
    5355)), 0, 4, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0032 : BasePool := (.leaf ⟨((6147, 4104, -240), (-1800,
    3075, 6480), (3696, -5328, 3555)),
    0, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0033 : BasePool := (.node gPool3p15_pool15_part_0031
    gPool3p15_pool15_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0034 : BasePool := (.leaf ⟨((-4437, -2784, 5220), (-4080,
    6165, -180), (-4284, -2988,
    -5235)), 0, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0035 : BasePool := (.leaf ⟨((7293, 576, 1080), (0, -6525,
    3480), (1224, -3432, -6435)),
    0, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0036 : BasePool := (.node gPool3p15_pool15_part_0034
    gPool3p15_pool15_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0037 : BasePool := (.node gPool3p15_pool15_part_0033
    gPool3p15_pool15_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0038 : BasePool := (.leaf ⟨((-6915, 1584, -2088), (720,
    6813, 2784), (2520, 2400,
    -6525)), 0, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0039 : BasePool := (.leaf ⟨((-7245, -1476, 132), (-540,
    3243, 6624), (-1380, 6480, -3285)),
    0, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0040 : BasePool := (.node gPool3p15_pool15_part_0038
    gPool3p15_pool15_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0041 : BasePool := (.leaf ⟨((2325, -3564, 6048), (2700,
    -5427, -4236), (6480, 3540,
    -405)), 0, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0042 : BasePool := (.leaf ⟨((-3075, -6264, -2448),
    (-1800,
    -1827, 6936), (-6480, 3480,
    -765)), 0, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0043 : BasePool := (.node gPool3p15_pool15_part_0041
    gPool3p15_pool15_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0044 : BasePool := (.node gPool3p15_pool15_part_0040
    gPool3p15_pool15_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0045 : BasePool := (.node gPool3p15_pool15_part_0037
    gPool3p15_pool15_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0046 : BasePool := (.leaf ⟨((435, 6012, 4284), (-5220,
    3285,
    -4080),
    (-5220, -2784, 4437)), 0, 6, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0047 : BasePool := (.leaf ⟨((5355, -5040, -780), (0,
    -1131,
    7308), (-5100,
    -5292, -819)), 0, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0048 : BasePool := (.node gPool3p15_pool15_part_0046
    gPool3p15_pool15_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0049 : BasePool := (.leaf ⟨((5455, 4930, 790), (3130,
    -2465,
    -6230),
    (-3890, 4930, -3905)), 1, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0050 : BasePool := (.leaf ⟨((3745, 3970, 4990), (5270,
    -5185, 170), (3590,
    3470, -5455)), 1, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0051 : BasePool := (.node gPool3p15_pool15_part_0049
    gPool3p15_pool15_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0052 : BasePool := (.node gPool3p15_pool15_part_0048
    gPool3p15_pool15_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0053 : BasePool := (.leaf ⟨((-7265, 370, 1330), (1370,
    1055,
    7190),
    (170, 7310, -1105)), 1, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0054 : BasePool := (.leaf ⟨((-335, -6230, -3970), (2270,
    3695, -5990), (7030,
    -1490, 1745)), 2, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0055 : BasePool := (.node gPool3p15_pool15_part_0053
    gPool3p15_pool15_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0056 : BasePool := (.leaf ⟨((4495, -2330, 5390), (-4930,
    -5185, 1870),
    (3190, -4730, -4705)), 2, 0, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0057 : BasePool := (.leaf ⟨((2095, 170, 7090), (-6670,
    -2465, 2030), (2410,
    -6970, -545)), 3, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0058 : BasePool := (.node gPool3p15_pool15_part_0056
    gPool3p15_pool15_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0059 : BasePool := (.node gPool3p15_pool15_part_0055
    gPool3p15_pool15_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0060 : BasePool := (.node gPool3p15_pool15_part_0052
    gPool3p15_pool15_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0061 : BasePool := (.node gPool3p15_pool15_part_0045
    gPool3p15_pool15_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0062 : BasePool := (.node gPool3p15_pool15_part_0030
    gPool3p15_pool15_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0063 : BasePool := (.leaf ⟨((-1825, -4250,
    -5770), (6770, -2975, 50), (-2350, -5270, 4625)), 3, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0064 : BasePool := (.leaf ⟨((1855, 6650, 2650),
    (-7150, 1855, 350), (-350, -2650, 6895)), 3, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0065 : BasePool := (.node gPool3p15_pool15_part_0063
    gPool3p15_pool15_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0066 : BasePool := (.leaf ⟨((-1615, 1630,
    -7030), (-5270, 4655, 2290), (4930, 5510, 145)), 3, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0067 : BasePool := (.leaf ⟨((5185, -3970, -3470),
    (5270, 3745, 3590), (-170, -4990, 5455)), 3, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0068 : BasePool := (.node gPool3p15_pool15_part_0066
    gPool3p15_pool15_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0069 : BasePool := (.node gPool3p15_pool15_part_0065
    gPool3p15_pool15_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0070 : BasePool := (.leaf ⟨((4495, 5510,
    2030), (5710, -3505, -3130), (-1370, 3470, -6385)), 4, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0071 : BasePool := (.leaf ⟨((5859, 4512, 0),
    (4512, -5859, 0), (0, 0, -7395)), 0, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0072 : BasePool := (.node gPool3p15_pool15_part_0070
    gPool3p15_pool15_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0073 : BasePool := (.leaf ⟨((4149, 132, 6120), (4668,
    -4851, -3060), (3960, 5580, -2805)), 0, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0074 : BasePool := (.leaf ⟨((7011, -2352, 0), (-2352,
    -7011,
    0), (0, 0, -7395)), 0, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0075 : BasePool := (.node gPool3p15_pool15_part_0073
    gPool3p15_pool15_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0076 : BasePool := (.node gPool3p15_pool15_part_0072
    gPool3p15_pool15_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0077 : BasePool := (.node gPool3p15_pool15_part_0069
    gPool3p15_pool15_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0078 : BasePool := (.leaf ⟨((-5427, 3564, -3540),
    (-2700, 2325, 6480), (4236, 6048, -405)), 0, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0079 : BasePool := (.leaf ⟨((6453, -3096, 1860), (3240,
    6645, -180), (-1596, 972, 7155)), 0, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0080 : BasePool := (.node gPool3p15_pool15_part_0078
    gPool3p15_pool15_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0081 : BasePool := (.leaf ⟨((-3555, -240, -6480), (-3696,
    6147, 1800), (5328, 4104, -3075)), 0, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0082 : BasePool := (.leaf ⟨((4971, 5328, 1260), (5472,
    -4779,
    -1380), (-180, 1860, -7155)), 0, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0083 : BasePool := (.node gPool3p15_pool15_part_0081
    gPool3p15_pool15_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0084 : BasePool := (.node gPool3p15_pool15_part_0080
    gPool3p15_pool15_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0085 : BasePool := (.leaf ⟨((765, -3480, -6480),
    (-6936, 1827, -1800), (2448, 6264, -3075)), 0, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0086 : BasePool := (.leaf ⟨((-4437, 1584, -5700), (0,
    -7125, -1980), (-5916, -1188, 4275)), 0, 1, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0087 : BasePool := (.node gPool3p15_pool15_part_0085
    gPool3p15_pool15_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0088 : BasePool := (.leaf ⟨((-6579, 3060, 1428),
    (180, -2805, 6840), (3372, 6120, 2421)), 0, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0089 : BasePool := (.leaf ⟨((6315, -3780, 720), (-1692,
    -1485, 7044), (-3456, -6180, -2133)), 0, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0090 : BasePool := (.node gPool3p15_pool15_part_0088
    gPool3p15_pool15_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0091 : BasePool := (.node gPool3p15_pool15_part_0087
    gPool3p15_pool15_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0092 : BasePool := (.node gPool3p15_pool15_part_0084
    gPool3p15_pool15_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0093 : BasePool := (.node gPool3p15_pool15_part_0077
    gPool3p15_pool15_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0094 : BasePool := (.leaf ⟨((4437, 0, 5916), (-5616,
    -2325,
    4212), (1860, -7020, -1395)), 0, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0095 : BasePool := (.leaf ⟨((-7317,
    -240, 1044), (-1056, 405, -7308), (180, -7380, -435)), 0, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0096 : BasePool := (.node gPool3p15_pool15_part_0094
    gPool3p15_pool15_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0097 : BasePool := (.leaf ⟨((5397,
    -5040, 396), (-4896, -5355, -1428), (1260, 780, -7245)), 0, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0098 : BasePool := (.leaf ⟨((3915, 5220,
    -3480), (-4068, 5235, 3276), (4776, 180, 5643)), 0, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0099 : BasePool := (.node gPool3p15_pool15_part_0097
    gPool3p15_pool15_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0100 : BasePool := (.node gPool3p15_pool15_part_0096
    gPool3p15_pool15_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0101 : BasePool := (.leaf ⟨((5355, 780, 5040), (1428,
    -7245,
    -396), (4896, 1260, -5397)), 0, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0102 : BasePool := (.leaf ⟨((-6579, 2700, 2028), (3060,
    6645, 1080), (-1428, 1800, -7029)), 0, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0103 : BasePool := (.node gPool3p15_pool15_part_0101
    gPool3p15_pool15_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0104 : BasePool := (.leaf ⟨((-819, -780, -7308), (-5100,
    5355, 0), (5292, 5040, -1131)), 0, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0105 : BasePool := (.leaf ⟨((-5133,
    -4500, 2844), (-1044, 4725, 5592), (-5220, 3480, -3915)), 0, 3, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0106 : BasePool := (.node gPool3p15_pool15_part_0104
    gPool3p15_pool15_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0107 : BasePool := (.node gPool3p15_pool15_part_0103
    gPool3p15_pool15_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0108 : BasePool := (.node gPool3p15_pool15_part_0100
    gPool3p15_pool15_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0109 : BasePool := (.leaf ⟨((-6435, -1080, 3480), (2952,
    2595, 6264), (-2136, 6840, -1827)), 0, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0110 : BasePool := (.leaf ⟨((4149, -3960, 4668), (-6120,
    -2805, 3060), (132, -5580, -4851)), 0, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0111 : BasePool := (.node gPool3p15_pool15_part_0109
    gPool3p15_pool15_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0112 : BasePool := (.leaf ⟨((-3339, 3240, -5748), (-1800,
    -6645, -2700), (-6348, 180, 3789)), 0, 3, 11,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0113 : BasePool := (.leaf ⟨((2133, 6180, 3456), (7044,
    -1485, -1692), (-720, 3780, -6315)), 0, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0114 : BasePool := (.node gPool3p15_pool15_part_0112
    gPool3p15_pool15_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0115 : BasePool := (.node gPool3p15_pool15_part_0111
    gPool3p15_pool15_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0116 : BasePool := (.leaf ⟨((-6147, 1800, 3696), (-4104,
    -3075, -5328), (240, -6480, 3555)), 0, 3,
    15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0117 : BasePool := (.leaf ⟨((-6915, -720, 2520), (-2448,
    -765, -6936), (936, -7320, 477)), 0, 3, 15,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0118 : BasePool := (.node gPool3p15_pool15_part_0116
    gPool3p15_pool15_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0119 : BasePool := (.leaf ⟨((6525, -2520, -2400), (-2088,
    -6915, 1584), (-2784, -720, -6813)), 0, 3,
    15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0120 : BasePool := (.leaf ⟨((5397, -4896, 1260), (-5040,
    -5355, 780), (396, -1428, -7245)), 0, 4, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0121 : BasePool := (.node gPool3p15_pool15_part_0119
    gPool3p15_pool15_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0122 : BasePool := (.node gPool3p15_pool15_part_0118
    gPool3p15_pool15_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0123 : BasePool := (.node gPool3p15_pool15_part_0115
    gPool3p15_pool15_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0124 : BasePool := (.node gPool3p15_pool15_part_0108
    gPool3p15_pool15_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0125 : BasePool := (.node gPool3p15_pool15_part_0093
    gPool3p15_pool15_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0126 : BasePool := (.node gPool3p15_pool15_part_0062
    gPool3p15_pool15_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0127 : BasePool := (.leaf ⟨((6525, 0, 3480), (3456, 867,
    -6480), (-408, 7344, 765)), 0, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0128 : BasePool := (.leaf ⟨((6525, 0, -3480), (3456, 867,
    6480), (408,
    -7344, 765)), 0, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0129 : BasePool := (.node gPool3p15_pool15_part_0127
    gPool3p15_pool15_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0130 : BasePool := (.leaf ⟨((6165, 180, 4080), (-1836,
    -6477, 3060), (3648,
    -3564, -5355)), 0, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0131 : BasePool := (.leaf ⟨((-6477, 1836, 3060), (-180,
    6165, -4080), (-3564, -3648,
    -5355)), 0, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0132 : BasePool := (.node gPool3p15_pool15_part_0130
    gPool3p15_pool15_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0133 : BasePool := (.node gPool3p15_pool15_part_0129
    gPool3p15_pool15_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0134 : BasePool := (.leaf ⟨((-435, -5220, -5220), (-4284,
    4437, -4080),
    (6012, 2784, -3285)), 0, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0135 : BasePool := (.leaf ⟨((-5427, 4236, -2700), (-3540,
    -405, 6480), (3564,
    6048, 2325)), 0, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0136 : BasePool := (.node gPool3p15_pool15_part_0134
    gPool3p15_pool15_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0137 : BasePool := (.leaf ⟨((-6579, -1428, 3060), (2028,
    -7029, 1080), (2700,
    1800, 6645)), 0, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0138 : BasePool := (.leaf ⟨((-6963, 2484, -180), (180,
    1035,
    7320), (2484, 6888,
    -1035)), 0, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0139 : BasePool := (.node gPool3p15_pool15_part_0137
    gPool3p15_pool15_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0140 : BasePool := (.node gPool3p15_pool15_part_0136
    gPool3p15_pool15_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0141 : BasePool := (.node gPool3p15_pool15_part_0133
    gPool3p15_pool15_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0142 : BasePool := (.leaf ⟨((5931, -3708, -2400), (-1692,
    -5619,
    4500), (-4080, -3060, -5355)), 0, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0143 : BasePool := (.leaf ⟨((2763, 3816, 5700), (-6840,
    1995, 1980),
    (-516, -6012, 4275)), 0, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0144 : BasePool := (.node gPool3p15_pool15_part_0142
    gPool3p15_pool15_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0145 : BasePool := (.leaf ⟨((-5781, 4608, 180), (1008,
    981,
    7260),
    (4500, 5700, -1395)), 0, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0146 : BasePool := (.leaf ⟨((-765, -6480, -3480), (-7344,
    867, 0), (408,
    3456, -6525)), 0, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0147 : BasePool := (.node gPool3p15_pool15_part_0145
    gPool3p15_pool15_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0148 : BasePool := (.node gPool3p15_pool15_part_0144
    gPool3p15_pool15_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0149 : BasePool := (.leaf ⟨((6165, -3648, 1836), (4080,
    5355,
    -3060), (180, 3564, 6477)), 0, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0150 : BasePool := (.leaf ⟨((6645, -1080, 3060), (1800,
    7029, -1428),
    (-2700, 2028, 6579)), 0, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0151 : BasePool := (.node gPool3p15_pool15_part_0149
    gPool3p15_pool15_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0152 : BasePool := (.leaf ⟨((-6525, 3456, 408), (0, -867,
    7344),
    (3480, 6480, 765)), 0, 5, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0153 : BasePool := (.leaf ⟨((1245, 6120, 3960), (2520,
    -4131, 5592), (6840,
    408, -2781)), 0, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0154 : BasePool := (.node gPool3p15_pool15_part_0152
    gPool3p15_pool15_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0155 : BasePool := (.node gPool3p15_pool15_part_0151
    gPool3p15_pool15_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0156 : BasePool := (.node gPool3p15_pool15_part_0148
    gPool3p15_pool15_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0157 : BasePool := (.node gPool3p15_pool15_part_0141
    gPool3p15_pool15_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0158 : BasePool := (.leaf ⟨((1485, 6732, 2676),
    (5580, -2805, 3960), (4620, 1224, -5643)), 0, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0159 : BasePool := (.leaf ⟨((6435, 2136, -2952), (3480,
    -1827, 6264), (1080, -6840, -2595)), 0, 5, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0160 : BasePool := (.node gPool3p15_pool15_part_0158
    gPool3p15_pool15_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0161 : BasePool := (.leaf ⟨((-7155, 180, -1860),
    (-1260, 4971, 5328), (1380, 5472, -4779)), 0, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0162 : BasePool := (.leaf ⟨((6645, -180, -3240), (-2700,
    3789, -5748), (1800, 6348, 3339)), 0, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0163 : BasePool := (.node gPool3p15_pool15_part_0161
    gPool3p15_pool15_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0164 : BasePool := (.node gPool3p15_pool15_part_0160
    gPool3p15_pool15_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0165 : BasePool := (.leaf ⟨((2205, 7056, -192),
    (2160, -483, 7056), (6720, -2160, -2205)), 0, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0166 : BasePool := (.leaf ⟨((6165, -2304, -3372), (-720,
    5397, -5004), (4020, 4500, 4275)), 0, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0167 : BasePool := (.node gPool3p15_pool15_part_0165
    gPool3p15_pool15_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0168 : BasePool := (.leaf ⟨((1245, 6840, 2520), (3960,
    -2781, 5592), (6120, 408, -4131)), 0, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0169 : BasePool := (.leaf ⟨((435, 7308, 1044), (180,
    1035,
    -7320), (-7380, 456, -117)), 0, 5, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0170 : BasePool := (.node gPool3p15_pool15_part_0168
    gPool3p15_pool15_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0171 : BasePool := (.node gPool3p15_pool15_part_0167
    gPool3p15_pool15_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0172 : BasePool := (.node gPool3p15_pool15_part_0164
    gPool3p15_pool15_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0173 : BasePool := (.leaf ⟨((405, 3060,
    6720), (7380, 51, -468), (-240, 6732, -3051)), 0, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0174 : BasePool := (.leaf ⟨((-2205, -4080, -5760),
    (4080, -5661, 2448), (-5760, -2448, 3939)), 0, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0175 : BasePool := (.node gPool3p15_pool15_part_0173
    gPool3p15_pool15_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0176 : BasePool := (.leaf ⟨((-7155, 348, 1836),
    (-1380, 3915, -6120), (-1260, -6264, -3723)), 0, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0177 : BasePool := (.leaf ⟨((6165, 2988, -2784),
    (-180, 5235, 5220), (4080, -4284, 4437)), 0, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0178 : BasePool := (.node gPool3p15_pool15_part_0176
    gPool3p15_pool15_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0179 : BasePool := (.node gPool3p15_pool15_part_0175
    gPool3p15_pool15_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0180 : BasePool := (.leaf ⟨((-1395, -4500,
    -5700), (-180, -5781, 4608), (-7260, 1008, 981)), 0, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0181 : BasePool := (.leaf ⟨((5355, 4896, -1428),
    (2160, -4053, -5796), (-4620, 3780, -4365)), 0, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0182 : BasePool := (.node gPool3p15_pool15_part_0180
    gPool3p15_pool15_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0183 : BasePool := (.leaf ⟨((-7245, -132,
    1476), (-1380, 3285, -6480), (-540, -6624, -3243)), 0, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0184 : BasePool := (.leaf ⟨((7155, -1596,
    -972), (1860, 6453, 3096), (180, -3240, 6645)), 0, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0185 : BasePool := (.node gPool3p15_pool15_part_0183
    gPool3p15_pool15_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0186 : BasePool := (.node gPool3p15_pool15_part_0182
    gPool3p15_pool15_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0187 : BasePool := (.node gPool3p15_pool15_part_0179
    gPool3p15_pool15_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0188 : BasePool := (.node gPool3p15_pool15_part_0172
    gPool3p15_pool15_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0189 : BasePool := (.node gPool3p15_pool15_part_0157
    gPool3p15_pool15_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0190 : BasePool := (.leaf ⟨((1245, 7272, 504), (6120,
    -765,
    -4080), (-3960, 1104, -6147)), 0, 6,
    14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0191 : BasePool := (.leaf ⟨((-2325, -5616, -4212), (0,
    4437,
    -5916), (7020, -1860, -1395)), 0, 6, 15,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0192 : BasePool := (.node gPool3p15_pool15_part_0190
    gPool3p15_pool15_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0193 : BasePool := (.leaf ⟨((-5355, -2400, 4500), (-4080,
    -1899, -5868), (3060, -6732, 51)), 0, 6,
    17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0194 : BasePool := (.leaf ⟨((765, 5424, 4968), (-4080,
    -3843, 4824), (6120, -3240, 2595)), 0, 6, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0195 : BasePool := (.node gPool3p15_pool15_part_0193
    gPool3p15_pool15_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0196 : BasePool := (.node gPool3p15_pool15_part_0192
    gPool3p15_pool15_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0197 : BasePool := (.leaf ⟨((-7055, 2210, -170), (890,
    2305,
    -6970), (-2030, -6670, -2465)),
    3, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0198 : BasePool := (.leaf ⟨((-4655, -2290, -5270), (5510,
    145, -4930), (1630, -7030, 1615)), 3, 0,
    1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0199 : BasePool := (.node gPool3p15_pool15_part_0197
    gPool3p15_pool15_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0200 : BasePool := (.leaf ⟨((7055, -1190, -1870), (2210,
    4255, 5630), (170, -5930, 4415)), 3, 0,
    18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0201 : BasePool := (.leaf ⟨((-1827, -6936, 1800), (-3480,
    -765, -6480), (6264, -2448, -3075)), 0, 1, 2,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0202 : BasePool := (.node gPool3p15_pool15_part_0200
    gPool3p15_pool15_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0203 : BasePool := (.node gPool3p15_pool15_part_0199
    gPool3p15_pool15_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0204 : BasePool := (.node gPool3p15_pool15_part_0196
    gPool3p15_pool15_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0205 : BasePool := (.leaf ⟨((-5133, -2844, -4500),
    (-5220,
    3915, 3480), (1044, 5592,
    -4725)), 0, 1, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0206 : BasePool := (.leaf ⟨((-6147, -3696, 1800), (-240,
    3555, 6480), (-4104, 5328,
    -3075)), 0, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0207 : BasePool := (.node gPool3p15_pool15_part_0205
    gPool3p15_pool15_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0208 : BasePool := (.leaf ⟨((-2805, 3960, -5580), (1224,
    -5643, -4620), (-6732,
    -2676, 1485)), 0, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0209 : BasePool := (.leaf ⟨((-5427, -2700, -4236), (3564,
    2325, -6048), (3540,
    -6480, -405)), 0, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0210 : BasePool := (.node gPool3p15_pool15_part_0208
    gPool3p15_pool15_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0211 : BasePool := (.node gPool3p15_pool15_part_0207
    gPool3p15_pool15_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0212 : BasePool := (.leaf ⟨((4365, -3780, 4620), (-252,
    -5835,
    -4536), (5964, 2520, -3573)), 0, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0213 : BasePool := (.leaf ⟨((-5781, -180, -4608), (-4500,
    -1395,
    5700), (-1008, 7260, 981)), 0, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0214 : BasePool := (.node gPool3p15_pool15_part_0212
    gPool3p15_pool15_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0215 : BasePool := (.leaf ⟨((7029, 1080, -2028), (-1800,
    6645,
    -2700), (1428, 3060, 6579)), 0, 2, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0216 : BasePool := (.leaf ⟨((-4131, 3240, -5208), (-6120,
    -2595,
    3240), (-408, 6120, 4131)), 0, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0217 : BasePool := (.node gPool3p15_pool15_part_0215
    gPool3p15_pool15_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0218 : BasePool := (.node gPool3p15_pool15_part_0214
    gPool3p15_pool15_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0219 : BasePool := (.node gPool3p15_pool15_part_0211
    gPool3p15_pool15_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0220 : BasePool := (.node gPool3p15_pool15_part_0204
    gPool3p15_pool15_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0221 : BasePool := (.leaf ⟨((3213,
    6660, 84), (4284, -1995, -5688), (-5100, 2520, -4725)), 0, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0222 : BasePool := (.leaf ⟨((-2805, -180,
    -6840), (6732, -1395, -2724), (-1224, -7260, 693)), 0, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0223 : BasePool := (.node gPool3p15_pool15_part_0221
    gPool3p15_pool15_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0224 : BasePool := (.leaf ⟨((5619,
    -3060, 3708), (-4500, -5355, 2400), (1692, -4080, -5931)), 0, 3, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0225 : BasePool := (.leaf ⟨((6525,
    -3480, 0), (3432, 6435, 1224), (-576, -1080, 7293)), 0, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0226 : BasePool := (.node gPool3p15_pool15_part_0224
    gPool3p15_pool15_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0227 : BasePool := (.node gPool3p15_pool15_part_0223
    gPool3p15_pool15_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0228 : BasePool := (.leaf ⟨((-1827, -3480, -6264),
    (-6936,
    -765, 2448), (-1800, 6480, -3075)), 0, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0229 : BasePool := (.leaf ⟨((-4437, 4080, -4284), (2784,
    6165, 2988), (5220, 180, -5235)), 0, 3, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0230 : BasePool := (.node gPool3p15_pool15_part_0228
    gPool3p15_pool15_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0231 : BasePool := (.leaf ⟨((4365, -4620, 3780), (1428,
    5355, 4896), (-5796, -2160, 4053)), 0, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0232 : BasePool := (.leaf ⟨((-4437, -5700, -1584),
    (-5916,
    4275, 1188), (0, 1980, -7125)), 0, 3, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0233 : BasePool := (.node gPool3p15_pool15_part_0231
    gPool3p15_pool15_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0234 : BasePool := (.node gPool3p15_pool15_part_0230
    gPool3p15_pool15_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0235 : BasePool := (.node gPool3p15_pool15_part_0227
    gPool3p15_pool15_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0236 : BasePool := (.leaf ⟨((2325, 0, 7020), (5616, 4437,
    -1860), (-4212, 5916, 1395)), 0, 4, 2,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0237 : BasePool := (.leaf ⟨((5397, 5004, -720), (4500,
    -4275, 4020), (2304, -3372, -6165)), 0, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0238 : BasePool := (.node gPool3p15_pool15_part_0236
    gPool3p15_pool15_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0239 : BasePool := (.leaf ⟨((4941, -2988, 4620), (4212,
    -1941, -5760), (3540, 6480, 405)), 0, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0240 : BasePool := (.leaf ⟨((-1485, -4620, -5580),
    (-2676,
    5643, -3960), (6732, 1224, -2805)), 0, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0241 : BasePool := (.node gPool3p15_pool15_part_0239
    gPool3p15_pool15_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0242 : BasePool := (.node gPool3p15_pool15_part_0238
    gPool3p15_pool15_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0243 : BasePool := (.leaf ⟨((-1245, -6840, -2520),
    (-6984,
    387, 2400), (-2088, 2784, -6525)), 0, 4,
    9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0244 : BasePool := (.leaf ⟨((6915, -720, -2520), (-1584,
    -6813, -2400), (-2088, 2784, -6525)), 0, 4, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0245 : BasePool := (.node gPool3p15_pool15_part_0243
    gPool3p15_pool15_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0246 : BasePool := (.leaf ⟨((-6963, 2484, 180), (180,
    1035,
    -7320), (-2484, -6888, -1035)), 0, 4,
    10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0247 : BasePool := (.leaf ⟨((-3915, -5916, -2088),
    (-6180,
    3213, 2484), (-1080, 3060, -6645)), 0, 5, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0248 : BasePool := (.node gPool3p15_pool15_part_0246
    gPool3p15_pool15_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0249 : BasePool := (.node gPool3p15_pool15_part_0245
    gPool3p15_pool15_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0250 : BasePool := (.node gPool3p15_pool15_part_0242
    gPool3p15_pool15_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0251 : BasePool := (.node gPool3p15_pool15_part_0235
    gPool3p15_pool15_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0252 : BasePool := (.node gPool3p15_pool15_part_0220
    gPool3p15_pool15_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0253 : BasePool := (.node gPool3p15_pool15_part_0189
    gPool3p15_pool15_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0254 : BasePool := (.node gPool3p15_pool15_part_0126
    gPool3p15_pool15_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0255 : BasePool := (.leaf ⟨((405, 6720, 3060), (240,
    3051, -6732), (-7380, 468, -51)), 0, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0256 : BasePool := (.leaf ⟨((-6525, 576, -3432), (0,
    7293,
    1224),
    (3480, 1080, -6435)), 0, 5, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0257 : BasePool := (.node gPool3p15_pool15_part_0255
    gPool3p15_pool15_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0258 : BasePool := (.leaf ⟨((-7245, -132, -1476), (-1380,
    3285,
    6480), (540, 6624, -3243)), 0, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0259 : BasePool := (.leaf ⟨((-4365, -1428, -5796),
    (-4620,
    5355,
    2160), (3780, 4896, -4053)), 0, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0260 : BasePool := (.node gPool3p15_pool15_part_0258
    gPool3p15_pool15_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0261 : BasePool := (.node gPool3p15_pool15_part_0257
    gPool3p15_pool15_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0262 : BasePool := (.leaf ⟨((2805, 3060, 6120), (-180,
    -6579, 3372), (6840, -1428, -2421)), 0, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0263 : BasePool := (.leaf ⟨((-5355, -4080, -3060), (2400,
    1899, -6732), (4500, -5868, -51)), 0, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0264 : BasePool := (.node gPool3p15_pool15_part_0262
    gPool3p15_pool15_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0265 : BasePool := (.leaf ⟨((3555, 5328, 3696), (6480,
    -3075, -1800), (240, 4104, -6147)), 0, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0266 : BasePool := (.leaf ⟨((4275, 516, 6012), (-5700,
    2763,
    3816), (-1980, -6840, 1995)), 0, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0267 : BasePool := (.node gPool3p15_pool15_part_0265
    gPool3p15_pool15_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0268 : BasePool := (.node gPool3p15_pool15_part_0264
    gPool3p15_pool15_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0269 : BasePool := (.node gPool3p15_pool15_part_0261
    gPool3p15_pool15_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0270 : BasePool := (.leaf ⟨((-1995, -6660,
    -2520), (6660, -819, -3108), (2520, -3108, 6219)), 0, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0271 : BasePool := (.leaf ⟨((6645, 2700, -1800),
    (-180, -3789, -6348), (-3240, 5748, -3339)), 0, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0272 : BasePool := (.node gPool3p15_pool15_part_0270
    gPool3p15_pool15_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0273 : BasePool := (.leaf ⟨((-405, -3540,
    -6480), (4620, 4941, -2988), (5760, -4212, 1941)), 0, 6, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0274 : BasePool := (.leaf ⟨((3915, -2568,
    5724), (-3480, 4725, 4500), (-5220, -5076, 1293)), 0, 6, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0275 : BasePool := (.node gPool3p15_pool15_part_0273
    gPool3p15_pool15_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0276 : BasePool := (.node gPool3p15_pool15_part_0272
    gPool3p15_pool15_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0277 : BasePool := (.leaf ⟨((435, 1044, 7308), (-180,
    -7317,
    1056), (7380, -240, -405)), 0, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0278 : BasePool := (.leaf ⟨((6165,
    -3156, -2592), (4020, 5517, 2844), (720, -3780, 6315)), 0, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0279 : BasePool := (.node gPool3p15_pool15_part_0277
    gPool3p15_pool15_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0280 : BasePool := (.leaf ⟨((-5355, -4500, 2400), (-3060,
    5619, 3708), (-4080, 1692, -5931)), 0, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0281 : BasePool := (.leaf ⟨((-3453, -2304, -6120), (5760,
    2205, -4080), (3096, -6672, 765)), 0, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0282 : BasePool := (.node gPool3p15_pool15_part_0280
    gPool3p15_pool15_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0283 : BasePool := (.node gPool3p15_pool15_part_0279
    gPool3p15_pool15_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0284 : BasePool := (.node gPool3p15_pool15_part_0276
    gPool3p15_pool15_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0285 : BasePool := (.node gPool3p15_pool15_part_0269
    gPool3p15_pool15_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0286 : BasePool := (.leaf ⟨((4941, -4212, 3540), (-2988,
    1941, 6480), (-4620, -5760, -405)),
    0, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0287 : BasePool := (.leaf ⟨((-3123, -4020, -5364), (5964,
    1035, -4248), (3060, -6120, 2805)), 0, 2,
    6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0288 : BasePool := (.node gPool3p15_pool15_part_0286
    gPool3p15_pool15_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0289 : BasePool := (.leaf ⟨((4587, 5580, -1584), (684,
    1485,
    7212), (5760, -4620, 405)), 0, 2, 9,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0290 : BasePool := (.leaf ⟨((-3555, -6480, -240), (5328,
    -3075, 4104), (-3696, 1800, 6147)), 0, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0291 : BasePool := (.node gPool3p15_pool15_part_0289
    gPool3p15_pool15_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0292 : BasePool := (.node gPool3p15_pool15_part_0288
    gPool3p15_pool15_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0293 : BasePool := (.leaf ⟨((3051, 240, 6732), (6720,
    405,
    -3060), (-468, 7380, -51)), 0, 3, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0294 : BasePool := (.leaf ⟨((-5781, -4500, 1008), (180,
    1395, 7260), (-4608, 5700, -981)), 0, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0295 : BasePool := (.node gPool3p15_pool15_part_0293
    gPool3p15_pool15_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0296 : BasePool := (.leaf ⟨((-5781, 4500, 1008), (-180,
    1395, -7260), (-4608, -5700, -981)), 0, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0297 : BasePool := (.leaf ⟨((-5517, 4020, -2844), (-3156,
    -6165, -2592), (-3780, -720, 6315)), 0, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0298 : BasePool := (.node gPool3p15_pool15_part_0296
    gPool3p15_pool15_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0299 : BasePool := (.node gPool3p15_pool15_part_0295
    gPool3p15_pool15_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0300 : BasePool := (.node gPool3p15_pool15_part_0292
    gPool3p15_pool15_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0301 : BasePool := (.leaf ⟨((-3339, -1800, -6348),
    (-3240,
    6645, -180), (5748, 2700,
    -3789)), 0, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0302 : BasePool := (.leaf ⟨((-6219, 2520, -3108), (2520,
    -1995, -6660), (-3108, -6660,
    819)), 0, 3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0303 : BasePool := (.node gPool3p15_pool15_part_0301
    gPool3p15_pool15_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0304 : BasePool := (.leaf ⟨((6453, 1596, -3240), (1860,
    -7155, 180), (-3096, -972,
    -6645)), 0, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0305 : BasePool := (.leaf ⟨((-2595, -6120, 3240), (3240,
    -4131, -5208), (6120, -408,
    4131)), 0, 5, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0306 : BasePool := (.node gPool3p15_pool15_part_0304
    gPool3p15_pool15_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0307 : BasePool := (.node gPool3p15_pool15_part_0303
    gPool3p15_pool15_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0308 : BasePool := (.leaf ⟨((-2205, -5760, -4080), (5760,
    -3939, 2448),
    (-4080, -2448, 5661)), 0, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0309 : BasePool := (.leaf ⟨((6165, -2784, 2988), (-4080,
    -4437, 4284), (180,
    -5220, -5235)), 0, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0310 : BasePool := (.node gPool3p15_pool15_part_0308
    gPool3p15_pool15_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0311 : BasePool := (.leaf ⟨((6435, -2952, 2136), (-1080,
    2595, 6840),
    (-3480, -6264, 1827)), 0, 6, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0312 : BasePool := (.leaf ⟨((-2595, 1080, -6840), (6840,
    1539, -2352),
    (1080, -7152, -1539)), 0, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0313 : BasePool := (.node gPool3p15_pool15_part_0311
    gPool3p15_pool15_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0314 : BasePool := (.node gPool3p15_pool15_part_0310
    gPool3p15_pool15_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0315 : BasePool := (.node gPool3p15_pool15_part_0307
    gPool3p15_pool15_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0316 : BasePool := (.node gPool3p15_pool15_part_0300
    gPool3p15_pool15_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0317 : BasePool := (.node gPool3p15_pool15_part_0285
    gPool3p15_pool15_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0318 : BasePool := (.leaf ⟨((6165,
    2592, -3156), (720, -6315, -3780), (-4020, 2844, -5517)), 0, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0319 : BasePool := (.leaf ⟨((-5455,
    -790, -4930), (-4838, 2641, 4930), (1234, 6862, -2465)), 1, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0320 : BasePool := (.node gPool3p15_pool15_part_0318
    gPool3p15_pool15_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0321 : BasePool := (.leaf ⟨((-6001,
    -4318, 170), (-1310, 2095, 6970), (-4118, 5626, -2465)), 1, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0322 : BasePool := (.leaf ⟨((3857, 6026,
    -1870), (5974, -4193, -1190), (-2030, -890, -7055)), 1, 1, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0323 : BasePool := (.node gPool3p15_pool15_part_0321
    gPool3p15_pool15_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0324 : BasePool := (.node gPool3p15_pool15_part_0320
    gPool3p15_pool15_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0325 : BasePool := (.leaf ⟨((3247, -4454, 4930), (2746,
    -4097, -5510), (6050, 4250, -145)), 1, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0326 : BasePool := (.leaf ⟨((5455,
    4990, -170), (-622, 929, 7310), (4954, -5378, 1105)), 1, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0327 : BasePool := (.node gPool3p15_pool15_part_0325
    gPool3p15_pool15_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0328 : BasePool := (.leaf ⟨((-4321,
    3422, -4930), (5630, 4415, -1870), (2078, -4846, -5185)), 1, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0329 : BasePool := (.leaf ⟨((-5263,
    -4234, -3010), (-2234, 5713, -4130), (4690, -2030, -5345)), 1, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0330 : BasePool := (.node gPool3p15_pool15_part_0328
    gPool3p15_pool15_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0331 : BasePool := (.node gPool3p15_pool15_part_0327
    gPool3p15_pool15_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0332 : BasePool := (.node gPool3p15_pool15_part_0324
    gPool3p15_pool15_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0333 : BasePool := (.leaf ⟨((2737, 6766, -1190), (-3634,
    2513, 5930), (5830, -1610, 4255)), 1, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0334 : BasePool := (.leaf ⟨((1247, 5546, 4730), (-6554,
    -1247, 3190), (3190, -4730, 4705)), 1, 1, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0335 : BasePool := (.node gPool3p15_pool15_part_0333
    gPool3p15_pool15_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0336 : BasePool := (.leaf ⟨((5857, 4426, -890), (-2074,
    1343, -6970), (-4010, 5770, 2305)), 1, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0337 : BasePool := (.leaf ⟨((-6593, 2926, 1630), (-3074,
    -3857, -5510), (-1330, -5590, 4655)), 1, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0338 : BasePool := (.node gPool3p15_pool15_part_0336
    gPool3p15_pool15_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0339 : BasePool := (.node gPool3p15_pool15_part_0335
    gPool3p15_pool15_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0340 : BasePool := (.leaf ⟨((2209, -3038, 6370), (-6370,
    2015, 3170), (-3038, -6434, -2015)), 1, 1, 6,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0341 : BasePool := (.leaf ⟨((-7135, -1930, 230), (-698,
    3361, 6550), (-1814, 6298, -3425)), 1, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0342 : BasePool := (.node gPool3p15_pool15_part_0340
    gPool3p15_pool15_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0343 : BasePool := (.leaf ⟨((2239, 502, 7030), (-6550,
    -2575, 2270), (2602, -6914, -335)), 1, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0344 : BasePool := (.leaf ⟨((-3745, 290, -6370), (5902,
    -2639, -3590), (-2414, -6902, 1105)), 1, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0345 : BasePool := (.node gPool3p15_pool15_part_0343
    gPool3p15_pool15_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0346 : BasePool := (.node gPool3p15_pool15_part_0342
    gPool3p15_pool15_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0347 : BasePool := (.node gPool3p15_pool15_part_0339
    gPool3p15_pool15_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0348 : BasePool := (.node gPool3p15_pool15_part_0332
    gPool3p15_pool15_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0349 : BasePool := (.leaf ⟨((-673, 4886, 5510), (6986,
    -1327, 2030), (2330, 5390,
    -4495)), 1, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0350 : BasePool := (.leaf ⟨((-1519, -5242, -4990), (1670,
    -5215, 4970), (-7042, -106,
    2255)), 1, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0351 : BasePool := (.node gPool3p15_pool15_part_0349
    gPool3p15_pool15_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0352 : BasePool := (.leaf ⟨((6385, -1370, -3470), (-3722,
    -1871, -6110), (254,
    7022, -2305)), 1, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0353 : BasePool := (.leaf ⟨((1615, 1870, 6970), (-6862,
    2609, 890), (-2234, -6662,
    2305)), 1, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0354 : BasePool := (.node gPool3p15_pool15_part_0352
    gPool3p15_pool15_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0355 : BasePool := (.node gPool3p15_pool15_part_0351
    gPool3p15_pool15_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0356 : BasePool := (.leaf ⟨((4031, -2842, 5510), (-2570,
    5215, 4570),
    (-5642, -4406, 1855)), 1, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0357 : BasePool := (.leaf ⟨((4495, 5710, -1370), (-1682,
    -401, -7190),
    (-5626, 4682, 1055)), 1, 1, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0358 : BasePool := (.node gPool3p15_pool15_part_0356
    gPool3p15_pool15_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0359 : BasePool := (.leaf ⟨((4031, -2842, 5510), (5510,
    4655,
    -1630), (-2842, 4994, 4655)), 1, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0360 : BasePool := (.leaf ⟨((-2975, -6650, 1270), (-2822,
    2479,
    6370), (-6154, 2078, -3535)), 1, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0361 : BasePool := (.node gPool3p15_pool15_part_0359
    gPool3p15_pool15_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0362 : BasePool := (.node gPool3p15_pool15_part_0358
    gPool3p15_pool15_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0363 : BasePool := (.node gPool3p15_pool15_part_0355
    gPool3p15_pool15_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0364 : BasePool := (.leaf ⟨((-5185, 3470,
    -3970), (-4318, 401, 5990), (3026, 6518, 1745)), 1, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0365 : BasePool := (.leaf ⟨((833, 4994, 5390),
    (7106, 833, -1870), (-1870, 5390, -4705)), 1, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0366 : BasePool := (.node gPool3p15_pool15_part_0364
    gPool3p15_pool15_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0367 : BasePool := (.leaf ⟨((3409, 70, 6562),
    (-3338, 6385, 1666), (-5650, -3730, 2975)), 1, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0368 : BasePool := (.leaf ⟨((-4913, -5270, 1666),
    (-3430, 4655, 4610), (-4334, 2290, -5537)), 1, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0369 : BasePool := (.node gPool3p15_pool15_part_0367
    gPool3p15_pool15_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0370 : BasePool := (.node gPool3p15_pool15_part_0366
    gPool3p15_pool15_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0371 : BasePool := (.leaf ⟨((3409,
    5650, -3338), (-6562, 2975, -1666), (70, 3730, 6385)), 1, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0372 : BasePool := (.leaf ⟨((5857, -890,
    4426), (4010, -2305, -5770), (2074, 6970, -1343)), 1, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0373 : BasePool := (.node gPool3p15_pool15_part_0371
    gPool3p15_pool15_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0374 : BasePool := (.leaf ⟨((6769, 2650,
    -1358), (1142, -5425, -4894), (-2750, 4270, -5375)), 1, 2, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0375 : BasePool := (.leaf ⟨((5329, 4990,
    -1178), (-5122, 5105, -1546), (-230, 1930, 7135)), 1, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0376 : BasePool := (.node gPool3p15_pool15_part_0374
    gPool3p15_pool15_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0377 : BasePool := (.node gPool3p15_pool15_part_0373
    gPool3p15_pool15_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0378 : BasePool := (.node gPool3p15_pool15_part_0370
    gPool3p15_pool15_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0379 : BasePool := (.node gPool3p15_pool15_part_0363
    gPool3p15_pool15_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0380 : BasePool := (.node gPool3p15_pool15_part_0348
    gPool3p15_pool15_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0381 : BasePool := (.node gPool3p15_pool15_part_0317
    gPool3p15_pool15_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0382 : BasePool := (.leaf ⟨((-4367, 3670, -4706), (-1430,
    -6305, -3590), (-5794, -1210,
    4433)), 1, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0383 : BasePool := (.leaf ⟨((-2239, -6550, -2602), (502,
    2575, -6914), (7030, -2270,
    -335)), 1, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0384 : BasePool := (.node gPool3p15_pool15_part_0382
    gPool3p15_pool15_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0385 : BasePool := (.leaf ⟨((4831, 5410, -1442), (-3058,
    4145, 5306), (4690,
    -2870, 4945)), 1, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0386 : BasePool := (.leaf ⟨((4591, 3730, 4438), (-2738,
    6385, -2534), (-5110, -70,
    5345)), 1, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0387 : BasePool := (.node gPool3p15_pool15_part_0385
    gPool3p15_pool15_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0388 : BasePool := (.node gPool3p15_pool15_part_0384
    gPool3p15_pool15_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0389 : BasePool := (.leaf ⟨((3841, -1010, 6238), (3662,
    6305, -1234),
    (-5150, 3730, 3775)), 1, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0390 : BasePool := (.leaf ⟨((-2975, -6770, -50), (6766,
    -2975, 238), (-238,
    50, 7391)), 1, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0391 : BasePool := (.node gPool3p15_pool15_part_0389
    gPool3p15_pool15_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0392 : BasePool := (.leaf ⟨((-7055, 1870, -1190), (1666,
    1855, -6962), (-1462,
    -6910, -2191)), 1, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0393 : BasePool := (.leaf ⟨((-1343, -6890, 2326), (6970,
    -545, 2410), (-2074,
    2630, 6593)), 1, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0394 : BasePool := (.node gPool3p15_pool15_part_0392
    gPool3p15_pool15_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0395 : BasePool := (.node gPool3p15_pool15_part_0391
    gPool3p15_pool15_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0396 : BasePool := (.node gPool3p15_pool15_part_0388
    gPool3p15_pool15_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0397 : BasePool := (.leaf ⟨((-4223, -5990, -986), (4090,
    -3695, 4930), (-4486, 2270, 5423)), 1, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0398 : BasePool := (.leaf ⟨((6607, -1370, -3026), (3190,
    4495,
    4930), (926, -5710, 4607)), 1, 3, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0399 : BasePool := (.node gPool3p15_pool15_part_0397
    gPool3p15_pool15_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0400 : BasePool := (.leaf ⟨((5345, 4970, 1190), (-4886,
    4465,
    3298), (1498, -3170, 6511)), 1, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0401 : BasePool := (.leaf ⟨((-3103, 3470, -5746), (6670,
    2305, -2210),
    (754, -6110, -4097)), 1, 3, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0402 : BasePool := (.node gPool3p15_pool15_part_0400
    gPool3p15_pool15_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0403 : BasePool := (.node gPool3p15_pool15_part_0399
    gPool3p15_pool15_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0404 : BasePool := (.leaf ⟨((-4097, -4250, -4454), (5510,
    -145, -4930), (2746, -6050, 3247)), 1, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0405 : BasePool := (.leaf ⟨((3905, 6230, -790), (-154,
    1025,
    7322), (6278, -3850, 671)), 1, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0406 : BasePool := (.node gPool3p15_pool15_part_0404
    gPool3p15_pool15_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0407 : BasePool := (.leaf ⟨((-545, -2630, -6890), (7366,
    145,
    -638), (362, -6910, 2609)), 1, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0408 : BasePool := (.leaf ⟨((4433, 3590, 4706), (-1210,
    6305, -3670),
    (-5794, 1430, 4367)), 1, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0409 : BasePool := (.node gPool3p15_pool15_part_0407
    gPool3p15_pool15_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0410 : BasePool := (.node gPool3p15_pool15_part_0406
    gPool3p15_pool15_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0411 : BasePool := (.node gPool3p15_pool15_part_0403
    gPool3p15_pool15_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0412 : BasePool := (.node gPool3p15_pool15_part_0396
    gPool3p15_pool15_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0413 : BasePool := (.leaf ⟨((-5759, -2570,
    3862), (2938, -6785, -134), (3590, 1430, 6305)), 1, 3, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0414 : BasePool := (.leaf ⟨((-6671, -290, 3178),
    (622, 7105, 1954), (-3130, 2030, -6385)), 1, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0415 : BasePool := (.node gPool3p15_pool15_part_0413
    gPool3p15_pool15_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0416 : BasePool := (.leaf ⟨((1871, 1370, 7022),
    (3722, -6385, 254), (6110, 3470, -2305)), 1, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0417 : BasePool := (.leaf ⟨((7183, -1610, 706), (-1450,
    -7105, -1450), (994, 1270, -7217)), 1, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0418 : BasePool := (.node gPool3p15_pool15_part_0416
    gPool3p15_pool15_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0419 : BasePool := (.node gPool3p15_pool15_part_0415
    gPool3p15_pool15_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0420 : BasePool := (.leaf ⟨((-5887, 290, 4466),
    (-1870, 6545, -2890), (-4066, -3430, -5137)), 1, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0421 : BasePool := (.leaf ⟨((2735, 5930, 3470),
    (-6854, 2095, 1822), (478, -3890, 6271)), 1, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0422 : BasePool := (.node gPool3p15_pool15_part_0420
    gPool3p15_pool15_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0423 : BasePool := (.leaf ⟨((6239, -1870, -3502),
    (-398, -6785, 2914), (-3950, -2270, -5825)), 1, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0424 : BasePool := (.leaf ⟨((2353, -950, 6946),
    (-6970, -1105, 2210), (754, -7250, -1247)), 1, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0425 : BasePool := (.node gPool3p15_pool15_part_0423
    gPool3p15_pool15_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0426 : BasePool := (.node gPool3p15_pool15_part_0422
    gPool3p15_pool15_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0427 : BasePool := (.node gPool3p15_pool15_part_0419
    gPool3p15_pool15_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0428 : BasePool := (.leaf ⟨((-4319, -1310, -5858),
    (-2642,
    6895, 406), (5390, 2330, -4495)), 1, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0429 : BasePool := (.leaf ⟨((-4097, -4250, -4454),
    (-5350,
    5105, 50), (3046, 3250, -5903)), 1, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0430 : BasePool := (.node gPool3p15_pool15_part_0428
    gPool3p15_pool15_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0431 : BasePool := (.leaf ⟨((-7247, 1450, -254), (230,
    -145,
    -7390), (-1454, -7250, 97)), 1, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0432 : BasePool := (.leaf ⟨((-1441, -2350, -6862),
    (-6862,
    -1825, 2066), (-2350, 6770, -1825)), 1, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0433 : BasePool := (.node gPool3p15_pool15_part_0431
    gPool3p15_pool15_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0434 : BasePool := (.node gPool3p15_pool15_part_0430
    gPool3p15_pool15_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0435 : BasePool := (.leaf ⟨((6463, -3590, 166), (3130,
    5455,
    -3890), (1766, 3470, 6287)), 1, 3, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0436 : BasePool := (.leaf ⟨((-559, 1850, -7138), (4762,
    -5375, -1766), (-5630, -4730, -785)), 1, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0437 : BasePool := (.node gPool3p15_pool15_part_0435
    gPool3p15_pool15_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0438 : BasePool := (.leaf ⟨((799, -7310, -782), (3218,
    1055,
    -6574), (6610, 370, 3295)), 1, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0439 : BasePool := (.leaf ⟨((-5185, -5230, -670), (4114,
    -3425, -5102), (3298, -3950, 5311)), 1, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0440 : BasePool := (.node gPool3p15_pool15_part_0438
    gPool3p15_pool15_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0441 : BasePool := (.node gPool3p15_pool15_part_0437
    gPool3p15_pool15_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0442 : BasePool := (.node gPool3p15_pool15_part_0434
    gPool3p15_pool15_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0443 : BasePool := (.node gPool3p15_pool15_part_0427
    gPool3p15_pool15_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0444 : BasePool := (.node gPool3p15_pool15_part_0412
    gPool3p15_pool15_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0445 : BasePool := (.leaf ⟨((-2737, -5830, -3634), (1190,
    -4255, 5930),
    (-6766, 1610, 2513)), 1, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0446 : BasePool := (.leaf ⟨((-6239, -3950, -398), (3502,
    -5825, 2914),
    (-1870, 2270, 6785)), 1, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0447 : BasePool := (.node gPool3p15_pool15_part_0445
    gPool3p15_pool15_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0448 : BasePool := (.leaf ⟨((5137, -4466, 2890), (-4066,
    -5887,
    -1870), (3430, -290, -6545)), 1, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0449 : BasePool := (.leaf ⟨((2191, 1462, 6910), (-1190,
    -7055, 1870),
    (6962, -1666, -1855)), 1, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0450 : BasePool := (.node gPool3p15_pool15_part_0448
    gPool3p15_pool15_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0451 : BasePool := (.node gPool3p15_pool15_part_0447
    gPool3p15_pool15_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0452 : BasePool := (.leaf ⟨((-1025, 5950, 4270), (6818,
    -799,
    2750), (2674, 4318, -5375)), 1, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0453 : BasePool := (.leaf ⟨((6127, 4114, -470), (3886,
    -5423, 3190),
    (1430, -2890, -6655)), 1, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0454 : BasePool := (.node gPool3p15_pool15_part_0452
    gPool3p15_pool15_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0455 : BasePool := (.leaf ⟨((625, -5150, -5270), (1682,
    5249,
    -4930), (7174, -782, 1615)), 1, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0456 : BasePool := (.leaf ⟨((-5249, 5182, -530), (4930,
    5185, 1870),
    (1682, 974, -7135)), 1, 4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0457 : BasePool := (.node gPool3p15_pool15_part_0455
    gPool3p15_pool15_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0458 : BasePool := (.node gPool3p15_pool15_part_0454
    gPool3p15_pool15_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0459 : BasePool := (.node gPool3p15_pool15_part_0451
    gPool3p15_pool15_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0460 : BasePool := (.leaf ⟨((145, 3190, 6670), (-5542,
    -4369, 2210), (4894, -5042, 2305)), 1, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0461 : BasePool := (.leaf ⟨((1393, -1574, 7090), (-5974,
    3857,
    2030), (-4130, -6110, -545)), 1, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0462 : BasePool := (.node gPool3p15_pool15_part_0460
    gPool3p15_pool15_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0463 : BasePool := (.leaf ⟨((-1441, -6862, -2350),
    (-2350,
    -1825, 6770), (-6862, 2066, -1825)), 1, 4, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0464 : BasePool := (.leaf ⟨((-5137, -2434, 4730), (-5234,
    3487, -3890), (-950, -6050, -4145)), 1, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0465 : BasePool := (.node gPool3p15_pool15_part_0463
    gPool3p15_pool15_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0466 : BasePool := (.node gPool3p15_pool15_part_0462
    gPool3p15_pool15_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0467 : BasePool := (.leaf ⟨((-5887, 4466,
    290), (2066, 3137, -6370), (-3970, -4990, -3745)), 1, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0468 : BasePool := (.leaf ⟨((5263, -2234,
    4690), (-4234, -5713, 2030), (3010, -4130, -5345)), 1, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0469 : BasePool := (.node gPool3p15_pool15_part_0467
    gPool3p15_pool15_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0470 : BasePool := (.leaf ⟨((-7199,
    -518, -1610), (-1610, 4255, 5830), (518, 6026, -4255)), 1, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0471 : BasePool := (.leaf ⟨((-4655, -4610,
    3430), (-4418, 49, -5930), (3674, -5782, -2785)), 1, 4, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0472 : BasePool := (.node gPool3p15_pool15_part_0470
    gPool3p15_pool15_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0473 : BasePool := (.node gPool3p15_pool15_part_0469
    gPool3p15_pool15_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0474 : BasePool := (.node gPool3p15_pool15_part_0466
    gPool3p15_pool15_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0475 : BasePool := (.node gPool3p15_pool15_part_0459
    gPool3p15_pool15_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0476 : BasePool := (.leaf ⟨((5249, 4118, -3190), (2410,
    2095, 6670), (4618, -5774, 145)), 1, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0477 : BasePool := (.leaf ⟨((5375, 1850, 4730), (-4762,
    -559, 5630), (1766, -7138, 785)), 1, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0478 : BasePool := (.node gPool3p15_pool15_part_0476
    gPool3p15_pool15_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0479 : BasePool := (.leaf ⟨((4465, -5570, 1930), (-5518,
    -4801, -1090), (2074, -782, -7055)), 1, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0480 : BasePool := (.leaf ⟨((-3695, -1490, -6230), (1778,
    6671, -2650), (6154, -2822, -2975)), 1, 4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0481 : BasePool := (.node gPool3p15_pool15_part_0479
    gPool3p15_pool15_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0482 : BasePool := (.node gPool3p15_pool15_part_0478
    gPool3p15_pool15_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0483 : BasePool := (.leaf ⟨((-2255, -4310, -5570), (982,
    5599, -4730), (6974, -2182, -1135)), 1, 4,
    15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0484 : BasePool := (.leaf ⟨((1183, 7006, 2050), (-7294,
    1217, 50), (-290, -2030, 7105)), 1, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0485 : BasePool := (.node gPool3p15_pool15_part_0483
    gPool3p15_pool15_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0486 : BasePool := (.leaf ⟨((-4097, 2746, -5510), (-4454,
    3247, 4930), (4250, 6050, -145)), 1, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0487 : BasePool := (.leaf ⟨((3247, 2254, 6250), (-4046,
    -4847, 3850), (5270, -5110, -895)), 1, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0488 : BasePool := (.node gPool3p15_pool15_part_0486
    gPool3p15_pool15_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0489 : BasePool := (.node gPool3p15_pool15_part_0485
    gPool3p15_pool15_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0490 : BasePool := (.node gPool3p15_pool15_part_0482
    gPool3p15_pool15_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0491 : BasePool := (.leaf ⟨((4369, 5458, 2410), (2210,
    -4255, 5630), (5542, -2606, -4145)),
    1, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0492 : BasePool := (.leaf ⟨((5375, 362, 5066), (-1850,
    7009,
    1462), (-4730, -2330, 5185)), 1, 5,
    1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0493 : BasePool := (.node gPool3p15_pool15_part_0491
    gPool3p15_pool15_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0494 : BasePool := (.leaf ⟨((-6545, 3298, -986), (3010,
    6511, 1798), (1670, 1190, -7105)), 1, 5,
    2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0495 : BasePool := (.leaf ⟨((2305, 6970, -890), (-5770,
    1343, -4426), (-4010, 2074, 5857)), 1, 5, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0496 : BasePool := (.node gPool3p15_pool15_part_0494
    gPool3p15_pool15_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0497 : BasePool := (.node gPool3p15_pool15_part_0493
    gPool3p15_pool15_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0498 : BasePool := (.leaf ⟨((-5345, -1190, -4970),
    (-5110,
    1343, 5174), (70, 7174, -1793)),
    1, 5, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0499 : BasePool := (.leaf ⟨((-6815, 1666, 2338), (2030,
    7055, 890), (-2030, 1462, -6959)), 1, 5, 2,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0500 : BasePool := (.node gPool3p15_pool15_part_0498
    gPool3p15_pool15_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0501 : BasePool := (.leaf ⟨((-2095, 1310, -6970), (6610,
    -2273, -2414), (-2570, -6914, -527)), 1, 5,
    4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0502 : BasePool := (.leaf ⟨((3905, 2354, 5822), (-4370,
    -3905, 4510), (4510, -5822, -671)), 1, 5, 5,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0503 : BasePool := (.node gPool3p15_pool15_part_0501
    gPool3p15_pool15_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0504 : BasePool := (.node gPool3p15_pool15_part_0500
    gPool3p15_pool15_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0505 : BasePool := (.node gPool3p15_pool15_part_0497
    gPool3p15_pool15_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0506 : BasePool := (.node gPool3p15_pool15_part_0490
    gPool3p15_pool15_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0507 : BasePool := (.node gPool3p15_pool15_part_0475
    gPool3p15_pool15_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0508 : BasePool := (.node gPool3p15_pool15_part_0444
    gPool3p15_pool15_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0509 : BasePool := (.node gPool3p15_pool15_part_0381
    gPool3p15_pool15_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p15_pool15_part_0510 : BasePool := (.node gPool3p15_pool15_part_0254
    gPool3p15_pool15_part_0509)

/-- Generated certificate root. -/
noncomputable def pool15 : BasePool := gPool3p15_pool15_part_0510

theorem pool15_ok : poolValid 17 29 dirs17 dirs29 pool15 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
