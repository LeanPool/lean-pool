/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p1 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool1` for the quad geo pool3p1 case. -/
noncomputable abbrev gPool3p1_pool1_part_0000 : BasePool := (.leaf ⟨((-2595, -1080, -6840), (-2952,
    -6435, 2136), (-6264, 3480, 1827)), 0, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0001 : BasePool := (.leaf ⟨((3789, -2700, 5748), (-180,
    6645,
    3240), (-6348, -1800, 3339)), 0, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0002 : BasePool := (.node gPool3p1_pool1_part_0000
    gPool3p1_pool1_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0003 : BasePool := (.leaf ⟨((6525, -2520, 2400), (-2088,
    1245, 6984), (-2784, -6840, 387)), 0, 3, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0004 : BasePool := (.leaf ⟨((-5661, 240, -4752), (-4080,
    3555,
    5040), (2448, 6480, -2589)), 0, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0005 : BasePool := (.node gPool3p1_pool1_part_0003
    gPool3p1_pool1_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0006 : BasePool := (.node gPool3p1_pool1_part_0002
    gPool3p1_pool1_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0007 : BasePool := (.leaf ⟨((5355, 4620, 2160),
    (1428, -4365, 5796), (4896, -3780, -4053)), 0, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0008 : BasePool := (.leaf ⟨((-4437, -1860, 5616),
    (-5916, 1395, -4212), (0, -7020, -2325)), 0, 3, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0009 : BasePool := (.node gPool3p1_pool1_part_0007
    gPool3p1_pool1_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0010 : BasePool := (.leaf ⟨((-6699, 3132, 0),
    (2268, 4851, -5100), (-2160, -4620, -5355)), 0, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0011 : BasePool := (.leaf ⟨((-6645, -3240, 180),
    (3096, -6453, -1860), (972, -1596, 7155)), 0, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0012 : BasePool := (.node gPool3p1_pool1_part_0010
    gPool3p1_pool1_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0013 : BasePool := (.node gPool3p1_pool1_part_0009
    gPool3p1_pool1_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0014 : BasePool := (.node gPool3p1_pool1_part_0006
    gPool3p1_pool1_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0015 : BasePool := (.leaf ⟨((-3915, -6180, 1080), (5916,
    -3213, 3060), (-2088, 2484, 6645)), 0, 4, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0016 : BasePool := (.leaf ⟨((7245, -1260, -780), (-396,
    -5397,
    5040), (-1428, -4896, -5355)), 0, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0017 : BasePool := (.node gPool3p1_pool1_part_0015
    gPool3p1_pool1_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0018 : BasePool := (.leaf ⟨((-7245, -540, -1380), (-1476,
    3243, 6480), (132, 6624, -3285)), 0, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0019 : BasePool := (.leaf ⟨((765, 4080, 6120), (1104,
    -6147,
    3960), (7272, 504, -1245)), 0, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0020 : BasePool := (.node gPool3p1_pool1_part_0018
    gPool3p1_pool1_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0021 : BasePool := (.node gPool3p1_pool1_part_0017
    gPool3p1_pool1_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0022 : BasePool := (.leaf ⟨((7293, -1224, 0), (-1080,
    -6435,
    3480), (-576, -3432, -6525)), 0, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0023 : BasePool := (.leaf ⟨((4779, -5472, 1380), (-5328,
    -4971, -1260), (1860, -180, -7155)), 0, 4, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0024 : BasePool := (.node gPool3p1_pool1_part_0022
    gPool3p1_pool1_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0025 : BasePool := (.leaf ⟨((-6147, 3696, 1800), (240,
    3555,
    -6480), (-4104, -5328, -3075)), 0, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0026 : BasePool := (.leaf ⟨((-4437, -4284, -4080), (5220,
    -5235, -180), (-2784, -2988, 6165)), 0, 4, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0027 : BasePool := (.node gPool3p1_pool1_part_0025
    gPool3p1_pool1_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0028 : BasePool := (.node gPool3p1_pool1_part_0024
    gPool3p1_pool1_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0029 : BasePool := (.node gPool3p1_pool1_part_0021
    gPool3p1_pool1_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0030 : BasePool := (.node gPool3p1_pool1_part_0014
    gPool3p1_pool1_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0031 : BasePool := (.leaf ⟨((4365, 3780, 4620), (-5796,
    4053,
    2160), (-1428, -4896,
    5355)), 0, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0032 : BasePool := (.leaf ⟨((-4437, -4284, 4080), (-5220,
    435,
    -5220), (2784, -6012,
    -3285)), 0, 4, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0033 : BasePool := (.node gPool3p1_pool1_part_0031
    gPool3p1_pool1_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0034 : BasePool := (.leaf ⟨((5835, -3780, -2520), (-4284,
    -3213, -5100), (1512,
    5484, -4725)), 0, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0035 : BasePool := (.leaf ⟨((1269, 2508, 6840), (2508,
    -6669,
    1980), (6840, 1980,
    -1995)), 0, 4, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0036 : BasePool := (.node gPool3p1_pool1_part_0034
    gPool3p1_pool1_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0037 : BasePool := (.node gPool3p1_pool1_part_0033
    gPool3p1_pool1_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0038 : BasePool := (.leaf ⟨((-4275, 1836, -5748), (-4500,
    3723, 4536),
    (4020, 6120, -1035)), 0, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0039 : BasePool := (.leaf ⟨((6165, -1836, 3648), (180,
    -6477,
    -3564), (4080,
    3060, -5355)), 0, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0040 : BasePool := (.node gPool3p1_pool1_part_0038
    gPool3p1_pool1_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0041 : BasePool := (.leaf ⟨((6645, -3060, 1080), (-2700,
    -6579, -2028),
    (1800, 1428, -7029)), 0, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0042 : BasePool := (.leaf ⟨((-7245, 1428, 396), (780, 5355,
    -5040), (-1260,
    -4896, -5397)), 0, 6, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0043 : BasePool := (.node gPool3p1_pool1_part_0041
    gPool3p1_pool1_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0044 : BasePool := (.node gPool3p1_pool1_part_0040
    gPool3p1_pool1_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0045 : BasePool := (.node gPool3p1_pool1_part_0037
    gPool3p1_pool1_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0046 : BasePool := (.leaf ⟨((-2595, -6120, -3240), (3240,
    -4131, 5208), (-6120, 408, 4131)), 0, 6, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0047 : BasePool := (.leaf ⟨((-5835, -1512, -4284), (2520,
    4725,
    -5100), (3780, -5484, -3213)), 0, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0048 : BasePool := (.node gPool3p1_pool1_part_0046
    gPool3p1_pool1_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0049 : BasePool := (.leaf ⟨((4275, 6012, -516), (1980,
    -1995, -6840), (-5700, 3816, -2763)), 0, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0050 : BasePool := (.leaf ⟨((1245, -2088, 6984), (-2520,
    6525,
    2400), (-6840, -2784, 387)), 0, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0051 : BasePool := (.node gPool3p1_pool1_part_0049
    gPool3p1_pool1_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0052 : BasePool := (.node gPool3p1_pool1_part_0048
    gPool3p1_pool1_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0053 : BasePool := (.leaf ⟨((-7245, -780, -1260), (780,
    3339, -6552), (1260, -6552, -3189)), 0, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0054 : BasePool := (.leaf ⟨((-5355, 3060, -4080), (4500,
    5619,
    -1692), (2400, -3708, -5931)), 0, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0055 : BasePool := (.node gPool3p1_pool1_part_0053
    gPool3p1_pool1_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0056 : BasePool := (.leaf ⟨((7155, -1380, -1260), (-1860,
    -4779, -5328), (180, 5472, -4971)), 0, 6, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0057 : BasePool := (.leaf ⟨((6525, -2784, -2088), (2400,
    387,
    6984), (-2520, -6840, 1245)), 0, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0058 : BasePool := (.node gPool3p1_pool1_part_0056
    gPool3p1_pool1_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0059 : BasePool := (.node gPool3p1_pool1_part_0055
    gPool3p1_pool1_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0060 : BasePool := (.node gPool3p1_pool1_part_0052
    gPool3p1_pool1_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0061 : BasePool := (.node gPool3p1_pool1_part_0045
    gPool3p1_pool1_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0062 : BasePool := (.node gPool3p1_pool1_part_0030
    gPool3p1_pool1_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0063 : BasePool := (.leaf ⟨((3915, 4068, 4776), (-5220,
    5235,
    -180), (-3480, -3276, 5643)), 0, 6, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0064 : BasePool := (.leaf ⟨((-4725, -84, -5688), (5100,
    3213,
    -4284), (2520, -6660, -1995)), 0, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0065 : BasePool := (.node gPool3p1_pool1_part_0063
    gPool3p1_pool1_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0066 : BasePool := (.leaf ⟨((-1485, -7236, 348), (3780,
    -1077,
    -6264), (6180, -1080, 3915)), 0, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0067 : BasePool := (.leaf ⟨((-6315, -1692, 3456), (-3780,
    1485, -6180), (720, -7044, -2133)), 0, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0068 : BasePool := (.node gPool3p1_pool1_part_0066
    gPool3p1_pool1_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0069 : BasePool := (.node gPool3p1_pool1_part_0065
    gPool3p1_pool1_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0070 : BasePool := (.leaf ⟨((-4725, 1044, -5592), (4500,
    5133,
    -2844), (3480, -5220, -3915)), 0, 6, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0071 : BasePool := (.leaf ⟨((-7245, 540, 1380), (-540,
    5451,
    -4968), (-1380, -4968, -5301)), 0, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0072 : BasePool := (.node gPool3p1_pool1_part_0070
    gPool3p1_pool1_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0073 : BasePool := (.leaf ⟨((-3915, 4572, -4296), (5220,
    -435,
    -5220), (-3480, -5796, -2997)), 0, 6, 16,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0074 : BasePool := (.leaf ⟨((-5355, 2400, 4500), (-4080,
    -5931, -1692), (3060, -3708, 5619)), 0, 6, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0075 : BasePool := (.node gPool3p1_pool1_part_0073
    gPool3p1_pool1_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0076 : BasePool := (.node gPool3p1_pool1_part_0072
    gPool3p1_pool1_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0077 : BasePool := (.node gPool3p1_pool1_part_0069
    gPool3p1_pool1_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0078 : BasePool := (.leaf ⟨((-5355, -3648, 3564), (-4080,
    6165, 180), (-3060, -1836,
    -6477)), 0, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0079 : BasePool := (.leaf ⟨((-2805, -5580, -3960), (3060,
    -4851, 4668), (-6120, 132,
    4149)), 0, 6, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0080 : BasePool := (.node gPool3p1_pool1_part_0078
    gPool3p1_pool1_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0081 : BasePool := (.leaf ⟨((5345, 4130, -3010), (-4970,
    5215,
    -1670), (1190,
    3230, 6545)), 1, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0082 : BasePool := (.leaf ⟨((-2815, -5770, -3670), (-2030,
    4495, -5510), (6530,
    -1090, -3295)), 1, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0083 : BasePool := (.node gPool3p1_pool1_part_0081
    gPool3p1_pool1_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0084 : BasePool := (.node gPool3p1_pool1_part_0080
    gPool3p1_pool1_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0085 : BasePool := (.leaf ⟨((7055, 1190, -1870), (1090,
    -7295,
    -530), (-1930, 230, -7135)), 1, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0086 : BasePool := (.leaf ⟨((-2975, -50, -6770), (5270,
    4625,
    -2350),
    (4250, -5770, -1825)), 1, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0087 : BasePool := (.node gPool3p1_pool1_part_0085
    gPool3p1_pool1_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0088 : BasePool := (.leaf ⟨((5185, -2630, 4570), (4930,
    145,
    -5510), (1870, 6910, 1855)), 1, 0, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0089 : BasePool := (.leaf ⟨((-3905, -4510, -4370), (-1610,
    -4255,
    5830), (-6070, 4030, 1265)), 3, 0, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0090 : BasePool := (.node gPool3p1_pool1_part_0088
    gPool3p1_pool1_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0091 : BasePool := (.node gPool3p1_pool1_part_0087
    gPool3p1_pool1_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0092 : BasePool := (.node gPool3p1_pool1_part_0084
    gPool3p1_pool1_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0093 : BasePool := (.node gPool3p1_pool1_part_0077
    gPool3p1_pool1_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0094 : BasePool := (.leaf ⟨((-405,
    -7380, -240), (-7308, 435, -1044), (1056, 180, -7317)), 0, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0095 : BasePool := (.leaf ⟨((-7155, 1380,
    1260), (348, -3915, 6264), (1836, 6120, 3723)), 0, 2, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0096 : BasePool := (.node gPool3p1_pool1_part_0094
    gPool3p1_pool1_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0097 : BasePool := (.leaf ⟨((-5643, -3960,
    2676), (-1224, -2805, -6732), (4620, -5580, 1485)), 0, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0098 : BasePool := (.leaf ⟨((7293, 1080,
    -576), (1224, -6435, 3432), (0, -3480, -6525)), 0, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0099 : BasePool := (.node gPool3p1_pool1_part_0097
    gPool3p1_pool1_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0100 : BasePool := (.node gPool3p1_pool1_part_0096
    gPool3p1_pool1_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0101 : BasePool := (.leaf ⟨((7155,
    180, 1860), (-972, 6645, 3096), (-1596, -3240, 6453)), 0, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0102 : BasePool := (.leaf ⟨((-405, -4620,
    -5760), (-7212, 1485, -684), (1584, 5580, -4587)), 0, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0103 : BasePool := (.node gPool3p1_pool1_part_0101
    gPool3p1_pool1_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0104 : BasePool := (.leaf ⟨((3213,
    -1380, 6516), (-5916, -3915, 2088), (3060, -6120, -2805)), 0, 3, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0105 : BasePool := (.leaf ⟨((4941,
    4212, 3540), (2988, 1941, -6480), (-4620, 5760, -405)), 0, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0106 : BasePool := (.node gPool3p1_pool1_part_0104
    gPool3p1_pool1_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0107 : BasePool := (.node gPool3p1_pool1_part_0103
    gPool3p1_pool1_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0108 : BasePool := (.node gPool3p1_pool1_part_0100
    gPool3p1_pool1_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0109 : BasePool := (.leaf ⟨((117, 1044, 7320), (7380, 435,
    -180), (-456, 7308, -1035)), 0, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0110 : BasePool := (.leaf ⟨((2325, 2700, 6480), (6804,
    -2547,
    -1380), (1728, 6396, -3285)), 0, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0111 : BasePool := (.node gPool3p1_pool1_part_0109
    gPool3p1_pool1_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0112 : BasePool := (.leaf ⟨((-651, -2232, -7020), (5832,
    4149,
    -1860), (4500, -5700, 1395)), 0, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0113 : BasePool := (.leaf ⟨((-4275, -5700, -1980), (-516,
    2763, -6840), (6012, -3816, -1995)), 0, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0114 : BasePool := (.node gPool3p1_pool1_part_0112
    gPool3p1_pool1_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0115 : BasePool := (.node gPool3p1_pool1_part_0111
    gPool3p1_pool1_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0116 : BasePool := (.leaf ⟨((6165, 1836, -3648), (-180,
    -6477,
    -3564), (-4080, 3060, -5355)), 0, 6, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0117 : BasePool := (.leaf ⟨((-1995, 1980, -6840), (-1980,
    6669, 2508), (6840, 2508, -1269)), 0, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0118 : BasePool := (.node gPool3p1_pool1_part_0116
    gPool3p1_pool1_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0119 : BasePool := (.leaf ⟨((7155, -972, 1596), (-180,
    -6645,
    -3240), (1860, 3096, -6453)), 0, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0120 : BasePool := (.leaf ⟨((-1995, -6840, -1980), (-6840,
    1269, 2508), (-1980, 2508, -6669)), 0, 6, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0121 : BasePool := (.node gPool3p1_pool1_part_0119
    gPool3p1_pool1_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0122 : BasePool := (.node gPool3p1_pool1_part_0118
    gPool3p1_pool1_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0123 : BasePool := (.node gPool3p1_pool1_part_0115
    gPool3p1_pool1_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0124 : BasePool := (.node gPool3p1_pool1_part_0108
    gPool3p1_pool1_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0125 : BasePool := (.node gPool3p1_pool1_part_0093
    gPool3p1_pool1_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0126 : BasePool := (.node gPool3p1_pool1_part_0062
    gPool3p1_pool1_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0127 : BasePool := (.leaf ⟨((6645, 972, -3096), (-180,
    7155,
    1860), (3240, -1596, 6453)), 0, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0128 : BasePool := (.leaf ⟨((5355, -5100, 0), (-4620,
    -4851,
    -3132),
    (2160, 2268, -6699)), 0, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0129 : BasePool := (.node gPool3p1_pool1_part_0127
    gPool3p1_pool1_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0130 : BasePool := (.leaf ⟨((1395, 1860, 7020), (5700,
    4149,
    -2232),
    (-4500, 5832, -651)), 0, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0131 : BasePool := (.leaf ⟨((-2639, -290, -6902), (-5902,
    -3745, 2414),
    (-3590, 6370, 1105)), 1, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0132 : BasePool := (.node gPool3p1_pool1_part_0130
    gPool3p1_pool1_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0133 : BasePool := (.node gPool3p1_pool1_part_0129
    gPool3p1_pool1_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0134 : BasePool := (.leaf ⟨((-3103, -6670, -754), (5570,
    -2095, -4390), (3746, -2410, 5903)), 1, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0135 : BasePool := (.leaf ⟨((-5713, 2030, -4234), (-4130,
    -5345, 3010), (-2234, 4690, 5263)), 1, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0136 : BasePool := (.node gPool3p1_pool1_part_0134
    gPool3p1_pool1_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0137 : BasePool := (.leaf ⟨((-2273, -1310, -6914),
    (6610, 2095, -2570), (2414, -6970, 527)), 1, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0138 : BasePool := (.leaf ⟨((4705, -4730, 3190), (5434,
    4975, -638), (-1738, 2750, 6641)), 1, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0139 : BasePool := (.node gPool3p1_pool1_part_0137
    gPool3p1_pool1_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0140 : BasePool := (.node gPool3p1_pool1_part_0136
    gPool3p1_pool1_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0141 : BasePool := (.node gPool3p1_pool1_part_0133
    gPool3p1_pool1_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0142 : BasePool := (.leaf ⟨((5423, 4250,
    -2686), (1450, -5105, -5150), (-4814, 3250, -4577)), 1, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0143 : BasePool := (.leaf ⟨((-5423, 4930,
    -986), (370, -1055, -7310), (-5014, -5410, 527)), 1, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0144 : BasePool := (.node gPool3p1_pool1_part_0142
    gPool3p1_pool1_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0145 : BasePool := (.leaf ⟨((-7295, -230,
    -1190), (-554, -5825, 4522), (-1078, 4550, 5729)), 1, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0146 : BasePool := (.leaf ⟨((-799, -5950,
    -4318), (-6082, 2975, -2974), (4130, 3230, -5215)), 1, 3, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0147 : BasePool := (.node gPool3p1_pool1_part_0145
    gPool3p1_pool1_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0148 : BasePool := (.node gPool3p1_pool1_part_0144
    gPool3p1_pool1_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0149 : BasePool := (.leaf ⟨((6511, -170, 3502), (2602,
    5185,
    -4586), (-2350, 5270, 4625)), 1, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0150 : BasePool := (.leaf ⟨((4495,
    4930, 3190), (-2914, -1615, 6602), (5098, -5270, 961)), 1, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0151 : BasePool := (.node gPool3p1_pool1_part_0149
    gPool3p1_pool1_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0152 : BasePool := (.leaf ⟨((-2849,
    -290, -6818), (1982, -7105, -526), (-6530, -2030, 2815)), 1, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0153 : BasePool := (.leaf ⟨((-2927, -4790,
    -4814), (-3670, -3295, 5510), (-5714, 4570, -1073)), 1, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0154 : BasePool := (.node gPool3p1_pool1_part_0152
    gPool3p1_pool1_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0155 : BasePool := (.node gPool3p1_pool1_part_0151
    gPool3p1_pool1_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0156 : BasePool := (.node gPool3p1_pool1_part_0148
    gPool3p1_pool1_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0157 : BasePool := (.node gPool3p1_pool1_part_0141
    gPool3p1_pool1_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0158 : BasePool := (.leaf ⟨((-5887, 290, 4466), (3970,
    3745,
    4990), (-2066, 6370, -3137)), 1, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0159 : BasePool := (.leaf ⟨((5215, -1670, -4970), (1366,
    -6335, 3562), (-5062, -3430, -4159)), 1, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0160 : BasePool := (.node gPool3p1_pool1_part_0158
    gPool3p1_pool1_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0161 : BasePool := (.leaf ⟨((-6049, 3590, 2282), (-182,
    3745,
    -6374), (-4250, -5270, -2975)), 1, 3, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0162 : BasePool := (.leaf ⟨((-6319, -2470, 2942), (3142,
    -65,
    6694), (-2210, 6970, 1105)), 1, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0163 : BasePool := (.node gPool3p1_pool1_part_0161
    gPool3p1_pool1_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0164 : BasePool := (.node gPool3p1_pool1_part_0160
    gPool3p1_pool1_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0165 : BasePool := (.leaf ⟨((-3793, -5710, 2774), (-530,
    3505,
    6490), (-6326, 3130, -2207)), 1, 3,
    14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0166 : BasePool := (.leaf ⟨((4063, 1666, 5950), (6034, 463,
    -4250), (-1330, 7190, -1105)), 1, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0167 : BasePool := (.node gPool3p1_pool1_part_0165
    gPool3p1_pool1_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0168 : BasePool := (.leaf ⟨((6895, -1910, 1870), (-1078,
    -6721, -2890), (2446, 2422, -6545)), 1, 4, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0169 : BasePool := (.leaf ⟨((1057, 7174, 1450), (7126,
    -1343,
    1450), (1670, 1190, -7105)), 1, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0170 : BasePool := (.node gPool3p1_pool1_part_0168
    gPool3p1_pool1_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0171 : BasePool := (.node gPool3p1_pool1_part_0167
    gPool3p1_pool1_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0172 : BasePool := (.node gPool3p1_pool1_part_0164
    gPool3p1_pool1_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0173 : BasePool := (.leaf ⟨((65, -6970, -2470), (1142,
    -2431,
    6890), (-7306, -442, 1055)),
    1, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0174 : BasePool := (.leaf ⟨((-7391, 238, -50), (-50, -2975,
    -6770), (-238, -6766, 2975)), 1, 4, 2,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0175 : BasePool := (.node gPool3p1_pool1_part_0173
    gPool3p1_pool1_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0176 : BasePool := (.leaf ⟨((-4415, 1870, -5630), (4642,
    -3281, -4730), (-3694, -6358, 785)), 1, 4,
    2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0177 : BasePool := (.leaf ⟨((-7135, 530, -1870), (1682,
    5249,
    -4930), (974, -5182, -5185)), 1, 4, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0178 : BasePool := (.node gPool3p1_pool1_part_0176
    gPool3p1_pool1_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0179 : BasePool := (.node gPool3p1_pool1_part_0175
    gPool3p1_pool1_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0180 : BasePool := (.leaf ⟨((7057, -26, -2210), (-26, 7393,
    -170), (2210, 170, 7055)), 1, 4,
    4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0181 : BasePool := (.leaf ⟨((-3199, -6118, -2650), (4390,
    -4145, 4270), (-5018, 274, 5425)), 1, 4, 8,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0182 : BasePool := (.node gPool3p1_pool1_part_0180
    gPool3p1_pool1_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0183 : BasePool := (.leaf ⟨((1423, 6886, 2290), (314, 2273,
    -7030), (-7250, 1450, 145)), 1, 4, 9,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0184 : BasePool := (.leaf ⟨((-6785, -2570, -1430), (2938,
    -5759, -3590), (134, -3862, 6305)), 1, 4, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0185 : BasePool := (.node gPool3p1_pool1_part_0183
    gPool3p1_pool1_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0186 : BasePool := (.node gPool3p1_pool1_part_0182
    gPool3p1_pool1_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0187 : BasePool := (.node gPool3p1_pool1_part_0179
    gPool3p1_pool1_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0188 : BasePool := (.node gPool3p1_pool1_part_0172
    gPool3p1_pool1_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0189 : BasePool := (.node gPool3p1_pool1_part_0157
    gPool3p1_pool1_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0190 : BasePool := (.leaf ⟨((-6287, 166, -3890), (1766,
    -6463,
    -3130), (-3470, -3590, 5455)), 1, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0191 : BasePool := (.leaf ⟨((-6337, -3634, -1150), (-3634,
    5087,
    3950), (-1150, 3950, -6145)), 1, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0192 : BasePool := (.node gPool3p1_pool1_part_0190
    gPool3p1_pool1_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0193 : BasePool := (.leaf ⟨((-5825, -4550, -230), (-1798,
    2639, -6670), (4186, -5198, -3185)), 1, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0194 : BasePool := (.leaf ⟨((5615, 2630, -4030), (-502,
    -5839,
    -4510), (-4786, 3698, -4255)), 1, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0195 : BasePool := (.node gPool3p1_pool1_part_0193
    gPool3p1_pool1_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0196 : BasePool := (.node gPool3p1_pool1_part_0192
    gPool3p1_pool1_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0197 : BasePool := (.leaf ⟨((5615, -2470, 4130),
    (4522, 4879, -3230), (-1646, 4978, 5215)), 1, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0198 : BasePool := (.leaf ⟨((-5903, 754, 4390), (-3746,
    3103, -5570), (-2410, -6670, -2095)), 1, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0199 : BasePool := (.node gPool3p1_pool1_part_0197
    gPool3p1_pool1_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0200 : BasePool := (.leaf ⟨((-5455, 3890, -3130),
    (-4418, -1601, 5710), (2326, 6082, 3505)), 1, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0201 : BasePool := (.leaf ⟨((6655, -3194, 442), (1430,
    2015, -6970), (2890, 6358, 2431)), 1, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0202 : BasePool := (.node gPool3p1_pool1_part_0200
    gPool3p1_pool1_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0203 : BasePool := (.node gPool3p1_pool1_part_0199
    gPool3p1_pool1_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0204 : BasePool := (.node gPool3p1_pool1_part_0196
    gPool3p1_pool1_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0205 : BasePool := (.leaf ⟨((5185, 4114,
    3298), (-3470, 6145, -2210), (-3970, 2, 6239)), 1, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0206 : BasePool := (.leaf ⟨((-1745, -6518, -3026),
    (-5990, -401, 4318), (-3970, 3470, -5185)), 1, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0207 : BasePool := (.node gPool3p1_pool1_part_0205
    gPool3p1_pool1_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0208 : BasePool := (.leaf ⟨((-6815, 2338,
    1666), (-2030, -6959, 1462), (2030, 890, 7055)), 1, 6, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0209 : BasePool := (.leaf ⟨((6655, -1430, 2890),
    (-470, 6127, 4114), (-3190, -3886, 5423)), 1, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0210 : BasePool := (.node gPool3p1_pool1_part_0208
    gPool3p1_pool1_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0211 : BasePool := (.node gPool3p1_pool1_part_0207
    gPool3p1_pool1_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0212 : BasePool := (.leaf ⟨((-3745,
    -3970, -4990), (-290, 5887, -4466), (6370, -2066, -3137)), 1, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0213 : BasePool := (.leaf ⟨((2465, 986,
    6902), (3130, 6385, -2030), (-6230, 3598, 1711)), 1, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0214 : BasePool := (.node gPool3p1_pool1_part_0212
    gPool3p1_pool1_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0215 : BasePool := (.leaf ⟨((6385, -2534,
    -2738), (70, -5345, 5110), (-3730, -4438, -4591)), 1, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0216 : BasePool := (.leaf ⟨((-7135, 1682, 974),
    (530, 5249, -5182), (-1870, -4930, -5185)), 1, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0217 : BasePool := (.node gPool3p1_pool1_part_0215
    gPool3p1_pool1_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0218 : BasePool := (.node gPool3p1_pool1_part_0214
    gPool3p1_pool1_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0219 : BasePool := (.node gPool3p1_pool1_part_0211
    gPool3p1_pool1_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0220 : BasePool := (.node gPool3p1_pool1_part_0204
    gPool3p1_pool1_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0221 : BasePool := (.leaf ⟨((-3745, 290, -6370), (-3970,
    -5887, 2066), (-4990, 4466, 3137)), 1, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0222 : BasePool := (.leaf ⟨((2255, 6182, 3374), (-6790,
    2849,
    -682), (-1870, -2890, 6545)), 1, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0223 : BasePool := (.node gPool3p1_pool1_part_0221
    gPool3p1_pool1_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0224 : BasePool := (.leaf ⟨((-4495, -5770, -1090), (-3190,
    1247, 6554), (-4930, 4454, -3247)), 1, 6, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0225 : BasePool := (.leaf ⟨((2735, 2378, 6446), (-5930,
    4321,
    922), (-3470, -5510, 3505)), 1, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0226 : BasePool := (.node gPool3p1_pool1_part_0224
    gPool3p1_pool1_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0227 : BasePool := (.node gPool3p1_pool1_part_0223
    gPool3p1_pool1_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0228 : BasePool := (.leaf ⟨((-895, 1946, -7078), (-3430,
    -6415, -1330), (-6490, 3122, 1679)), 1, 6, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0229 : BasePool := (.leaf ⟨((-4895, -3410, -4370), (2050,
    4303, -5654), (5150, -4954, -1903)), 1, 6, 16,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0230 : BasePool := (.node gPool3p1_pool1_part_0228
    gPool3p1_pool1_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0231 : BasePool := (.leaf ⟨((6545, -2446, -2422), (-1870,
    -6895, 1910), (-2890, -1078, -6721)), 1,
    6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0232 : BasePool := (.leaf ⟨((6545, -2290, 2570), (3230,
    2177,
    -6286), (1190, 6686, 2927)), 1, 6, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0233 : BasePool := (.node gPool3p1_pool1_part_0231
    gPool3p1_pool1_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0234 : BasePool := (.node gPool3p1_pool1_part_0230
    gPool3p1_pool1_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0235 : BasePool := (.node gPool3p1_pool1_part_0227
    gPool3p1_pool1_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0236 : BasePool := (.leaf ⟨((2641, 4930, 4838), (6862,
    -2465,
    -1234), (790, 4930,
    -5455)), 2, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0237 : BasePool := (.leaf ⟨((769, -1190, -7258), (3142,
    -6545,
    1406), (-6650, -3230,
    -175)), 2, 2, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0238 : BasePool := (.node gPool3p1_pool1_part_0236
    gPool3p1_pool1_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0239 : BasePool := (.leaf ⟨((6913, -2030, -1666), (2590,
    4495,
    5270), (-434, -5510,
    4913)), 2, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0240 : BasePool := (.leaf ⟨((-2015, -1430, -6970), (3194,
    -6655, 442), (-6358, -2890,
    2431)), 2, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0241 : BasePool := (.node gPool3p1_pool1_part_0239
    gPool3p1_pool1_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0242 : BasePool := (.node gPool3p1_pool1_part_0238
    gPool3p1_pool1_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0243 : BasePool := (.leaf ⟨((5809, 4570, -238), (-3962,
    5215,
    3434), (2290,
    -2570, 6545)), 2, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0244 : BasePool := (.leaf ⟨((-4097, -4250, 4454), (5510,
    -145,
    4930), (-2746, 6050,
    3247)), 2, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0245 : BasePool := (.node gPool3p1_pool1_part_0243
    gPool3p1_pool1_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0246 : BasePool := (.leaf ⟨((2575, 5230, 4550), (5746,
    1105,
    -4522), (-3878, 5110,
    -3679)), 2, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0247 : BasePool := (.leaf ⟨((-6719, 1210, -2842), (1142,
    7295,
    406), (2870, -70, -6815)),
    2, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0248 : BasePool := (.node gPool3p1_pool1_part_0246
    gPool3p1_pool1_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0249 : BasePool := (.node gPool3p1_pool1_part_0245
    gPool3p1_pool1_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0250 : BasePool := (.node gPool3p1_pool1_part_0242
    gPool3p1_pool1_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0251 : BasePool := (.node gPool3p1_pool1_part_0235
    gPool3p1_pool1_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0252 : BasePool := (.node gPool3p1_pool1_part_0220
    gPool3p1_pool1_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0253 : BasePool := (.node gPool3p1_pool1_part_0189
    gPool3p1_pool1_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0254 : BasePool := (.node gPool3p1_pool1_part_0126
    gPool3p1_pool1_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0255 : BasePool := (.leaf ⟨((2527, 6490,
    2486), (3850, 895, -6250), (-5786, 3430, -3073)), 2, 2, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0256 : BasePool := (.leaf ⟨((-4097, -2210,
    -5746), (4030, 4255, -4510), (4654, -5630, -1153)), 2, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0257 : BasePool := (.node gPool3p1_pool1_part_0255
    gPool3p1_pool1_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0258 : BasePool := (.leaf ⟨((-3535,
    -6370, 1270), (5326, -2015, 4718), (-3718, 3170, 5551)), 2, 2, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0259 : BasePool := (.leaf ⟨((-6847, 2690,
    754), (1150, 895, 7250), (2546, 6830, -1247)), 2, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0260 : BasePool := (.node gPool3p1_pool1_part_0258
    gPool3p1_pool1_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0261 : BasePool := (.node gPool3p1_pool1_part_0257
    gPool3p1_pool1_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0262 : BasePool := (.leaf ⟨((2833,
    5230, 4394), (-6830, 2095, 1910), (106, -4790, 5633)), 2, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0263 : BasePool := (.leaf ⟨((-5615, 2470,
    4130), (314, -6145, 4102), (4802, 3290, 4561)), 2, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0264 : BasePool := (.node gPool3p1_pool1_part_0262
    gPool3p1_pool1_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0265 : BasePool := (.leaf ⟨((7105, -2030,
    290), (-526, -2815, -6818), (1982, 6530, -2849)), 2, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0266 : BasePool := (.leaf ⟨((5729, 1190, 4522),
    (1078, -7295, 554), (4550, 230, -5825)), 2, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0267 : BasePool := (.node gPool3p1_pool1_part_0265
    gPool3p1_pool1_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0268 : BasePool := (.node gPool3p1_pool1_part_0264
    gPool3p1_pool1_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0269 : BasePool := (.node gPool3p1_pool1_part_0261
    gPool3p1_pool1_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0270 : BasePool := (.leaf ⟨((4879, -5510, 722), (-4522,
    -4495,
    -3746), (3230, 2030, -6335)), 2, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0271 : BasePool := (.leaf ⟨((-1615, -4930, -5270), (-7106,
    145, 2042), (-1258, 5510, -4769)), 2, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0272 : BasePool := (.node gPool3p1_pool1_part_0270
    gPool3p1_pool1_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0273 : BasePool := (.leaf ⟨((5185, -4730, 2330), (-5066,
    -5375, 362), (1462, -1850, -7009)), 2, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0274 : BasePool := (.leaf ⟨((-1105, -1330, -7190), (-5746,
    4655, 22), (4522, 5590, -1729)), 2, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0275 : BasePool := (.node gPool3p1_pool1_part_0273
    gPool3p1_pool1_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0276 : BasePool := (.node gPool3p1_pool1_part_0272
    gPool3p1_pool1_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0277 : BasePool := (.leaf ⟨((2737, -230, 6866), (-1190,
    -7295,
    230), (6766, -1190, -2737)), 2, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0278 : BasePool := (.leaf ⟨((-2431, -6970, 442), (6358,
    -2015,
    3194), (-2890, 1430, 6655)), 2, 2, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0279 : BasePool := (.node gPool3p1_pool1_part_0277
    gPool3p1_pool1_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0280 : BasePool := (.leaf ⟨((-5249, -5150, 782), (-1682,
    625,
    -7174), (4930, -5270, -1615)), 2, 3, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0281 : BasePool := (.leaf ⟨((1489, 1870, 6998), (4702,
    5185,
    -2386), (-5510, 4930, -145)), 2, 3, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0282 : BasePool := (.node gPool3p1_pool1_part_0280
    gPool3p1_pool1_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0283 : BasePool := (.node gPool3p1_pool1_part_0279
    gPool3p1_pool1_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0284 : BasePool := (.node gPool3p1_pool1_part_0276
    gPool3p1_pool1_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0285 : BasePool := (.node gPool3p1_pool1_part_0269
    gPool3p1_pool1_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0286 : BasePool := (.leaf ⟨((-5263, -3010, 4234), (-4690,
    5345, -2030), (-2234,
    -4130, -5713)), 2, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0287 : BasePool := (.leaf ⟨((-5089, -1330, -5198), (1198,
    -7265, 686), (-5230, -370,
    5215)), 2, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0288 : BasePool := (.node gPool3p1_pool1_part_0286
    gPool3p1_pool1_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0289 : BasePool := (.leaf ⟨((7313, -1090, -134), (-370,
    -3295,
    6610), (-1034, -6530,
    -3313)), 2, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0290 : BasePool := (.leaf ⟨((-2737, -5950, -3434), (5410,
    -4145, 2870), (-4234, -1450,
    5887)), 2, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0291 : BasePool := (.node gPool3p1_pool1_part_0289
    gPool3p1_pool1_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0292 : BasePool := (.node gPool3p1_pool1_part_0288
    gPool3p1_pool1_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0293 : BasePool := (.leaf ⟨((5713, 1450, 4466), (1450,
    6145,
    -3850),
    (-4466, 3850, 4463)), 2, 3, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0294 : BasePool := (.leaf ⟨((5185, 1870, -4930), (4846,
    -4415,
    3422), (-2078,
    -5630, -4321)), 2, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0295 : BasePool := (.node gPool3p1_pool1_part_0293
    gPool3p1_pool1_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0296 : BasePool := (.leaf ⟨((2209, 6370, 3038), (3038,
    2015,
    -6434), (-6370,
    3170, -2015)), 2, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0297 : BasePool := (.leaf ⟨((6257, 350, -3926), (-3730,
    -1855,
    -6110), (-1274, 7150,
    -1393)), 2, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0298 : BasePool := (.node gPool3p1_pool1_part_0296
    gPool3p1_pool1_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0299 : BasePool := (.node gPool3p1_pool1_part_0295
    gPool3p1_pool1_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0300 : BasePool := (.node gPool3p1_pool1_part_0292
    gPool3p1_pool1_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0301 : BasePool := (.leaf ⟨((3887, 3170, 5434), (-3730,
    6305,
    -1010), (-5066, -2210, 4913)), 2, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0302 : BasePool := (.leaf ⟨((-6001, 4250, -782), (1882,
    3775,
    6074),
    (3890, 4730, -4145)), 2, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0303 : BasePool := (.node gPool3p1_pool1_part_0301
    gPool3p1_pool1_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0304 : BasePool := (.leaf ⟨((5087, 3950, 3634), (-3950,
    6145,
    -1150),
    (-3634, -1150, 6337)), 2, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0305 : BasePool := (.leaf ⟨((-5215, -5230, 370), (2114,
    -2575,
    -6602),
    (4798, -4550, 3311)), 2, 3, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0306 : BasePool := (.node gPool3p1_pool1_part_0304
    gPool3p1_pool1_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0307 : BasePool := (.node gPool3p1_pool1_part_0303
    gPool3p1_pool1_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0308 : BasePool := (.leaf ⟨((-5329, 230, 5122), (1178,
    -7135, 1546), (4990, 1930, 5105)), 2, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0309 : BasePool := (.leaf ⟨((-5473, -4030, 2914), (4030,
    -1055,
    6110), (-2914, 6110, 2977)), 2, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0310 : BasePool := (.node gPool3p1_pool1_part_0308
    gPool3p1_pool1_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0311 : BasePool := (.leaf ⟨((-6127, 1430, 3886), (-470,
    6655,
    -3190), (-4114, -2890, -5423)), 2, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0312 : BasePool := (.leaf ⟨((-4577, -1490, -5614), (5410,
    -3695,
    -3430), (-2114, -6230, 3377)), 2, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0313 : BasePool := (.node gPool3p1_pool1_part_0311
    gPool3p1_pool1_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0314 : BasePool := (.node gPool3p1_pool1_part_0310
    gPool3p1_pool1_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0315 : BasePool := (.node gPool3p1_pool1_part_0307
    gPool3p1_pool1_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0316 : BasePool := (.node gPool3p1_pool1_part_0300
    gPool3p1_pool1_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0317 : BasePool := (.node gPool3p1_pool1_part_0285
    gPool3p1_pool1_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0318 : BasePool := (.leaf ⟨((-7055, 1870, 1190), (286,
    4705,
    -5698), (-2198, -5390, -4561)), 2, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0319 : BasePool := (.leaf ⟨((2095, 5230, 4790), (3746,
    3425,
    -5378), (-6022, 3950, -1679)), 2, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0320 : BasePool := (.node gPool3p1_pool1_part_0318
    gPool3p1_pool1_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0321 : BasePool := (.leaf ⟨((4591, 3730, -4438), (-2738,
    6385,
    2534), (5110, 70, 5345)), 2, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0322 : BasePool := (.leaf ⟨((-4097, 4030, -4654), (-2210,
    4255, 5630), (5746, 4510, -1153)), 2, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0323 : BasePool := (.node gPool3p1_pool1_part_0321
    gPool3p1_pool1_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0324 : BasePool := (.node gPool3p1_pool1_part_0320
    gPool3p1_pool1_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0325 : BasePool := (.leaf ⟨((5423, -1450, -4814), (-4250,
    -5105, -3250), (-2686, 5150, -4577)), 2, 3, 18,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0326 : BasePool := (.leaf ⟨((5809, 238, -4570), (-2290,
    6545,
    -2570), (3962, 3434, 5215)), 2, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0327 : BasePool := (.node gPool3p1_pool1_part_0325
    gPool3p1_pool1_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0328 : BasePool := (.leaf ⟨((-3647, 2446, -5950), (-3746,
    4753, 4250), (5230, 5110, -1105)), 2, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0329 : BasePool := (.leaf ⟨((-671, -3122, -6670), (-4690,
    5345, -2030), (5678, 4046, -2465)), 2, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0330 : BasePool := (.node gPool3p1_pool1_part_0328
    gPool3p1_pool1_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0331 : BasePool := (.node gPool3p1_pool1_part_0327
    gPool3p1_pool1_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0332 : BasePool := (.node gPool3p1_pool1_part_0324
    gPool3p1_pool1_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0333 : BasePool := (.leaf ⟨((4321, -2078, 5630), (4930,
    5185,
    -1870), (-3422, 4846, 4415)),
    2, 4, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0334 : BasePool := (.leaf ⟨((-3247, 4046, -5270), (-2254,
    4847, 5110), (6250, 3850, -895)), 2, 4,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0335 : BasePool := (.node gPool3p1_pool1_part_0333
    gPool3p1_pool1_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0336 : BasePool := (.leaf ⟨((385, 6670, 3170), (4798,
    -2639,
    4970), (5614, 1798, -4465)), 2, 4,
    13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0337 : BasePool := (.leaf ⟨((1777, 2014, 6890), (2014,
    6673,
    -2470), (-6890, 2470, 1055)), 2, 4, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0338 : BasePool := (.node gPool3p1_pool1_part_0336
    gPool3p1_pool1_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0339 : BasePool := (.node gPool3p1_pool1_part_0335
    gPool3p1_pool1_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0340 : BasePool := (.leaf ⟨((-6001, -1882, -3890), (-4250,
    3775, 4730), (782, 6074, -4145)),
    2, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0341 : BasePool := (.leaf ⟨((-6239, -398, 3950), (-1870,
    6785,
    -2270), (-3502, -2914, -5825)), 2,
    4, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0342 : BasePool := (.node gPool3p1_pool1_part_0340
    gPool3p1_pool1_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0343 : BasePool := (.leaf ⟨((5665, 3214, -3502), (-4370,
    5665,
    -1870), (1870, 3502, 6239)),
    2, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0344 : BasePool := (.leaf ⟨((2015, 3194, 6358), (1430,
    -6655,
    2890), (6970, 442, -2431)), 2, 6, 1,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0345 : BasePool := (.node gPool3p1_pool1_part_0343
    gPool3p1_pool1_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0346 : BasePool := (.node gPool3p1_pool1_part_0342
    gPool3p1_pool1_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0347 : BasePool := (.node gPool3p1_pool1_part_0339
    gPool3p1_pool1_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0348 : BasePool := (.node gPool3p1_pool1_part_0332
    gPool3p1_pool1_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0349 : BasePool := (.leaf ⟨((-3745, 3590, -5270), (6170,
    497,
    -4046),
    (-1610, -6446, -3247)), 2, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0350 : BasePool := (.leaf ⟨((5825, -4522, -554), (4550,
    5729,
    1078), (-230,
    -1190, 7295)), 2, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0351 : BasePool := (.node gPool3p1_pool1_part_0349
    gPool3p1_pool1_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0352 : BasePool := (.leaf ⟨((-7055, -170, 2210), (1930,
    -4097,
    5846), (1090,
    6154, 3953)), 2, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0353 : BasePool := (.leaf ⟨((2785, 2686, 6302), (-6830,
    1615,
    2330), (-530, -6698,
    3089)), 2, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0354 : BasePool := (.node gPool3p1_pool1_part_0352
    gPool3p1_pool1_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0355 : BasePool := (.node gPool3p1_pool1_part_0351
    gPool3p1_pool1_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0356 : BasePool := (.leaf ⟨((5185, 3298, -4114), (-3970,
    6239,
    -2), (3470,
    2210, 6145)), 2, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0357 : BasePool := (.leaf ⟨((-5105, -4250, -3250), (-1450,
    5423, -4814), (5150,
    -2686, -4577)), 2, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0358 : BasePool := (.node gPool3p1_pool1_part_0356
    gPool3p1_pool1_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0359 : BasePool := (.leaf ⟨((5825, -4186, 1798), (230,
    3185,
    6670), (-4550,
    -5198, 2639)), 2, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0360 : BasePool := (.leaf ⟨((4145, 6050, -950), (-3890,
    3487,
    5234), (4730, -2434,
    5137)), 2, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0361 : BasePool := (.node gPool3p1_pool1_part_0359
    gPool3p1_pool1_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0362 : BasePool := (.node gPool3p1_pool1_part_0358
    gPool3p1_pool1_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0363 : BasePool := (.node gPool3p1_pool1_part_0355
    gPool3p1_pool1_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0364 : BasePool := (.leaf ⟨((2465, 6902, -986), (-3430,
    2111,
    6202), (6070, -1610, 3905)), 2, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0365 : BasePool := (.leaf ⟨((5105, 5150, 1450), (-3170,
    1297,
    6554),
    (4310, -5146, 3103)), 2, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0366 : BasePool := (.node gPool3p1_pool1_part_0364
    gPool3p1_pool1_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0367 : BasePool := (.leaf ⟨((6895, 2650, 350), (-1910,
    4207,
    5774),
    (1870, -5474, 4607)), 2, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0368 : BasePool := (.leaf ⟨((-145, -1450, -7250), (7030,
    -2273, 314), (-2290,
    -6886, 1423)), 2, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0369 : BasePool := (.node gPool3p1_pool1_part_0367
    gPool3p1_pool1_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0370 : BasePool := (.node gPool3p1_pool1_part_0366
    gPool3p1_pool1_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0371 : BasePool := (.leaf ⟨((7055, -1462, 1666), (890,
    6959,
    2338),
    (-2030, -2030, 6815)), 2, 6, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0372 : BasePool := (.leaf ⟨((-4975, -5038, 2134), (2750,
    191,
    6862),
    (-4730, 5410, 1745)), 2, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0373 : BasePool := (.node gPool3p1_pool1_part_0371
    gPool3p1_pool1_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0374 : BasePool := (.leaf ⟨((7105, -50, -2050), (290, 7343,
    826),
    (2030, -874, 7057)), 2, 6, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0375 : BasePool := (.leaf ⟨((7055, -1870, -1190), (2030,
    3857,
    5974), (-890,
    -6026, 4193)), 2, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0376 : BasePool := (.node gPool3p1_pool1_part_0374
    gPool3p1_pool1_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0377 : BasePool := (.node gPool3p1_pool1_part_0373
    gPool3p1_pool1_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0378 : BasePool := (.node gPool3p1_pool1_part_0370
    gPool3p1_pool1_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0379 : BasePool := (.node gPool3p1_pool1_part_0363
    gPool3p1_pool1_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0380 : BasePool := (.node gPool3p1_pool1_part_0348
    gPool3p1_pool1_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0381 : BasePool := (.node gPool3p1_pool1_part_0317
    gPool3p1_pool1_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0382 : BasePool := (.leaf ⟨((6719,
    -2210, -2158), (-2158, -7055, 506), (-2210, 170, -7055)), 3, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0383 : BasePool := (.leaf ⟨((-6721, 2890,
    -1078), (2422, 6545, 2446), (1910, 1870, -6895)), 3, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0384 : BasePool := (.node gPool3p1_pool1_part_0382
    gPool3p1_pool1_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0385 : BasePool := (.leaf ⟨((5455, 170,
    4990), (4954, -1105, -5378), (622, 7310, -929)), 3, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0386 : BasePool := (.leaf ⟨((1007, 4570, 5726),
    (-6650, -1855, 2650), (3074, -5510, 3857)), 3, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0387 : BasePool := (.node gPool3p1_pool1_part_0385
    gPool3p1_pool1_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0388 : BasePool := (.node gPool3p1_pool1_part_0384
    gPool3p1_pool1_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0389 : BasePool := (.leaf ⟨((6769,
    -2650, -1358), (-1142, -5425, 4894), (-2750, -4270, -5375)), 3, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0390 : BasePool := (.leaf ⟨((5599,
    4730, 982), (-2182, 1135, 6974), (4310, -5570, 2255)), 3, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0391 : BasePool := (.node gPool3p1_pool1_part_0389
    gPool3p1_pool1_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0392 : BasePool := (.leaf ⟨((-7265,
    -370, 1330), (686, 5215, 5198), (-1198, 5230, -5089)), 3, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0393 : BasePool := (.leaf ⟨((6545, 1870,
    -2890), (-2446, 6895, -1078), (2422, 1910, 6721)), 3, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0394 : BasePool := (.node gPool3p1_pool1_part_0392
    gPool3p1_pool1_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0395 : BasePool := (.node gPool3p1_pool1_part_0391
    gPool3p1_pool1_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0396 : BasePool := (.node gPool3p1_pool1_part_0388
    gPool3p1_pool1_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0397 : BasePool := (.leaf ⟨((-2207, -3130, -6326), (6490,
    -3505, -530), (-2774, -5710, 3793)), 3, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0398 : BasePool := (.leaf ⟨((5809, 4310, -1538), (-4538,
    5105,
    -2834), (-590, 3170, 6655)), 3, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0399 : BasePool := (.node gPool3p1_pool1_part_0397
    gPool3p1_pool1_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0400 : BasePool := (.leaf ⟨((-5375, 4730, -1850), (5066,
    5185,
    -1462), (362, -2330, -7009)), 3, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0401 : BasePool := (.leaf ⟨((6271, 3890, 478), (1822,
    -2095,
    -6854), (-3470, 5930, -2735)), 3, 2, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0402 : BasePool := (.node gPool3p1_pool1_part_0400
    gPool3p1_pool1_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0403 : BasePool := (.node gPool3p1_pool1_part_0399
    gPool3p1_pool1_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0404 : BasePool := (.leaf ⟨((-2609, -6910, -362), (-638,
    -145,
    7366), (-6890, 2630, -545)), 3, 2,
    12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0405 : BasePool := (.leaf ⟨((6593, 2410, -2326), (-2630,
    545,
    -6890), (-2074, 6970, 1343)), 3, 2, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0406 : BasePool := (.node gPool3p1_pool1_part_0404
    gPool3p1_pool1_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0407 : BasePool := (.leaf ⟨((49, 4610, 5782), (4418, -4655,
    3674), (5930, 3430, -2785)), 3, 2, 16,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0408 : BasePool := (.leaf ⟨((799, 1010, 7282), (-782, 7295,
    -926), (-7310, -670, 895)), 3, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0409 : BasePool := (.node gPool3p1_pool1_part_0407
    gPool3p1_pool1_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0410 : BasePool := (.node gPool3p1_pool1_part_0406
    gPool3p1_pool1_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0411 : BasePool := (.node gPool3p1_pool1_part_0403
    gPool3p1_pool1_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0412 : BasePool := (.node gPool3p1_pool1_part_0396
    gPool3p1_pool1_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0413 : BasePool := (.leaf ⟨((6511, -3010, 1798), (-3298,
    -6545, 986), (1190, -1670,
    -7105)), 3, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0414 : BasePool := (.leaf ⟨((2431, -2890, 6358), (-442,
    6655,
    3194), (-6970, -1430,
    2015)), 3, 2, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0415 : BasePool := (.node gPool3p1_pool1_part_0413
    gPool3p1_pool1_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0416 : BasePool := (.leaf ⟨((6671, -1490, 2822), (-1778,
    3695,
    6154), (-2650,
    -6230, 2975)), 3, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0417 : BasePool := (.leaf ⟨((-3535, 1270, -6370), (6154,
    2975,
    -2822), (2078, -6650,
    -2479)), 3, 3, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0418 : BasePool := (.node gPool3p1_pool1_part_0416
    gPool3p1_pool1_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0419 : BasePool := (.node gPool3p1_pool1_part_0415
    gPool3p1_pool1_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0420 : BasePool := (.leaf ⟨((-5423, -4930, -986), (-4370,
    3905, 4510),
    (-2486, 3890, -5777)), 3, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0421 : BasePool := (.leaf ⟨((-1135, -5930, -4270), (-7126,
    1855, -682),
    (1618, 4010, -5999)), 3, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0422 : BasePool := (.node gPool3p1_pool1_part_0420
    gPool3p1_pool1_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0423 : BasePool := (.leaf ⟨((-5777, -1090, 4486), (530,
    -7295,
    -1090), (4586, -530, 5777)), 3, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0424 : BasePool := (.leaf ⟨((-4961, -5410, 898), (2402,
    -1055,
    6914),
    (-4930, 4930, 2465)), 3, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0425 : BasePool := (.node gPool3p1_pool1_part_0423
    gPool3p1_pool1_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0426 : BasePool := (.node gPool3p1_pool1_part_0422
    gPool3p1_pool1_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0427 : BasePool := (.node gPool3p1_pool1_part_0419
    gPool3p1_pool1_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0428 : BasePool := (.leaf ⟨((6769, 2750, -1142),
    (1358, -5375, -4894), (-2650, 4270, -5425)), 3, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0429 : BasePool := (.leaf ⟨((1777, 6890, 2014),
    (-6890, 1055, 2470), (2014, -2470, 6673)), 3, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0430 : BasePool := (.node gPool3p1_pool1_part_0428
    gPool3p1_pool1_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0431 : BasePool := (.leaf ⟨((-3695, 2270,
    -5990), (2546, -5825, -3778), (-5878, -3950, 2129)), 3, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0432 : BasePool := (.leaf ⟨((-161, 6698,
    3130), (2650, 2975, -6230), (-6902, 986, -2465)), 3, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0433 : BasePool := (.node gPool3p1_pool1_part_0431
    gPool3p1_pool1_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0434 : BasePool := (.node gPool3p1_pool1_part_0430
    gPool3p1_pool1_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0435 : BasePool := (.leaf ⟨((-5185, -170, 5270), (-2602,
    6511,
    -2350), (-4586, -3502, -4625)), 3, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0436 : BasePool := (.leaf ⟨((-4415, 170, -5930), (3382,
    -6001,
    -2690), (-4874, -4318, 3505)), 3, 4, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0437 : BasePool := (.node gPool3p1_pool1_part_0435
    gPool3p1_pool1_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0438 : BasePool := (.leaf ⟨((-5455, 790, -4930), (4838,
    2641,
    -4930), (1234, -6862, -2465)), 3, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0439 : BasePool := (.leaf ⟨((7265, -1370, 170), (842, 5119,
    5270), (-1094, -5158, 5185)), 3, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0440 : BasePool := (.node gPool3p1_pool1_part_0438
    gPool3p1_pool1_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0441 : BasePool := (.node gPool3p1_pool1_part_0437
    gPool3p1_pool1_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0442 : BasePool := (.node gPool3p1_pool1_part_0434
    gPool3p1_pool1_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0443 : BasePool := (.node gPool3p1_pool1_part_0427
    gPool3p1_pool1_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0444 : BasePool := (.node gPool3p1_pool1_part_0412
    gPool3p1_pool1_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0445 : BasePool := (.leaf ⟨((-2737, -3434, -5950), (2134,
    5663, -4250), (6530, -3290,
    -1105)), 3, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0446 : BasePool := (.leaf ⟨((4561, 4802, -3290), (4130,
    -5615,
    -2470), (-4102, -314,
    -6145)), 3, 4, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0447 : BasePool := (.node gPool3p1_pool1_part_0445
    gPool3p1_pool1_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0448 : BasePool := (.leaf ⟨((3857, 5974, 2030), (-6026,
    4193,
    -890), (-1870,
    -1190, 7055)), 3, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0449 : BasePool := (.leaf ⟨((-2975, 4250, -5270), (4022,
    -3521, -5110), (-5446,
    -4922, -895)), 3, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0450 : BasePool := (.node gPool3p1_pool1_part_0448
    gPool3p1_pool1_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0451 : BasePool := (.node gPool3p1_pool1_part_0447
    gPool3p1_pool1_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0452 : BasePool := (.leaf ⟨((6641, -638, -3190), (2750,
    4975,
    4730), (1738, -5434, 4705)), 3, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0453 : BasePool := (.leaf ⟨((4895, -3410, 4370), (-5518,
    -3551,
    3410), (526, -5518, -4895)), 3, 4, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0454 : BasePool := (.node gPool3p1_pool1_part_0452
    gPool3p1_pool1_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0455 : BasePool := (.leaf ⟨((-5665, -4730, 470), (-4118,
    5249, 3190), (-2374, 2182, -6655)), 3, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0456 : BasePool := (.leaf ⟨((-1855, -5510, -4570), (5642,
    -4031, 2570), (-4406, -2842, 5215)), 3, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0457 : BasePool := (.node gPool3p1_pool1_part_0455
    gPool3p1_pool1_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0458 : BasePool := (.node gPool3p1_pool1_part_0454
    gPool3p1_pool1_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0459 : BasePool := (.node gPool3p1_pool1_part_0451
    gPool3p1_pool1_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0460 : BasePool := (.leaf ⟨((3793,
    6326, -530), (2774, -2207, -6490), (-5710, 3130, -3505)), 3, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0461 : BasePool := (.leaf ⟨((-6001,
    -782, 4250), (-3730, -2735, -5770), (2182, -6826, 1825)), 3, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0462 : BasePool := (.node gPool3p1_pool1_part_0460
    gPool3p1_pool1_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0463 : BasePool := (.leaf ⟨((-5473, 2914, -4030), (-2914,
    2977, 6110), (4030, 6110, -1055)), 3, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0464 : BasePool := (.leaf ⟨((3247, 6554, 1090), (4454,
    -1247,
    -5770), (-4930, 3190, -4495)), 3, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0465 : BasePool := (.node gPool3p1_pool1_part_0463
    gPool3p1_pool1_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0466 : BasePool := (.node gPool3p1_pool1_part_0462
    gPool3p1_pool1_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0467 : BasePool := (.leaf ⟨((145, -4930, -5510), (3950,
    -4607,
    4226), (-6250, -3026, 2543)), 3, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0468 : BasePool := (.leaf ⟨((-5105, 4250, 3250), (1450,
    5423,
    -4814), (-5150, -2686, -4577)), 3, 6, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0469 : BasePool := (.node gPool3p1_pool1_part_0467
    gPool3p1_pool1_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0470 : BasePool := (.leaf ⟨((-5215, -4406, -2842), (4570,
    -1855, -5510), (2570, -5642, 4031)), 3, 6, 5,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0471 : BasePool := (.leaf ⟨((-5105, 3170, -4310), (5150,
    1297,
    -5146), (-1450, -6554, -3103)), 3, 6, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0472 : BasePool := (.node gPool3p1_pool1_part_0470
    gPool3p1_pool1_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0473 : BasePool := (.node gPool3p1_pool1_part_0469
    gPool3p1_pool1_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0474 : BasePool := (.node gPool3p1_pool1_part_0466
    gPool3p1_pool1_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0475 : BasePool := (.node gPool3p1_pool1_part_0459
    gPool3p1_pool1_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0476 : BasePool := (.leaf ⟨((-6545, -2890, 1870), (3430,
    -5137, 4066),
    (-290, 4466, 5887)), 3, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0477 : BasePool := (.leaf ⟨((-1615, -6698, -2686), (2330,
    -3089, 6302), (-6830,
    530, 2785)), 3, 6, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0478 : BasePool := (.node gPool3p1_pool1_part_0476
    gPool3p1_pool1_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0479 : BasePool := (.leaf ⟨((6305, 3730, 1010), (-3170,
    3887,
    5434), (2210,
    -5066, 4913)), 3, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0480 : BasePool := (.leaf ⟨((-4415, -4846, -3422), (-1870,
    5185, -4930), (5630,
    -2078, -4321)), 3, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0481 : BasePool := (.node gPool3p1_pool1_part_0479
    gPool3p1_pool1_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0482 : BasePool := (.node gPool3p1_pool1_part_0478
    gPool3p1_pool1_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0483 : BasePool := (.leaf ⟨((-7295, -70, 1210), (1210,
    -847,
    7246),
    (70, 7346, 847)), 3, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0484 : BasePool := (.leaf ⟨((6545, -470, 3410), (-1190,
    -7183,
    1294), (3230,
    -1694, -6433)), 3, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0485 : BasePool := (.node gPool3p1_pool1_part_0483
    gPool3p1_pool1_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0486 : BasePool := (.leaf ⟨((-5185, 4702, -2386), (1870,
    -1489, -6998),
    (-4930, -5510, -145)), 3, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0487 : BasePool := (.leaf ⟨((-1615, -6698, -2686), (6970,
    -2161, 1198),
    (-1870, -2270, 6785)), 3, 6, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0488 : BasePool := (.node gPool3p1_pool1_part_0486
    gPool3p1_pool1_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0489 : BasePool := (.node gPool3p1_pool1_part_0485
    gPool3p1_pool1_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0490 : BasePool := (.node gPool3p1_pool1_part_0482
    gPool3p1_pool1_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0491 : BasePool := (.leaf ⟨((-2975, -3394, -5858),
    (-3230, 6335, -2030), (5950, 1742, -4031)), 3, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0492 : BasePool := (.leaf ⟨((7395, 0, 0), (0, 7395, 0),
    (0, 0, 7395)), 0, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0493 : BasePool := (.node gPool3p1_pool1_part_0491
    gPool3p1_pool1_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0494 : BasePool := (.leaf ⟨((-3915, 5220, 3480), (5220,
    435,
    5220), (3480,
    5220, -3915)), 0, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0495 : BasePool := (.leaf ⟨((-3915, -3480, 5220), (-3480,
    -3915, -5220), (5220,
    -5220, 435)), 0, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0496 : BasePool := (.node gPool3p1_pool1_part_0494
    gPool3p1_pool1_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0497 : BasePool := (.node gPool3p1_pool1_part_0493
    gPool3p1_pool1_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0498 : BasePool := (.leaf ⟨((-5423, 4930, 986), (-986,
    -2465,
    6902),
    (4930, 4930, 2465)), 2, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0499 : BasePool := (.leaf ⟨((5355, 0, 5100), (0, -7395, 0),
    (5100, 0, -5355)),
    0, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0500 : BasePool := (.node gPool3p1_pool1_part_0498
    gPool3p1_pool1_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0501 : BasePool := (.leaf ⟨((765, -4080, -6120), (-4080,
    -5355, 3060), (-6120, 3060,
    -2805)), 0, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0502 : BasePool := (.leaf ⟨((-4495, 3190, -4930), (-5510,
    -145, 4930), (2030, 6670,
    2465)), 3, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0503 : BasePool := (.node gPool3p1_pool1_part_0501
    gPool3p1_pool1_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0504 : BasePool := (.node gPool3p1_pool1_part_0500
    gPool3p1_pool1_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0505 : BasePool := (.node gPool3p1_pool1_part_0497
    gPool3p1_pool1_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0506 : BasePool := (.node gPool3p1_pool1_part_0490
    gPool3p1_pool1_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0507 : BasePool := (.node gPool3p1_pool1_part_0475
    gPool3p1_pool1_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0508 : BasePool := (.node gPool3p1_pool1_part_0444
    gPool3p1_pool1_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0509 : BasePool := (.node gPool3p1_pool1_part_0381
    gPool3p1_pool1_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p1_pool1_part_0510 : BasePool := (.node gPool3p1_pool1_part_0254
    gPool3p1_pool1_part_0509)

/-- Generated certificate root. -/
noncomputable def pool1 : BasePool := gPool3p1_pool1_part_0510

theorem pool1_ok : poolValid 17 29 dirs17 dirs29 pool1 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
