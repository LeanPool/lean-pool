/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p11 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool11` for the quad geo pool3p11 case. -/
noncomputable abbrev gPool3p11_pool11_part_0000 : BasePool := (.leaf ⟨((-4031, 2030, 5858), (-5858,
    -3535, -2806), (2030, -6170, 3535)), 4, 3, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0001 : BasePool := (.leaf ⟨((4033, 5990, -1594), (4730,
    -1745,
    5410), (4006, -3970, -4783)), 4, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0002 : BasePool := (.node gPool3p11_pool11_part_0000
    gPool3p11_pool11_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0003 : BasePool := (.leaf ⟨((-6001, -4250, -782), (2182,
    -1825, -6826), (3730, -5770, 2735)), 4, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0004 : BasePool := (.leaf ⟨((-2767, -6770, -1094),
    (-1490,
    1745, -7030), (6694, -2410, -2017)), 4, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0005 : BasePool := (.node gPool3p11_pool11_part_0003
    gPool3p11_pool11_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0006 : BasePool := (.node gPool3p11_pool11_part_0002
    gPool3p11_pool11_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0007 : BasePool := (.leaf ⟨((-559, -5630,
    4762), (7138, 785, 1766), (-1850, 4730, 5375)), 4, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0008 : BasePool := (.leaf ⟨((2015, 6370, -3170),
    (5326, -3535, -3718), (-4718, -1270, -5551)), 4, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0009 : BasePool := (.node gPool3p11_pool11_part_0007
    gPool3p11_pool11_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0010 : BasePool := (.leaf ⟨((-6463, 2410,
    -2666), (-950, 4145, 6050), (3466, 5630, -3313)), 4, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0011 : BasePool := (.leaf ⟨((5185, -670, -5230),
    (3026, 6385, 2182), (4318, -3670, 4751)), 4, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0012 : BasePool := (.node gPool3p11_pool11_part_0010
    gPool3p11_pool11_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0013 : BasePool := (.node gPool3p11_pool11_part_0009
    gPool3p11_pool11_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0014 : BasePool := (.node gPool3p11_pool11_part_0006
    gPool3p11_pool11_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0015 : BasePool := (.leaf ⟨((-5711, -4102, -2290),
    (-4250,
    2975, 5270), (-2002, 5386, -4655)), 4, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0016 : BasePool := (.leaf ⟨((6545, 2890, 1870), (2422,
    -6721, 1910), (2446, -1078, -6895)), 4, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0017 : BasePool := (.node gPool3p11_pool11_part_0015
    gPool3p11_pool11_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0018 : BasePool := (.leaf ⟨((3377, 5614, 3430), (2114,
    -4577, 5410), (6230, -1490, -3695)), 4, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0019 : BasePool := (.leaf ⟨((7105,
    1610, -1270), (-1798, 2689, -6650), (-986, 6698, 2975)), 4, 4, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0020 : BasePool := (.node gPool3p11_pool11_part_0018
    gPool3p11_pool11_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0021 : BasePool := (.node gPool3p11_pool11_part_0017
    gPool3p11_pool11_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0022 : BasePool := (.leaf ⟨((6641, -638, 3190), (2750,
    4975,
    -4730), (-1738, 5434, 4705)), 4, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0023 : BasePool := (.leaf ⟨((2305,
    4010, -5770), (-6442, 3631, -50), (2806, 5042, 4625)), 4, 4, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0024 : BasePool := (.node gPool3p11_pool11_part_0022
    gPool3p11_pool11_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0025 : BasePool := (.leaf ⟨((5551,
    -3718, 3170), (1270, -3535, -6370), (4718, 5326, -2015)), 4, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0026 : BasePool := (.leaf ⟨((5311, 5102,
    -670), (3950, -3425, 5230), (3298, -4114, -5185)), 4, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0027 : BasePool := (.node gPool3p11_pool11_part_0025
    gPool3p11_pool11_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0028 : BasePool := (.node gPool3p11_pool11_part_0024
    gPool3p11_pool11_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0029 : BasePool := (.node gPool3p11_pool11_part_0021
    gPool3p11_pool11_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0030 : BasePool := (.node gPool3p11_pool11_part_0014
    gPool3p11_pool11_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0031 : BasePool := (.leaf ⟨((-6767, 2906, -670), (2806,
    6767, 1010), (1010, 670, -7295)), 4, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0032 : BasePool := (.leaf ⟨((3233, 106, -6650), (5306,
    4417,
    2650), (4010, -5930, 1855)), 4, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0033 : BasePool := (.node gPool3p11_pool11_part_0031
    gPool3p11_pool11_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0034 : BasePool := (.leaf ⟨((-5215, -3434, -3962),
    (-2570,
    6545, -2290), (4570, -238, -5809)), 4, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0035 : BasePool := (.leaf ⟨((5185, -3298, -4114), (3970,
    6239, 2), (3470, -2210, 6145)), 4, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0036 : BasePool := (.node gPool3p11_pool11_part_0034
    gPool3p11_pool11_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0037 : BasePool := (.node gPool3p11_pool11_part_0033
    gPool3p11_pool11_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0038 : BasePool := (.leaf ⟨((-3505, -4874, 4318), (5930,
    -4415, -170), (2690, 3382, 6001)), 4, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0039 : BasePool := (.leaf ⟨((-2735, -6334, -2662), (3730,
    -3775, 5150), (-5770, 562, 4591)), 4, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0040 : BasePool := (.node gPool3p11_pool11_part_0038
    gPool3p11_pool11_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0041 : BasePool := (.leaf ⟨((5455, -4954, -622), (170,
    1105,
    -7310), (4990, 5378, 929)), 4, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0042 : BasePool := (.leaf ⟨((335, 2602, -6914), (-7030,
    2239, 502), (2270, 6550, 2575)), 4, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0043 : BasePool := (.node gPool3p11_pool11_part_0041
    gPool3p11_pool11_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0044 : BasePool := (.node gPool3p11_pool11_part_0040
    gPool3p11_pool11_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0045 : BasePool := (.node gPool3p11_pool11_part_0037
    gPool3p11_pool11_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0046 : BasePool := (.leaf ⟨((5185, 4454, 2822), (-2630,
    5615, -4030), (-4570, 1822, 5521)), 4, 5,
    11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0047 : BasePool := (.leaf ⟨((7105, 50, -2050), (-290,
    7343,
    -826), (2030, 874, 7057)), 4, 5, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0048 : BasePool := (.node gPool3p11_pool11_part_0046
    gPool3p11_pool11_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0049 : BasePool := (.leaf ⟨((3505, 1406, -6358), (530,
    7135,
    1870), (6490, -1342, 3281)), 4, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0050 : BasePool := (.leaf ⟨((5185, 3026, -4318), (3970,
    1745, 5990), (3470, -6518, -401)), 4, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0051 : BasePool := (.node gPool3p11_pool11_part_0049
    gPool3p11_pool11_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0052 : BasePool := (.node gPool3p11_pool11_part_0048
    gPool3p11_pool11_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0053 : BasePool := (.leaf ⟨((-1745, -5410, 4730), (3970,
    -4783, -4006), (5990, 1594, 4033)), 4, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0054 : BasePool := (.leaf ⟨((-2095, -6854, 1822), (5930,
    -2735, -3470), (3890, 478, 6271)), 4, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0055 : BasePool := (.node gPool3p11_pool11_part_0053
    gPool3p11_pool11_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0056 : BasePool := (.leaf ⟨((-7135, 1342, -1406), (1870,
    3281, -6358), (-530, -6490, -3505)), 4, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0057 : BasePool := (.leaf ⟨((2255, 2578, -6554), (-1010,
    6929, 2378), (6970, 170, 2465)), 4, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0058 : BasePool := (.node gPool3p11_pool11_part_0056
    gPool3p11_pool11_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0059 : BasePool := (.node gPool3p11_pool11_part_0055
    gPool3p11_pool11_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0060 : BasePool := (.node gPool3p11_pool11_part_0052
    gPool3p11_pool11_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0061 : BasePool := (.node gPool3p11_pool11_part_0045
    gPool3p11_pool11_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0062 : BasePool := (.node gPool3p11_pool11_part_0030
    gPool3p11_pool11_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0063 : BasePool := (.leaf ⟨((2735, 478, -6854), (3470,
    6271,
    1822), (5930,
    -3890, 2095)), 4, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0064 : BasePool := (.leaf ⟨((4705, 4730, -3190), (3190,
    1247, 6554), (4730, -5546,
    -1247)), 4, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0065 : BasePool := (.node gPool3p11_pool11_part_0063
    gPool3p11_pool11_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0066 : BasePool := (.leaf ⟨((5345, 3262, 3934), (3010,
    2591,
    -6238), (-4130, 6110,
    545)), 4, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0067 : BasePool := (.leaf ⟨((2255, 4990, -4970), (1870,
    4607, 5474), (6790, -2926, 143)), 4,
    6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0068 : BasePool := (.node gPool3p11_pool11_part_0066
    gPool3p11_pool11_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0069 : BasePool := (.node gPool3p11_pool11_part_0065
    gPool3p11_pool11_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0070 : BasePool := (.leaf ⟨((7105, 1982, -526), (-290,
    2849,
    6818), (2030, -6530,
    2815)), 4, 6, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0071 : BasePool := (.leaf ⟨((1105, 7250, 950), (2210,
    -1247,
    6946), (6970, -754, -2353)),
    4, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0072 : BasePool := (.node gPool3p11_pool11_part_0070
    gPool3p11_pool11_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0073 : BasePool := (.leaf ⟨((6545, -1670, 3010), (2890,
    -847, -6754), (1870, 7154, -97)),
    4, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0074 : BasePool := (.leaf ⟨((7105, 290, 2030), (290,
    7105,
    -2030), (-2030, 2030, 6815)), 4, 0, 13,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0075 : BasePool := (.node gPool3p11_pool11_part_0073
    gPool3p11_pool11_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0076 : BasePool := (.node gPool3p11_pool11_part_0072
    gPool3p11_pool11_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0077 : BasePool := (.node gPool3p11_pool11_part_0069
    gPool3p11_pool11_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0078 : BasePool := (.leaf ⟨((-6525, 2088, 2784), (-3480,
    -3915, -5220), (0, -5916,
    4437)), 0, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0079 : BasePool := (.leaf ⟨((-6525, 0, 3480), (2784,
    -4437,
    5220), (2088, 5916, 3915)), 0,
    4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0080 : BasePool := (.node gPool3p11_pool11_part_0078
    gPool3p11_pool11_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0081 : BasePool := (.leaf ⟨((5355, 4080, 3060), (-4896,
    5355, 1428), (-1428, -3060, 6579)), 0,
    3, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0082 : BasePool := (.leaf ⟨((-765, 6120, -4080), (408,
    4131,
    6120), (7344, 408, -765)), 0, 4, 0,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0083 : BasePool := (.node gPool3p11_pool11_part_0081
    gPool3p11_pool11_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0084 : BasePool := (.node gPool3p11_pool11_part_0080
    gPool3p11_pool11_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0085 : BasePool := (.leaf ⟨((-765, -6936, 2448), (6120,
    765,
    4080), (-4080, 2448, 5661)), 0,
    6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0086 : BasePool := (.leaf ⟨((1615, -5270, 4930), (6698,
    2975, 986), (-2686, 4250, 5423)), 1, 3, 0,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0087 : BasePool := (.node gPool3p11_pool11_part_0085
    gPool3p11_pool11_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0088 : BasePool := (.leaf ⟨((-3285, 4080, -5220), (-6480,
    -765, 3480), (1380, 6120, 3915)), 0, 0, 2,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0089 : BasePool := (.leaf ⟨((2325, 0, -7020), (0, 7395,
    0),
    (7020, 0, 2325)), 0, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0090 : BasePool := (.node gPool3p11_pool11_part_0088
    gPool3p11_pool11_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0091 : BasePool := (.node gPool3p11_pool11_part_0087
    gPool3p11_pool11_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0092 : BasePool := (.node gPool3p11_pool11_part_0084
    gPool3p11_pool11_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0093 : BasePool := (.node gPool3p11_pool11_part_0077
    gPool3p11_pool11_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0094 : BasePool := (.leaf ⟨((-4145, -6050, -950), (-1450,
    -145, 7250), (-5950, 4250, -1105)), 1, 0,
    5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0095 : BasePool := (.leaf ⟨((5455, -790, -4930), (3890,
    -3905, 4930), (-3130, -6230, -2465)), 4, 0, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0096 : BasePool := (.node gPool3p11_pool11_part_0094
    gPool3p11_pool11_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0097 : BasePool := (.leaf ⟨((1855, -4570, 5510), (-1870,
    5185, 4930), (-6910, -2630, 145)), 4, 0, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0098 : BasePool := (.leaf ⟨((-2975, 4250, 5270), (6770,
    1825, 2350), (50, 5770, -4625)), 4, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0099 : BasePool := (.node gPool3p11_pool11_part_0097
    gPool3p11_pool11_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0100 : BasePool := (.node gPool3p11_pool11_part_0096
    gPool3p11_pool11_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0101 : BasePool := (.leaf ⟨((7055, 1870, -1190), (1930,
    -7135, 230), (-1090, -530, -7295)), 4, 0,
    9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0102 : BasePool := (.leaf ⟨((1745, -1490, 7030), (-5990,
    3695, 2270), (-3970, -6230, -335)), 4, 0, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0103 : BasePool := (.node gPool3p11_pool11_part_0101
    gPool3p11_pool11_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0104 : BasePool := (.leaf ⟨((-1395, -4500, 5700), (-5700,
    4275, 1980), (-4500, -4020, -4275)), 0, 0,
    5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0105 : BasePool := (.leaf ⟨((-405, -5760, 4620), (-6720,
    2205, 2160), (-3060, -4080, -5355)), 0, 0, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0106 : BasePool := (.node gPool3p11_pool11_part_0104
    gPool3p11_pool11_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0107 : BasePool := (.node gPool3p11_pool11_part_0103
    gPool3p11_pool11_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0108 : BasePool := (.node gPool3p11_pool11_part_0100
    gPool3p11_pool11_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0109 : BasePool := (.leaf ⟨((7245, -1380, 540), (1260,
    7155,
    1380), (-780, -1260,
    7245)), 0, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0110 : BasePool := (.leaf ⟨((2595, 1080, 6840), (3240,
    -6645, -180), (6120, 3060, -2805)),
    0, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0111 : BasePool := (.node gPool3p11_pool11_part_0109
    gPool3p11_pool11_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0112 : BasePool := (.leaf ⟨((-2975, -2822, 6154), (5270,
    -5185, 170), (4250, 4454, 4097)),
    1, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0113 : BasePool := (.leaf ⟨((-1825, 4250, -5770), (-6770,
    -2975, -50), (-2350, 5270, 4625)), 1, 0,
    3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0114 : BasePool := (.node gPool3p11_pool11_part_0112
    gPool3p11_pool11_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0115 : BasePool := (.node gPool3p11_pool11_part_0111
    gPool3p11_pool11_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0116 : BasePool := (.leaf ⟨((-1105, 3290, 6530), (2210,
    -6145, 3470), (6970, 2470, -65)),
    1, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0117 : BasePool := (.leaf ⟨((1615, -1870, 6970), (-2330,
    -6895, -1310), (6830, -1910, -2095)), 3,
    0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0118 : BasePool := (.node gPool3p11_pool11_part_0116
    gPool3p11_pool11_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0119 : BasePool := (.leaf ⟨((1855, -4570, -5510), (-1870,
    5185, -4930), (6910, 2630, 145)), 3,
    0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0120 : BasePool := (.leaf ⟨((-145, -4250, -6050), (-7250,
    -1105, 950), (-1450, 5950, -4145)), 4, 0, 2,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0121 : BasePool := (.node gPool3p11_pool11_part_0119
    gPool3p11_pool11_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0122 : BasePool := (.node gPool3p11_pool11_part_0118
    gPool3p11_pool11_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0123 : BasePool := (.node gPool3p11_pool11_part_0115
    gPool3p11_pool11_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0124 : BasePool := (.node gPool3p11_pool11_part_0108
    gPool3p11_pool11_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0125 : BasePool := (.node gPool3p11_pool11_part_0093
    gPool3p11_pool11_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0126 : BasePool := (.node gPool3p11_pool11_part_0062
    gPool3p11_pool11_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0127 : BasePool := (.leaf ⟨((4895, 5350, 1450), (5150,
    -5105, 1450), (2050, 50, -7105)), 4, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0128 : BasePool := (.leaf ⟨((-2785, -530, -6830), (-5930,
    -3505,
    2690), (-3430, 6490, 895)), 4, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0129 : BasePool := (.node gPool3p11_pool11_part_0127
    gPool3p11_pool11_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0130 : BasePool := (.leaf ⟨((-1615, -5270, 4930), (-4930,
    4495,
    3190), (-5270, -2590, -4495)), 4, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0131 : BasePool := (.leaf ⟨((2595, 6120, 3240), (4968,
    765,
    -5424),
    (-4824, 4080, -3843)), 0, 3, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0132 : BasePool := (.node gPool3p11_pool11_part_0130
    gPool3p11_pool11_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0133 : BasePool := (.node gPool3p11_pool11_part_0129
    gPool3p11_pool11_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0134 : BasePool := (.leaf ⟨((3339, -780, -6552), (780,
    -7245, 1260), (-6552, -1260, -3189)), 0, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0135 : BasePool := (.leaf ⟨((1485, -6732, 2676), (-5580,
    -2805, -3960), (4620, -1224, -5643)), 0, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0136 : BasePool := (.node gPool3p11_pool11_part_0134
    gPool3p11_pool11_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0137 : BasePool := (.leaf ⟨((5355, 5100, 0), (-4500,
    4725, -3480), (-2400, 2520, 6525)), 0, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0138 : BasePool := (.leaf ⟨((5835, 3780, 2520), (-3780,
    6315,
    -720), (-2520, -720, 6915)), 0, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0139 : BasePool := (.node gPool3p11_pool11_part_0137
    gPool3p11_pool11_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0140 : BasePool := (.node gPool3p11_pool11_part_0136
    gPool3p11_pool11_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0141 : BasePool := (.node gPool3p11_pool11_part_0133
    gPool3p11_pool11_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0142 : BasePool := (.leaf ⟨((-435, -7380,
    180), (5220, -435, -5220), (5220, -180, 5235)), 0, 0, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0143 : BasePool := (.leaf ⟨((-3247, 5270, 4046),
    (4454, -1615, 5678), (4930, 4930, -2465)), 1, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0144 : BasePool := (.node gPool3p11_pool11_part_0142
    gPool3p11_pool11_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0145 : BasePool := (.leaf ⟨((6655, 2890, -1430),
    (2290, -6545, -2570), (-2270, 1870, -6785)), 1, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0146 : BasePool := (.leaf ⟨((5665, 1870, -4370),
    (-470, -6545, -3410), (-4730, 2890, -4895)), 1, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0147 : BasePool := (.node gPool3p11_pool11_part_0145
    gPool3p11_pool11_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0148 : BasePool := (.node gPool3p11_pool11_part_0144
    gPool3p11_pool11_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0149 : BasePool := (.leaf ⟨((4945,
    5110, -2030), (-4690, 5345, 2030), (2870, -70, 6815)), 1, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0150 : BasePool := (.leaf ⟨((2095, -5230,
    -4790), (-2570, -5215, 4570), (-6610, 370, -3295)), 3, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0151 : BasePool := (.node gPool3p11_pool11_part_0149
    gPool3p11_pool11_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0152 : BasePool := (.leaf ⟨((-7295,
    230, 1190), (530, 7135, 1870), (-1090, 1930, -7055)), 4, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0153 : BasePool := (.leaf ⟨((-2997, 5220,
    4296), (5796, -435, 4572), (3480, 5220, -3915)), 0, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0154 : BasePool := (.node gPool3p11_pool11_part_0152
    gPool3p11_pool11_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0155 : BasePool := (.node gPool3p11_pool11_part_0151
    gPool3p11_pool11_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0156 : BasePool := (.node gPool3p11_pool11_part_0148
    gPool3p11_pool11_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0157 : BasePool := (.node gPool3p11_pool11_part_0141
    gPool3p11_pool11_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0158 : BasePool := (.leaf ⟨((6525, 2520, -2400), (2088,
    -6915, -1584), (-2784, 720, -6813)), 0, 3, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0159 : BasePool := (.leaf ⟨((-1077, 3780, -6264), (-7236,
    -1485, 348), (-1080, 6180, 3915)), 0, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0160 : BasePool := (.node gPool3p11_pool11_part_0158
    gPool3p11_pool11_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0161 : BasePool := (.leaf ⟨((3213, -3060, 5916), (2484,
    6645, 2088), (-6180, 1080, 3915)), 0, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0162 : BasePool := (.leaf ⟨((5235, 5220, -180), (-4284,
    4437, 4080), (2988, -2784, 6165)), 0, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0163 : BasePool := (.node gPool3p11_pool11_part_0161
    gPool3p11_pool11_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0164 : BasePool := (.node gPool3p11_pool11_part_0160
    gPool3p11_pool11_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0165 : BasePool := (.leaf ⟨((4971, 5472, -180), (-5328,
    4779, -1860), (-1260, 1380, 7155)), 0, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0166 : BasePool := (.leaf ⟨((1395, -4212, -5916), (7020,
    2325, 0), (1860, -5616, 4437)), 0, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0167 : BasePool := (.node gPool3p11_pool11_part_0165
    gPool3p11_pool11_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0168 : BasePool := (.leaf ⟨((2805, 1224, 6732), (-6840,
    693,
    2724), (-180, -7260, 1395)), 0, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0169 : BasePool := (.leaf ⟨((1035,
    456, 7308), (7320, 117, -1044), (-180, 7380, -435)), 0, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0170 : BasePool := (.node gPool3p11_pool11_part_0168
    gPool3p11_pool11_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0171 : BasePool := (.node gPool3p11_pool11_part_0167
    gPool3p11_pool11_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0172 : BasePool := (.node gPool3p11_pool11_part_0164
    gPool3p11_pool11_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0173 : BasePool := (.leaf ⟨((-1485, -7236, -348), (3780,
    -1077, 6264), (-6180, 1080, 3915)), 0, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0174 : BasePool := (.leaf ⟨((-6525, -3432, 576), (-3480,
    6435, -1080), (0, -1224, -7293)), 0, 6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0175 : BasePool := (.node gPool3p11_pool11_part_0173
    gPool3p11_pool11_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0176 : BasePool := (.leaf ⟨((3915, -5724, -2568), (-5220,
    -1293, -5076), (3480, 4500, -4725)), 0, 6, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0177 : BasePool := (.leaf ⟨((1245, -2520, -6840), (6120,
    4131, -408), (3960, -5592, 2781)), 0, 6, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0178 : BasePool := (.node gPool3p11_pool11_part_0176
    gPool3p11_pool11_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0179 : BasePool := (.node gPool3p11_pool11_part_0175
    gPool3p11_pool11_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0180 : BasePool := (.leaf ⟨((-2255, 1870, 6790), (-3374,
    -6545, 682), (6182, -2890, 2849)), 1, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0181 : BasePool := (.leaf ⟨((-2735, 3730, 5770), (782,
    -6001, 4250), (6826, 2182, 1825)), 1, 4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0182 : BasePool := (.node gPool3p11_pool11_part_0180
    gPool3p11_pool11_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0183 : BasePool := (.leaf ⟨((1025, -2674, 6818), (-4270,
    5375, 2750), (-5950, -4318, -799)), 1, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0184 : BasePool := (.leaf ⟨((-1615, 4454, 5678), (-2330,
    5185, -4730), (-6830, -2822, 271)), 1, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0185 : BasePool := (.node gPool3p11_pool11_part_0183
    gPool3p11_pool11_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0186 : BasePool := (.node gPool3p11_pool11_part_0182
    gPool3p11_pool11_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0187 : BasePool := (.node gPool3p11_pool11_part_0179
    gPool3p11_pool11_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0188 : BasePool := (.node gPool3p11_pool11_part_0172
    gPool3p11_pool11_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0189 : BasePool := (.node gPool3p11_pool11_part_0157
    gPool3p11_pool11_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0190 : BasePool := (.leaf ⟨((6895, -350, 2650), (-1870,
    4607, 5474), (-1910,
    -5774, 4207)), 1, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0191 : BasePool := (.leaf ⟨((5215, 4798, -2114), (370,
    -3311, -6602), (-5230, 4550,
    -2575)), 1, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0192 : BasePool := (.node gPool3p11_pool11_part_0190
    gPool3p11_pool11_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0193 : BasePool := (.leaf ⟨((7055, -170, 2210), (-506,
    7055,
    2158), (-2158,
    -2210, 6719)), 3, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0194 : BasePool := (.leaf ⟨((6785, 1198, -2686), (2270,
    2161, 6698), (1870, -6970,
    1615)), 3, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0195 : BasePool := (.node gPool3p11_pool11_part_0193
    gPool3p11_pool11_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0196 : BasePool := (.node gPool3p11_pool11_part_0192
    gPool3p11_pool11_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0197 : BasePool := (.leaf ⟨((-5345, 4970, -1190), (-70,
    -1793, -7174),
    (-5110, -5174, 1343)), 3, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0198 : BasePool := (.leaf ⟨((3695, -2546, -5878), (-2270,
    5825, -3950),
    (5990, 3778, 2129)), 3, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0199 : BasePool := (.node gPool3p11_pool11_part_0197
    gPool3p11_pool11_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0200 : BasePool := (.leaf ⟨((-4945, 5110, 2030), (5110,
    3263, 4234),
    (2030, 4234, -5713)), 3, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0201 : BasePool := (.leaf ⟨((4415, 5626, -1882), (-170,
    2465, 6970), (5930,
    -4118, 1601)), 3, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0202 : BasePool := (.node gPool3p11_pool11_part_0200
    gPool3p11_pool11_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0203 : BasePool := (.node gPool3p11_pool11_part_0199
    gPool3p11_pool11_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0204 : BasePool := (.node gPool3p11_pool11_part_0196
    gPool3p11_pool11_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0205 : BasePool := (.leaf ⟨((-6545, -3298, -986), (-3010,
    6511, -1798), (1670, -1190, -7105)), 3, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0206 : BasePool := (.leaf ⟨((2785, -4522, 5146), (3430,
    5729,
    3178), (-5930, 1190, 4255)), 3, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0207 : BasePool := (.node gPool3p11_pool11_part_0205
    gPool3p11_pool11_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0208 : BasePool := (.leaf ⟨((-1745, 3026, -6518), (3970,
    -5185, -3470), (-5990, -4318, -401)), 3, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0209 : BasePool := (.leaf ⟨((-6815, -1666, 2338), (-2030,
    7055, -890), (-2030, -1462, -6959)), 3, 6, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0210 : BasePool := (.node gPool3p11_pool11_part_0208
    gPool3p11_pool11_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0211 : BasePool := (.node gPool3p11_pool11_part_0207
    gPool3p11_pool11_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0212 : BasePool := (.leaf ⟨((-6385, -3026,
    -2182), (670, -5185, 5230), (-3670, 4318, 4751)), 3, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0213 : BasePool := (.leaf ⟨((-1105, -2210,
    -6970), (7250, -1247, -754), (-950, -6946, 2353)), 3, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0214 : BasePool := (.node gPool3p11_pool11_part_0212
    gPool3p11_pool11_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0215 : BasePool := (.leaf ⟨((6929, -170,
    2578), (-2378, 2465, 6554), (-1010, -6970, 2255)), 4, 3, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0216 : BasePool := (.leaf ⟨((-1825, -6770,
    2350), (2066, 1825, 6862), (-6862, 2350, 1441)), 4, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0217 : BasePool := (.node gPool3p11_pool11_part_0215
    gPool3p11_pool11_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0218 : BasePool := (.node gPool3p11_pool11_part_0214
    gPool3p11_pool11_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0219 : BasePool := (.node gPool3p11_pool11_part_0211
    gPool3p11_pool11_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0220 : BasePool := (.node gPool3p11_pool11_part_0204
    gPool3p11_pool11_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0221 : BasePool := (.leaf ⟨((49, 5930, 4418), (-5782,
    2785,
    -3674), (-4610, -3430, 4655)), 4, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0222 : BasePool := (.leaf ⟨((-2815, 3670, 5770), (-2294,
    -6385, 2942), (6442, -670, 3569)), 4, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0223 : BasePool := (.node gPool3p11_pool11_part_0221
    gPool3p11_pool11_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0224 : BasePool := (.leaf ⟨((6257, -350, -3926), (3730,
    -1855, 6110), (-1274, -7150, -1393)), 4, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0225 : BasePool := (.leaf ⟨((-3631, 2158, 6070), (-6110,
    1055, -4030), (-2042, -6994, 1265)), 4, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0226 : BasePool := (.node gPool3p11_pool11_part_0224
    gPool3p11_pool11_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0227 : BasePool := (.node gPool3p11_pool11_part_0223
    gPool3p11_pool11_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0228 : BasePool := (.leaf ⟨((-1855, -5510, 4570), (5642,
    -4031, -2570), (4406, 2842, 5215)), 4, 4,
    11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0229 : BasePool := (.leaf ⟨((335, 562, 7366), (2270,
    7009,
    -638), (-7030, 2290, 145)), 4, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0230 : BasePool := (.node gPool3p11_pool11_part_0228
    gPool3p11_pool11_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0231 : BasePool := (.leaf ⟨((-6305, 1430, 3590), (-3670,
    -4367, -4706), (1210, -5794, 4433)), 4, 5, 11,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0232 : BasePool := (.leaf ⟨((-1745, -538, 7166), (2410,
    -6991, 62), (6770, 2350, 1825)), 4, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0233 : BasePool := (.node gPool3p11_pool11_part_0231
    gPool3p11_pool11_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0234 : BasePool := (.node gPool3p11_pool11_part_0230
    gPool3p11_pool11_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0235 : BasePool := (.node gPool3p11_pool11_part_0227
    gPool3p11_pool11_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0236 : BasePool := (.leaf ⟨((4705, -1738, -5434), (3190,
    6641, 638), (4730, -2750, 4975)),
    4, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0237 : BasePool := (.leaf ⟨((-385, -4046, 6178), (-6670,
    -2465, -2030), (3170, -5678, -3521)), 4,
    6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0238 : BasePool := (.node gPool3p11_pool11_part_0236
    gPool3p11_pool11_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0239 : BasePool := (.leaf ⟨((-4975, 2134, 5038), (-4730,
    1745, -5410), (-2750, -6862, 191)),
    4, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0240 : BasePool := (.leaf ⟨((7105, -2050, 50), (2030,
    7057,
    874), (-290, -826, 7343)), 4, 6, 9,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0241 : BasePool := (.node gPool3p11_pool11_part_0239
    gPool3p11_pool11_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0242 : BasePool := (.node gPool3p11_pool11_part_0238
    gPool3p11_pool11_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0243 : BasePool := (.leaf ⟨((-1025, 2198, 6986), (3850,
    -5839, 2402), (6230, 3970, -335)),
    4, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0244 : BasePool := (.leaf ⟨((-145, 7366, -638), (-2630,
    545,
    6890), (6910, 362, 2609)), 4, 6, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0245 : BasePool := (.node gPool3p11_pool11_part_0243
    gPool3p11_pool11_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0246 : BasePool := (.leaf ⟨((-3915, 5220, -3480), (5220,
    435, -5220), (-3480, -5220, -3915)), 0, 0,
    10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0247 : BasePool := (.leaf ⟨((-2805, 6120, -3060), (6120,
    765, -4080), (-3060, -4080, -5355)), 0, 0, 0,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0248 : BasePool := (.node gPool3p11_pool11_part_0246
    gPool3p11_pool11_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0249 : BasePool := (.node gPool3p11_pool11_part_0245
    gPool3p11_pool11_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0250 : BasePool := (.node gPool3p11_pool11_part_0242
    gPool3p11_pool11_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0251 : BasePool := (.node gPool3p11_pool11_part_0235
    gPool3p11_pool11_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0252 : BasePool := (.node gPool3p11_pool11_part_0220
    gPool3p11_pool11_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0253 : BasePool := (.node gPool3p11_pool11_part_0189
    gPool3p11_pool11_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0254 : BasePool := (.node gPool3p11_pool11_part_0126
    gPool3p11_pool11_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0255 : BasePool := (.leaf ⟨((7055, -1190, 1870),
    (1870, 6545, -2890), (-1190, 3230, 6545)), 4, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0256 : BasePool := (.leaf ⟨((1105, 4250, -5950), (5950,
    2975, 3230), (4250, -5270, -2975)), 4, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0257 : BasePool := (.node gPool3p11_pool11_part_0255
    gPool3p11_pool11_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0258 : BasePool := (.leaf ⟨((5355, -4080, 3060), (4896,
    5355, -1428), (-1428, 3060, 6579)), 0, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0259 : BasePool := (.leaf ⟨((-4495, -4930, -3190), (2030,
    2465,
    -6670), (5510, -4930, -145)), 1, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0260 : BasePool := (.node gPool3p11_pool11_part_0258
    gPool3p11_pool11_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0261 : BasePool := (.node gPool3p11_pool11_part_0257
    gPool3p11_pool11_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0262 : BasePool := (.leaf ⟨((3857, -5510, 3074),
    (-2030, -4495, -5510), (5974, 2030, -3857)), 3, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0263 : BasePool := (.leaf ⟨((2465, 2030, -6670),
    (-986, 7105, 1798), (6902, 290, 2639)), 1, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0264 : BasePool := (.node gPool3p11_pool11_part_0262
    gPool3p11_pool11_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0265 : BasePool := (.leaf ⟨((-6165, -4080, 180),
    (720, -765, 7320), (-4020, 6120, 1035)), 0, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0266 : BasePool := (.leaf ⟨((-3915, -1380, -6120), (5220,
    3285, -4080), (3480, -6480, -765)), 0, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0267 : BasePool := (.node gPool3p11_pool11_part_0265
    gPool3p11_pool11_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0268 : BasePool := (.node gPool3p11_pool11_part_0264
    gPool3p11_pool11_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0269 : BasePool := (.node gPool3p11_pool11_part_0261
    gPool3p11_pool11_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0270 : BasePool := (.leaf ⟨((-1105,
    -170, 7310), (-4250, -6001, -782), (5950, -4318, 799)), 3, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0271 : BasePool := (.leaf ⟨((-1105, -7310,
    -170), (-5950, 799, 4318), (-4250, 782, -6001)), 4, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0272 : BasePool := (.node gPool3p11_pool11_part_0270
    gPool3p11_pool11_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0273 : BasePool := (.leaf ⟨((-2465, 986,
    6902), (6670, 2465, 2030), (-2030, 6902, -1711)), 4, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0274 : BasePool := (.leaf ⟨((-5355, -4080, 3060),
    (2160, 2205, 6720), (-4620, 5760, -405)), 0, 0, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0275 : BasePool := (.node gPool3p11_pool11_part_0273
    gPool3p11_pool11_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0276 : BasePool := (.node gPool3p11_pool11_part_0272
    gPool3p11_pool11_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0277 : BasePool := (.leaf ⟨((-4495,
    -3190, -4930), (-1682, -5249, 4930), (-5626, 4118, 2465)), 1, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0278 : BasePool := (.leaf ⟨((-3285,
    -4080, 5220), (6480, -765, 3480), (-1380, 6120, 3915)), 0, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0279 : BasePool := (.node gPool3p11_pool11_part_0277
    gPool3p11_pool11_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0280 : BasePool := (.leaf ⟨((7245,
    1260, 780), (-1380, 7155, 1260), (-540, -1380, 7245)), 0, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0281 : BasePool := (.leaf ⟨((1395, -7020,
    1860), (-7260, -1395, 180), (180, -1860, -7155)), 0, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0282 : BasePool := (.node gPool3p11_pool11_part_0280
    gPool3p11_pool11_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0283 : BasePool := (.node gPool3p11_pool11_part_0279
    gPool3p11_pool11_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0284 : BasePool := (.node gPool3p11_pool11_part_0276
    gPool3p11_pool11_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0285 : BasePool := (.node gPool3p11_pool11_part_0269
    gPool3p11_pool11_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0286 : BasePool := (.leaf ⟨((-545, -7090, 2030), (-2410,
    2095, 6670), (-6970, -170, -2465)), 4, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0287 : BasePool := (.leaf ⟨((-145, -7370, -590), (6670,
    -385, 3170), (-3190, -470, 6655)), 4, 0, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0288 : BasePool := (.node gPool3p11_pool11_part_0286
    gPool3p11_pool11_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0289 : BasePool := (.leaf ⟨((-2805, -3060, 6120), (5580,
    2805, 3960), (-3960, 6120, 1245)), 0, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0290 : BasePool := (.leaf ⟨((405, 7380, -240), (3540,
    -405,
    -6480), (-6480, 240, -3555)), 0, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0291 : BasePool := (.node gPool3p11_pool11_part_0289
    gPool3p11_pool11_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0292 : BasePool := (.node gPool3p11_pool11_part_0288
    gPool3p11_pool11_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0293 : BasePool := (.leaf ⟨((1395, -1860, -7020), (-180,
    -7155, 1860), (-7260, -180, -1395)), 0, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0294 : BasePool := (.leaf ⟨((-145, 2290, -7030), (5510,
    -4655, -1630), (-4930, -5270, -1615)), 3, 0, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0295 : BasePool := (.node gPool3p11_pool11_part_0293
    gPool3p11_pool11_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0296 : BasePool := (.leaf ⟨((2815, 6530, -2030), (-3670,
    3295, 5510), (5770, -1090, 4495)), 3, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0297 : BasePool := (.leaf ⟨((3535, 6170, 2030), (-6370,
    3745, -290), (-1270, -1610, 7105)), 4, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0298 : BasePool := (.node gPool3p11_pool11_part_0296
    gPool3p11_pool11_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0299 : BasePool := (.node gPool3p11_pool11_part_0295
    gPool3p11_pool11_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0300 : BasePool := (.node gPool3p11_pool11_part_0292
    gPool3p11_pool11_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0301 : BasePool := (.leaf ⟨((-6915, 720, 2520), (2448,
    -765,
    6936), (936, 7320, 477)), 0, 3,
    9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0302 : BasePool := (.leaf ⟨((5301, -1380, -4968), (-1380,
    -7245, 540), (-4968, 540, -5451)), 0, 3, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0303 : BasePool := (.node gPool3p11_pool11_part_0301
    gPool3p11_pool11_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0304 : BasePool := (.leaf ⟨((-1025, 3850, -6230), (2198,
    -5839, -3970), (-6986, -2402, -335)), 1, 4,
    6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0305 : BasePool := (.leaf ⟨((1105, -6902, -2414), (-3290,
    1711, -6398), (6530, 2030, -2815)), 1, 6, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0306 : BasePool := (.node gPool3p11_pool11_part_0304
    gPool3p11_pool11_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0307 : BasePool := (.node gPool3p11_pool11_part_0303
    gPool3p11_pool11_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0308 : BasePool := (.leaf ⟨((7055, -890, -2030), (1462,
    6959, 2030), (1666, -2338, 6815)), 4,
    4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0309 : BasePool := (.leaf ⟨((-145, 6910, -2630), (7250,
    -383, -1406), (-1450, -2606, -6767)), 4, 6,
    12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0310 : BasePool := (.node gPool3p11_pool11_part_0308
    gPool3p11_pool11_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0311 : BasePool := (.leaf ⟨((3915, -348, -6264), (5220,
    -3915, 3480), (-3480, -6264, -1827)), 0,
    5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0312 : BasePool := (.leaf ⟨((-435, 7308, 1044), (-5220,
    435,
    -5220), (-5220, -1044, 5133)), 0, 5, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0313 : BasePool := (.node gPool3p11_pool11_part_0311
    gPool3p11_pool11_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0314 : BasePool := (.node gPool3p11_pool11_part_0310
    gPool3p11_pool11_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0315 : BasePool := (.node gPool3p11_pool11_part_0307
    gPool3p11_pool11_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0316 : BasePool := (.node gPool3p11_pool11_part_0300
    gPool3p11_pool11_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0317 : BasePool := (.node gPool3p11_pool11_part_0285
    gPool3p11_pool11_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0318 : BasePool := (.leaf ⟨((765, 6120, 4080), (-3480,
    3915,
    -5220),
    (-6480, -1380, 3285)), 0, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0319 : BasePool := (.leaf ⟨((4879, -4522, 3230), (4522,
    5729, 1190), (-3230,
    1190, 6545)), 4, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0320 : BasePool := (.node gPool3p11_pool11_part_0318
    gPool3p11_pool11_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0321 : BasePool := (.leaf ⟨((2255, -4310, 5570), (-4990,
    -5105, -1930),
    (4970, -3170, -4465)), 3, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0322 : BasePool := (.leaf ⟨((-2975, 5270, 4250), (50,
    -4625,
    5770), (6770,
    2350, 1825)), 4, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0323 : BasePool := (.node gPool3p11_pool11_part_0321
    gPool3p11_pool11_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0324 : BasePool := (.node gPool3p11_pool11_part_0320
    gPool3p11_pool11_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0325 : BasePool := (.leaf ⟨((-1995, 5688, 4284), (2520,
    4725,
    -5100), (-6660, 84, -3213)), 0, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0326 : BasePool := (.leaf ⟨((-145, -3422, -6554), (-5510,
    -4321,
    2378), (-4930, 4930, -2465)), 4, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0327 : BasePool := (.node gPool3p11_pool11_part_0325
    gPool3p11_pool11_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0328 : BasePool := (.leaf ⟨((-3285, 1380, -6480), (-5220,
    3915, 3480), (4080, 6120, -765)), 0, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0329 : BasePool := (.leaf ⟨((1615, 1258, -7106), (6970,
    1615,
    1870), (1870, -7106, -833)), 1, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0330 : BasePool := (.node gPool3p11_pool11_part_0328
    gPool3p11_pool11_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0331 : BasePool := (.node gPool3p11_pool11_part_0327
    gPool3p11_pool11_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0332 : BasePool := (.node gPool3p11_pool11_part_0324
    gPool3p11_pool11_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0333 : BasePool := (.leaf ⟨((3745, 5270,
    -3590), (-3970, 5185, 3470), (4990, 170, 5455)), 3, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0334 : BasePool := (.leaf ⟨((-1825, -4250, 5770),
    (6770, -2975, -50), (2350, 5270, 4625)), 4, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0335 : BasePool := (.node gPool3p11_pool11_part_0333
    gPool3p11_pool11_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0336 : BasePool := (.leaf ⟨((2421, -6120, 3372),
    (-6840, -2805, -180), (1428, -3060, -6579)), 0, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0337 : BasePool := (.leaf ⟨((-4851, -3132, 4620),
    (2268, -6699, -2160), (5100, 0, 5355)), 0, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0338 : BasePool := (.node gPool3p11_pool11_part_0336
    gPool3p11_pool11_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0339 : BasePool := (.node gPool3p11_pool11_part_0335
    gPool3p11_pool11_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0340 : BasePool := (.leaf ⟨((-3915, -4572,
    4296), (-5220, -435, -5220), (3480, -5796, -2997)), 0, 6, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0341 : BasePool := (.leaf ⟨((-1, 1118, 7310),
    (-7310, 1105, -170), (-1118, -7226, 1105)), 1, 4, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0342 : BasePool := (.node gPool3p11_pool11_part_0340
    gPool3p11_pool11_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0343 : BasePool := (.leaf ⟨((145, -4930,
    -5510), (-2386, 5185, -4702), (6998, 1870, -1489)), 3, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0344 : BasePool := (.leaf ⟨((-5665, -4730, 470),
    (1126, -625, 7282), (-4618, 5650, 1199)), 3, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0345 : BasePool := (.node gPool3p11_pool11_part_0343
    gPool3p11_pool11_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0346 : BasePool := (.node gPool3p11_pool11_part_0342
    gPool3p11_pool11_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0347 : BasePool := (.node gPool3p11_pool11_part_0339
    gPool3p11_pool11_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0348 : BasePool := (.node gPool3p11_pool11_part_0332
    gPool3p11_pool11_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0349 : BasePool := (.leaf ⟨((3103, -1450, -6554), (-4310,
    5105, -3170), (5146, 5150, 1297)), 3, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0350 : BasePool := (.leaf ⟨((4625, -4586, -3502), (-5270,
    -5185, -170), (-2350, 2602, -6511)), 3, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0351 : BasePool := (.node gPool3p11_pool11_part_0349
    gPool3p11_pool11_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0352 : BasePool := (.leaf ⟨((4145, 4390, -4270), (-1450,
    5713, 4466), (5950, -1666, 4063)), 3, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0353 : BasePool := (.leaf ⟨((1489, -1870, 6998), (-4702,
    5185, 2386), (-5510, -4930, -145)), 4, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0354 : BasePool := (.node gPool3p11_pool11_part_0352
    gPool3p11_pool11_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0355 : BasePool := (.node gPool3p11_pool11_part_0351
    gPool3p11_pool11_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0356 : BasePool := (.leaf ⟨((2465, -6902, 986), (4930,
    2465,
    4930), (-4930, -986, 5423)), 3, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0357 : BasePool := (.leaf ⟨((1827, -3480, 6264), (6264,
    3915, 348), (-3480, 5220, 3915)), 0, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0358 : BasePool := (.node gPool3p11_pool11_part_0356
    gPool3p11_pool11_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0359 : BasePool := (.leaf ⟨((-145, 3190, 6670), (-7250,
    1247, -754), (-1450, -6554, 3103)), 4, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0360 : BasePool := (.leaf ⟨((2737, -6766, 1190), (5950,
    2975, 3230), (-3434, -238, 6545)), 4, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0361 : BasePool := (.node gPool3p11_pool11_part_0359
    gPool3p11_pool11_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0362 : BasePool := (.node gPool3p11_pool11_part_0358
    gPool3p11_pool11_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0363 : BasePool := (.node gPool3p11_pool11_part_0355
    gPool3p11_pool11_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0364 : BasePool := (.leaf ⟨((1247, 754, -7250), (-6554,
    -3103, -1450), (-3190, 6670, 145)), 4, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0365 : BasePool := (.leaf ⟨((3185, -230, 6670), (6670,
    -145,
    -3190), (230, 7390, 145)), 4, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0366 : BasePool := (.node gPool3p11_pool11_part_0364
    gPool3p11_pool11_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0367 : BasePool := (.leaf ⟨((-765, 6936, -2448), (-6120,
    765, 4080), (4080, 2448, 5661)), 0, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0368 : BasePool := (.leaf ⟨((-5355, 3060, -4080), (-4620,
    -405, 5760), (2160, 6720, 2205)), 0, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0369 : BasePool := (.node gPool3p11_pool11_part_0367
    gPool3p11_pool11_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0370 : BasePool := (.node gPool3p11_pool11_part_0366
    gPool3p11_pool11_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0371 : BasePool := (.leaf ⟨((2431, -4250, 5542), (6970,
    1105, -2210), (442, 5950, 4369)), 1, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0372 : BasePool := (.leaf ⟨((-2975, -986, -6698), (4250,
    5423, -2686), (5270, -4930, -1615)), 1, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0373 : BasePool := (.node gPool3p11_pool11_part_0371
    gPool3p11_pool11_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0374 : BasePool := (.leaf ⟨((2975, 6766, 238), (5950,
    -2737,
    3434), (3230, -1190, -6545)), 4, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0375 : BasePool := (.leaf ⟨((-2015, -6970, -1430), (6370,
    -1105, -3590), (3170, -2210, 6305)), 3, 0, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0376 : BasePool := (.node gPool3p11_pool11_part_0374
    gPool3p11_pool11_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0377 : BasePool := (.node gPool3p11_pool11_part_0373
    gPool3p11_pool11_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0378 : BasePool := (.node gPool3p11_pool11_part_0370
    gPool3p11_pool11_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0379 : BasePool := (.node gPool3p11_pool11_part_0363
    gPool3p11_pool11_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0380 : BasePool := (.node gPool3p11_pool11_part_0348
    gPool3p11_pool11_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0381 : BasePool := (.node gPool3p11_pool11_part_0317
    gPool3p11_pool11_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0382 : BasePool := (.leaf ⟨((-1035, -6120, -4020),
    (-4248,
    -2805, 5364), (-5964, 3060, -3123)), 0, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0383 : BasePool := (.leaf ⟨((-3453, -6120, 2304), (3096,
    765,
    6672), (-5760, 4080, 2205)), 0, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0384 : BasePool := (.node gPool3p11_pool11_part_0382
    gPool3p11_pool11_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0385 : BasePool := (.leaf ⟨((-2805, -3060, -6120),
    (-6516,
    3213, 1380), (2088, 5916, -3915)), 0, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0386 : BasePool := (.leaf ⟨((2805, -3060, 6120), (5580,
    4851,
    -132), (-3960, 4668, 4149)), 0, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0387 : BasePool := (.node gPool3p11_pool11_part_0385
    gPool3p11_pool11_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0388 : BasePool := (.node gPool3p11_pool11_part_0384
    gPool3p11_pool11_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0389 : BasePool := (.leaf ⟨((1615, 5270, 4930), (4646,
    -4625, 3422), (5522, 2350, -4321)), 3, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0390 : BasePool := (.leaf ⟨((-3905, -6070, -1610), (986,
    -2465,
    6902), (-6202, 3430, 2111)), 3, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0391 : BasePool := (.node gPool3p11_pool11_part_0389
    gPool3p11_pool11_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0392 : BasePool := (.leaf ⟨((3905, 6070, 1610), (-6230,
    3983,
    94), (-790, -1406, 7217)), 3, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0393 : BasePool := (.leaf ⟨((3775, -1234, 6238), (3730,
    6305, -1010),
    (-5150, 3662, 3841)), 3, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0394 : BasePool := (.node gPool3p11_pool11_part_0392
    gPool3p11_pool11_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0395 : BasePool := (.node gPool3p11_pool11_part_0391
    gPool3p11_pool11_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0396 : BasePool := (.node gPool3p11_pool11_part_0388
    gPool3p11_pool11_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0397 : BasePool := (.leaf ⟨((97, 1454, 7250), (254,
    -7247, 1450), (7390, 230, -145)), 4, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0398 : BasePool := (.leaf ⟨((-1105, -7310, -170), (7250,
    -1073,
    -986), (950, -314, 7327)), 4, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0399 : BasePool := (.node gPool3p11_pool11_part_0397
    gPool3p11_pool11_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0400 : BasePool := (.leaf ⟨((-4495, -5510, 2030), (3190,
    -145,
    6670), (-4930, 4930, 2465)), 3, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0401 : BasePool := (.leaf ⟨((6645, -3096, 972), (-3240,
    -6453, 1596),
    (180, -1860, -7155)), 0, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0402 : BasePool := (.node gPool3p11_pool11_part_0400
    gPool3p11_pool11_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0403 : BasePool := (.node gPool3p11_pool11_part_0399
    gPool3p11_pool11_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0404 : BasePool := (.leaf ⟨((-1615, -4930, 5270), (-6970,
    2465, 170), (-1870, -4930, -5185)), 1, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0405 : BasePool := (.leaf ⟨((-5249, -4930, -1682), (4118,
    -2465,
    -5626), (3190, -4930, 4495)), 3, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0406 : BasePool := (.node gPool3p11_pool11_part_0404
    gPool3p11_pool11_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0407 : BasePool := (.leaf ⟨((3103, -6670, 754), (-1450,
    145,
    7250), (-6554, -3190, -1247)), 3, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0408 : BasePool := (.leaf ⟨((2465, 4930, 4930), (-170,
    -5185, 5270),
    (6970, -1870, -1615)), 4, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0409 : BasePool := (.node gPool3p11_pool11_part_0407
    gPool3p11_pool11_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0410 : BasePool := (.node gPool3p11_pool11_part_0406
    gPool3p11_pool11_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0411 : BasePool := (.node gPool3p11_pool11_part_0403
    gPool3p11_pool11_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0412 : BasePool := (.node gPool3p11_pool11_part_0396
    gPool3p11_pool11_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0413 : BasePool := (.leaf ⟨((-7105, -1450,
    -1450), (-2030, 5713, 4234), (290, 4466, -5887)), 1, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0414 : BasePool := (.leaf ⟨((5713, 2030, 4234),
    (1450, -7105, 1450), (4466, -290, -5887)), 3, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0415 : BasePool := (.node gPool3p11_pool11_part_0413
    gPool3p11_pool11_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0416 : BasePool := (.leaf ⟨((-1615, 2686,
    -6698), (-4930, -5423, -986), (-5270, 4250, 2975)), 4, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0417 : BasePool := (.leaf ⟨((-1073, -7250,
    -986), (-5510, 145, 4930), (-4814, 1450, -5423)), 1, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0418 : BasePool := (.node gPool3p11_pool11_part_0416
    gPool3p11_pool11_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0419 : BasePool := (.node gPool3p11_pool11_part_0415
    gPool3p11_pool11_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0420 : BasePool := (.leaf ⟨((-5235, 180, 5220), (-5220,
    -435, -5220), (180, -7380, 435)), 0, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0421 : BasePool := (.leaf ⟨((-435,
    7380, -180), (-5220, -435, -5220), (-5220, -180, 5235)), 0, 0, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0422 : BasePool := (.node gPool3p11_pool11_part_0420
    gPool3p11_pool11_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0423 : BasePool := (.leaf ⟨((2805,
    1224, -6732), (-6120, -2805, -3060), (-3060, 6732, -51)), 0, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0424 : BasePool := (.leaf ⟨((-435, 5220,
    -5220), (-180, -5235, -5220), (-7380, -180, 435)), 0, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0425 : BasePool := (.node gPool3p11_pool11_part_0423
    gPool3p11_pool11_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0426 : BasePool := (.node gPool3p11_pool11_part_0422
    gPool3p11_pool11_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0427 : BasePool := (.node gPool3p11_pool11_part_0419
    gPool3p11_pool11_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0428 : BasePool := (.leaf ⟨((3915, 5220, 3480), (-6180,
    3915, 1080), (-1080, -3480, 6435)), 0, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0429 : BasePool := (.leaf ⟨((2975, -6766, -238), (-5950,
    -2737, 3434), (-3230, -1190, -6545)), 1, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0430 : BasePool := (.node gPool3p11_pool11_part_0428
    gPool3p11_pool11_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0431 : BasePool := (.leaf ⟨((405, -3060, 6720), (4620,
    5355,
    2160), (-5760, 4080, 2205)), 0, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0432 : BasePool := (.leaf ⟨((-6435, -3480, 1080), (1080,
    -3915, -6180), (3480, -5220, 3915)), 0, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0433 : BasePool := (.node gPool3p11_pool11_part_0431
    gPool3p11_pool11_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0434 : BasePool := (.node gPool3p11_pool11_part_0430
    gPool3p11_pool11_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0435 : BasePool := (.leaf ⟨((-4097, -4250, -4454),
    (-6154,
    2975, 2822), (170, 5270, -5185)), 1, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0436 : BasePool := (.leaf ⟨((1615, -1870, 6970), (782,
    -7055, -2074), (7174, 1190, -1343)), 3, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0437 : BasePool := (.node gPool3p11_pool11_part_0435
    gPool3p11_pool11_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0438 : BasePool := (.leaf ⟨((1615, -6830, -2330), (6970,
    2095, -1310), (1870, -1910, 6895)), 1, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0439 : BasePool := (.leaf ⟨((-895, -7250, -1150), (-6250,
    145, 3950), (-3850, 1450, -6145)), 3, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0440 : BasePool := (.node gPool3p11_pool11_part_0438
    gPool3p11_pool11_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0441 : BasePool := (.node gPool3p11_pool11_part_0437
    gPool3p11_pool11_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0442 : BasePool := (.node gPool3p11_pool11_part_0434
    gPool3p11_pool11_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0443 : BasePool := (.node gPool3p11_pool11_part_0427
    gPool3p11_pool11_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0444 : BasePool := (.node gPool3p11_pool11_part_0412
    gPool3p11_pool11_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0445 : BasePool := (.leaf ⟨((-4131, -6120, 408), (3240,
    -2595, -6120), (5208,
    -3240, 4131)), 0, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0446 : BasePool := (.leaf ⟨((1995, 2520, -6660), (5688,
    -4725, -84), (-4284, -5100,
    -3213)), 0, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0447 : BasePool := (.node gPool3p11_pool11_part_0445
    gPool3p11_pool11_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0448 : BasePool := (.leaf ⟨((765, -6120, 4080), (4968,
    -2595, -4824), (5424, 3240,
    3843)), 0, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0449 : BasePool := (.leaf ⟨((765, -6288, 3816), (-4080,
    -3555, -5040), (6120, -1584,
    -3837)), 0, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0450 : BasePool := (.node gPool3p11_pool11_part_0448
    gPool3p11_pool11_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0451 : BasePool := (.node gPool3p11_pool11_part_0447
    gPool3p11_pool11_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0452 : BasePool := (.leaf ⟨((765, 7272, -1104), (6120,
    -1245, -3960),
    (-4080, -504, -6147)), 0, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0453 : BasePool := (.leaf ⟨((2325, 0, 7020), (0, 7395,
    0),
    (-7020, 0,
    2325)), 0, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0454 : BasePool := (.node gPool3p11_pool11_part_0452
    gPool3p11_pool11_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0455 : BasePool := (.leaf ⟨((1025, 5950, -4270), (-6230,
    2975, 2650), (3850, 3230,
    5425)), 3, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0456 : BasePool := (.leaf ⟨((2465, 6970, 170), (-6670,
    2305,
    2210), (2030, -890, 7055)), 3,
    0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0457 : BasePool := (.node gPool3p11_pool11_part_0455
    gPool3p11_pool11_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0458 : BasePool := (.node gPool3p11_pool11_part_0454
    gPool3p11_pool11_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0459 : BasePool := (.node gPool3p11_pool11_part_0451
    gPool3p11_pool11_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0460 : BasePool := (.leaf ⟨((6545, 2890, -1870), (2290,
    -6655, -2270), (-2570,
    1430, -6785)), 3, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0461 : BasePool := (.leaf ⟨((-2735, -5770, 3730), (-3470,
    -2305, -6110), (5930,
    -4010, -1855)), 3, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0462 : BasePool := (.node gPool3p11_pool11_part_0460
    gPool3p11_pool11_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0463 : BasePool := (.leaf ⟨((-2465, -6670, -2030), (6970,
    -2305, -890),
    (170, -2210, 7055)), 3, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0464 : BasePool := (.leaf ⟨((3745, 3590, 5270), (-4990,
    5455, -170), (-3970,
    -3470, 5185)), 4, 0, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0465 : BasePool := (.node gPool3p11_pool11_part_0463
    gPool3p11_pool11_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0466 : BasePool := (.node gPool3p11_pool11_part_0462
    gPool3p11_pool11_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0467 : BasePool := (.leaf ⟨((7295, 670, -1010), (70,
    -6385,
    -3730),
    (-1210, 3670, -6305)), 4, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0468 : BasePool := (.leaf ⟨((1615, 6830, 2330), (-6970,
    2095, -1310),
    (-1870, -1910, 6895)), 4, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0469 : BasePool := (.node gPool3p11_pool11_part_0467
    gPool3p11_pool11_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0470 : BasePool := (.leaf ⟨((-1035, -7320, -180), (-6888,
    1035,
    -2484), (2484, -180, -6963)), 0, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0471 : BasePool := (.leaf ⟨((3723, -6120, -1836), (4536,
    1035, 5748),
    (-4500, -4020, 4275)), 0, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0472 : BasePool := (.node gPool3p11_pool11_part_0470
    gPool3p11_pool11_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0473 : BasePool := (.node gPool3p11_pool11_part_0469
    gPool3p11_pool11_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0474 : BasePool := (.node gPool3p11_pool11_part_0466
    gPool3p11_pool11_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0475 : BasePool := (.node gPool3p11_pool11_part_0459
    gPool3p11_pool11_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0476 : BasePool := (.leaf ⟨((-819, -780,
    7308), (-5100, 5355, 0), (-5292, -5040, -1131)), 0, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0477 : BasePool := (.leaf ⟨((4725, 3480, -4500),
    (2568, 3915, 5724), (5076, -5220, 1293)), 0, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0478 : BasePool := (.node gPool3p11_pool11_part_0476
    gPool3p11_pool11_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0479 : BasePool := (.leaf ⟨((-3915, -6120, -1380),
    (2088, -2805, 6516), (-5916, 3060, 3213)), 0, 3, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0480 : BasePool := (.leaf ⟨((2421, -6840, -1428), (6120,
    2805, -3060), (3372, -180, 6579)), 0, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0481 : BasePool := (.node gPool3p11_pool11_part_0479
    gPool3p11_pool11_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0482 : BasePool := (.node gPool3p11_pool11_part_0478
    gPool3p11_pool11_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0483 : BasePool := (.leaf ⟨((-4587, -5760,
    -684), (-1584, 405, 7212), (-5580, 4620, -1485)), 0, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0484 : BasePool := (.leaf ⟨((1941, -5760, 4212),
    (-6480, 405, 3540), (-2988, -4620, -4941)), 0, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0485 : BasePool := (.node gPool3p11_pool11_part_0483
    gPool3p11_pool11_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0486 : BasePool := (.leaf ⟨((4725, -5100,
    2520), (-5484, -3213, 3780), (-1512, -4284, -5835)), 0, 4, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0487 : BasePool := (.leaf ⟨((-1827, 6936,
    1800), (3480, -765, 6480), (6264, 2448, -3075)), 0, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0488 : BasePool := (.node gPool3p11_pool11_part_0486
    gPool3p11_pool11_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0489 : BasePool := (.node gPool3p11_pool11_part_0485
    gPool3p11_pool11_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0490 : BasePool := (.node gPool3p11_pool11_part_0482
    gPool3p11_pool11_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0491 : BasePool := (.leaf ⟨((1245, 6984, -2088), (6840,
    -387, 2784), (2520, -2400, -6525)), 0, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0492 : BasePool := (.leaf ⟨((2805,
    -1224, -6732), (6840, 693, 2724), (180, -7260, 1395)), 0, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0493 : BasePool := (.node gPool3p11_pool11_part_0491
    gPool3p11_pool11_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0494 : BasePool := (.leaf ⟨((-2325,
    5616, -4212), (0, 4437, 5916), (7020, 1860, -1395)), 0, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0495 : BasePool := (.leaf ⟨((6165, 2592,
    3156), (720, -6315, 3780), (4020, -2844, -5517)), 0, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0496 : BasePool := (.node gPool3p11_pool11_part_0494
    gPool3p11_pool11_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0497 : BasePool := (.node gPool3p11_pool11_part_0493
    gPool3p11_pool11_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0498 : BasePool := (.leaf ⟨((435,
    -4284, 6012), (-5220, -4437, -2784), (5220, -4080, -3285)), 0, 6, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0499 : BasePool := (.leaf ⟨((-3075,
    4104, 5328), (-1800, -6147, 3696), (6480, 240, 3555)), 0, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0500 : BasePool := (.node gPool3p11_pool11_part_0498
    gPool3p11_pool11_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0501 : BasePool := (.leaf ⟨((3285,
    -2784, 6012), (-4080, 4437, 4284), (-5220, -5220, 435)), 0, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0502 : BasePool := (.leaf ⟨((6545, -1870,
    -2890), (2446, 6895, 1078), (2422, -1910, 6721)), 1, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0503 : BasePool := (.node gPool3p11_pool11_part_0501
    gPool3p11_pool11_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0504 : BasePool := (.node gPool3p11_pool11_part_0500
    gPool3p11_pool11_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0505 : BasePool := (.node gPool3p11_pool11_part_0497
    gPool3p11_pool11_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0506 : BasePool := (.node gPool3p11_pool11_part_0490
    gPool3p11_pool11_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0507 : BasePool := (.node gPool3p11_pool11_part_0475
    gPool3p11_pool11_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0508 : BasePool := (.node gPool3p11_pool11_part_0444
    gPool3p11_pool11_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0509 : BasePool := (.node gPool3p11_pool11_part_0381
    gPool3p11_pool11_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p11_pool11_part_0510 : BasePool := (.node gPool3p11_pool11_part_0254
    gPool3p11_pool11_part_0509)

/-- Generated certificate root. -/
noncomputable def pool11 : BasePool := gPool3p11_pool11_part_0510

theorem pool11_ok : poolValid 17 29 dirs17 dirs29 pool11 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
