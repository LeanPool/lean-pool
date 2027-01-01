/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p53 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool53` for the quad geo pool3p53 case. -/
noncomputable abbrev gPool3p53_pool53_part_0000 : BasePool := (.leaf ⟨((-1073, -4814, 5510), (986,
    5423, 4930), (-7250, 1450, -145)), 2, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0001 : BasePool := (.leaf ⟨((4031, 2030, -5858), (2842,
    -6815,
    -406), (-5510, -2030, -4495)), 2, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0002 : BasePool := (.node gPool3p53_pool53_part_0000
    gPool3p53_pool53_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0003 : BasePool := (.leaf ⟨((-2975, 5950, -3230), (1666,
    4063, 5950), (6562, 1666, -2975)), 1, 1, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0004 : BasePool := (.leaf ⟨((2431, -2890, -6358), (-2890,
    -6545,
    1870), (-6358, 1870, -3281)), 4, 3, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0005 : BasePool := (.node gPool3p53_pool53_part_0003
    gPool3p53_pool53_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0006 : BasePool := (.node gPool3p53_pool53_part_0002
    gPool3p53_pool53_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0007 : BasePool := (.leaf ⟨((1105, -1330, 7190),
    (-170, 7265, 1370), (-7310, -370, 1055)), 4, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0008 : BasePool := (.leaf ⟨((2205, -4080, 5760), (-6672,
    765, 3096), (-2304, -6120, -3453)), 0, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0009 : BasePool := (.node gPool3p53_pool53_part_0007
    gPool3p53_pool53_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0010 : BasePool := (.leaf ⟨((-3075, -6480, 1800),
    (2448, 765, 6936), (-6264, 3480, 1827)), 0, 3, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0011 : BasePool := (.leaf ⟨((6915, -720, -2520), (-720,
    6315, -3780), (2520, 3780, 5835)), 0, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0012 : BasePool := (.node gPool3p53_pool53_part_0010
    gPool3p53_pool53_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0013 : BasePool := (.node gPool3p53_pool53_part_0009
    gPool3p53_pool53_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0014 : BasePool := (.node gPool3p53_pool53_part_0006
    gPool3p53_pool53_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0015 : BasePool := (.leaf ⟨((-6145,
    -2470, 3290), (-3470, -65, -6530), (2210, -6970, -1105)), 1, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0016 : BasePool := (.leaf ⟨((-7055, -170,
    -2210), (1870, -4415, -5630), (-1190, -5930, 4255)), 1, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0017 : BasePool := (.node gPool3p53_pool53_part_0015
    gPool3p53_pool53_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0018 : BasePool := (.leaf ⟨((-4705,
    3190, 4730), (5390, 4495, 2330), (-1870, 4930, -5185)), 3, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0019 : BasePool := (.leaf ⟨((4625, -5270,
    2350), (50, -2975, -6770), (5770, 4250, -1825)), 4, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0020 : BasePool := (.node gPool3p53_pool53_part_0018
    gPool3p53_pool53_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0021 : BasePool := (.node gPool3p53_pool53_part_0017
    gPool3p53_pool53_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0022 : BasePool := (.leaf ⟨((1105,
    -5950, 4250), (-950, 4145, 6050), (-7250, -1450, -145)), 4, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0023 : BasePool := (.leaf ⟨((5355, -3060,
    4080), (3564, 6477, 180), (-3648, 1836, 6165)), 0, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0024 : BasePool := (.node gPool3p53_pool53_part_0022
    gPool3p53_pool53_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0025 : BasePool := (.leaf ⟨((-3939, 5760,
    2448), (-5760, -2205, -4080), (-2448, -4080, 5661)), 0, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0026 : BasePool := (.leaf ⟨((-6385, -3130,
    2030), (-986, -2465, -6902), (3598, -6230, 1711)), 1, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0027 : BasePool := (.node gPool3p53_pool53_part_0025
    gPool3p53_pool53_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0028 : BasePool := (.node gPool3p53_pool53_part_0024
    gPool3p53_pool53_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0029 : BasePool := (.node gPool3p53_pool53_part_0021
    gPool3p53_pool53_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0030 : BasePool := (.node gPool3p53_pool53_part_0014
    gPool3p53_pool53_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0031 : BasePool := (.leaf ⟨((6415, -3542, -994), (3430,
    6481, -958), (1330, 370, 7265)), 2, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0032 : BasePool := (.leaf ⟨((5825, -3950, 2270), (3778,
    2129, -5990), (2546, 5878, 3695)), 3, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0033 : BasePool := (.node gPool3p53_pool53_part_0031
    gPool3p53_pool53_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0034 : BasePool := (.leaf ⟨((3695, 4930, -4090), (-6386,
    2465, -2798), (-502, 4930, 5489)), 3, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0035 : BasePool := (.leaf ⟨((-671, -790, -7322), (6278,
    -3905, -154), (-3850, -6230, 1025)), 3, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0036 : BasePool := (.node gPool3p53_pool53_part_0034
    gPool3p53_pool53_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0037 : BasePool := (.node gPool3p53_pool53_part_0033
    gPool3p53_pool53_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0038 : BasePool := (.leaf ⟨((-4607, -1870, -5474), (-350,
    -6895, 2650), (-5774, 1910, 4207)), 3, 3, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0039 : BasePool := (.leaf ⟨((6655, -2890, -1430), (3190,
    5423, 3886), (-470, -4114, 6127)), 3, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0040 : BasePool := (.node gPool3p53_pool53_part_0038
    gPool3p53_pool53_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0041 : BasePool := (.leaf ⟨((-4625, 5042, -2806), (-50,
    -3631, -6442), (-5770, -4010, 2305)), 4, 6, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0042 : BasePool := (.leaf ⟨((3213, 3060, -5916), (-5100,
    5355, 0), (4284, 4080, 4437)), 0, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0043 : BasePool := (.node gPool3p53_pool53_part_0041
    gPool3p53_pool53_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0044 : BasePool := (.node gPool3p53_pool53_part_0040
    gPool3p53_pool53_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0045 : BasePool := (.node gPool3p53_pool53_part_0037
    gPool3p53_pool53_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0046 : BasePool := (.leaf ⟨((-6001, -4318, -170), (-782,
    799, 7310), (-4250, 5950, -1105)),
    2, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0047 : BasePool := (.leaf ⟨((765, -4080, -6120), (-2448,
    5661, -4080), (6936, 2448, -765)), 0, 1,
    0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0048 : BasePool := (.node gPool3p53_pool53_part_0046
    gPool3p53_pool53_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0049 : BasePool := (.leaf ⟨((1615, 6830, -2330), (-6970,
    2095, 1310), (1870, 1910, 6895)), 3, 0,
    17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0050 : BasePool := (.leaf ⟨((2133, -3456, 6180), (720,
    -6315, -3780), (7044, 1692, -1485)), 0, 1, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0051 : BasePool := (.node gPool3p53_pool53_part_0049
    gPool3p53_pool53_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0052 : BasePool := (.node gPool3p53_pool53_part_0048
    gPool3p53_pool53_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0053 : BasePool := (.leaf ⟨((-3837, 6120, 1584), (3816,
    765,
    6288), (5040, 4080, -3555)), 0,
    2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0054 : BasePool := (.leaf ⟨((-7105, 2030, 290), (986,
    2465,
    6902), (1798, 6670, -2639)), 1, 3, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0055 : BasePool := (.node gPool3p53_pool53_part_0053
    gPool3p53_pool53_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0056 : BasePool := (.leaf ⟨((4913, 5066, 2210), (5270,
    -5185, 170), (1666, 1462, -7055)), 1, 4, 0,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0057 : BasePool := (.leaf ⟨((6545, 3410, 470), (3230,
    -6433,
    1694), (1190, -1294, -7183)), 1, 6, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0058 : BasePool := (.node gPool3p53_pool53_part_0056
    gPool3p53_pool53_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0059 : BasePool := (.node gPool3p53_pool53_part_0055
    gPool3p53_pool53_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0060 : BasePool := (.node gPool3p53_pool53_part_0052
    gPool3p53_pool53_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0061 : BasePool := (.node gPool3p53_pool53_part_0045
    gPool3p53_pool53_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0062 : BasePool := (.node gPool3p53_pool53_part_0030
    gPool3p53_pool53_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0063 : BasePool := (.leaf ⟨((5537, -2470, 4234), (3850,
    6145,
    -1450), (-3034, 3290, 5887)), 2, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0064 : BasePool := (.leaf ⟨((-4321, 4930, 3422), (5522,
    1615, 4646),
    (2350, 5270, -4625)), 3, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0065 : BasePool := (.node gPool3p53_pool53_part_0063
    gPool3p53_pool53_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0066 : BasePool := (.leaf ⟨((-2801, -5950, 3382), (-1618,
    -2975,
    -6574), (6650, -3230, -175)), 3, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0067 : BasePool := (.leaf ⟨((-175, -3230, -6650), (-1406,
    6545,
    -3142), (7258, 1190, -769)), 4, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0068 : BasePool := (.node gPool3p53_pool53_part_0066
    gPool3p53_pool53_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0069 : BasePool := (.node gPool3p53_pool53_part_0065
    gPool3p53_pool53_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0070 : BasePool := (.leaf ⟨((-3915, 6120, 1380),
    (-3480, -765, -6480), (-5220, -4080, 3285)), 0, 0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0071 : BasePool := (.leaf ⟨((1035, -4248, 5964),
    (6120, -2805, -3060), (4020, 5364, 3123)), 0, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0072 : BasePool := (.node gPool3p53_pool53_part_0070
    gPool3p53_pool53_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0073 : BasePool := (.leaf ⟨((-7317, -1056,
    -180), (240, -405, -7380), (1044, -7308, 435)), 0, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0074 : BasePool := (.leaf ⟨((-3123, 5364, 4020),
    (-3060, 2805, -6120), (-5964, -4248, 1035)), 0, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0075 : BasePool := (.node gPool3p53_pool53_part_0073
    gPool3p53_pool53_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0076 : BasePool := (.node gPool3p53_pool53_part_0072
    gPool3p53_pool53_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0077 : BasePool := (.node gPool3p53_pool53_part_0069
    gPool3p53_pool53_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0078 : BasePool := (.leaf ⟨((3103, 4054, -5350), (-6554,
    3103, -1450), (1450, 5350, 4895)), 2, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0079 : BasePool := (.leaf ⟨((-3295, -1090, -6530),
    (-6242,
    -1919, 3470), (-2206, 7058, -65)), 2, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0080 : BasePool := (.node gPool3p53_pool53_part_0078
    gPool3p53_pool53_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0081 : BasePool := (.leaf ⟨((-3857, 1574, -6110), (-5974,
    1393, 4130), (2030, 7090, 545)), 3, 1, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0082 : BasePool := (.leaf ⟨((7265, -170, 1370), (-1094,
    -5185, 5158), (842, -5270, -5119)), 3, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0083 : BasePool := (.node gPool3p53_pool53_part_0081
    gPool3p53_pool53_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0084 : BasePool := (.node gPool3p53_pool53_part_0080
    gPool3p53_pool53_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0085 : BasePool := (.leaf ⟨((7297, 1190, 154), (1190,
    -7055,
    -1870), (-154, 1870, -7153)), 3, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0086 : BasePool := (.leaf ⟨((-3551, 3410, 5518), (-5518,
    -4895, -526), (3410, -4370, 4895)), 3, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0087 : BasePool := (.node gPool3p53_pool53_part_0085
    gPool3p53_pool53_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0088 : BasePool := (.leaf ⟨((-2527, 3850, 5786), (6490,
    -895, 3430), (2486, 6250, -3073)), 3, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0089 : BasePool := (.leaf ⟨((-3745, 6034, -2062), (3970,
    335, -6230), (-4990, -4262, -3409)), 3, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0090 : BasePool := (.node gPool3p53_pool53_part_0088
    gPool3p53_pool53_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0091 : BasePool := (.node gPool3p53_pool53_part_0087
    gPool3p53_pool53_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0092 : BasePool := (.node gPool3p53_pool53_part_0084
    gPool3p53_pool53_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0093 : BasePool := (.node gPool3p53_pool53_part_0077
    gPool3p53_pool53_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0094 : BasePool := (.leaf ⟨((-625, 5650, -4730), (958,
    4769,
    5570), (7306, -142, -1135)), 4,
    1, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0095 : BasePool := (.leaf ⟨((-3857, 5510, 3074), (2650,
    -1855, 6650), (5726, 4570, -1007)), 4, 2, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0096 : BasePool := (.node gPool3p53_pool53_part_0094
    gPool3p53_pool53_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0097 : BasePool := (.leaf ⟨((4495, 1370, -5710), (-5626,
    -1055, -4682), (-1682, 7190, 401)), 4, 3,
    13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0098 : BasePool := (.leaf ⟨((1073, -4814, -5510), (4286,
    4927, -3470), (5930, -2690, 3505)), 4, 4, 16,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0099 : BasePool := (.node gPool3p53_pool53_part_0097
    gPool3p53_pool53_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0100 : BasePool := (.node gPool3p53_pool53_part_0096
    gPool3p53_pool53_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0101 : BasePool := (.leaf ⟨((-4495, -5234, 2662), (4930,
    -5185, -1870), (3190, 638, 6641)),
    4, 6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0102 : BasePool := (.leaf ⟨((6415, 1946, 3122), (-3430,
    895,
    6490), (1330, -7078, 1679)), 4, 6,
    16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0103 : BasePool := (.node gPool3p53_pool53_part_0101
    gPool3p53_pool53_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0104 : BasePool := (.leaf ⟨((2325, -6480, 2700), (1728,
    3285, 6396), (-6804, -1380, 2547)), 0, 3,
    8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0105 : BasePool := (.leaf ⟨((2595, -1080, 6840), (-3240,
    -6645, 180), (6120, -3060, -2805)), 0, 0, 10,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0106 : BasePool := (.node gPool3p53_pool53_part_0104
    gPool3p53_pool53_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0107 : BasePool := (.node gPool3p53_pool53_part_0103
    gPool3p53_pool53_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0108 : BasePool := (.node gPool3p53_pool53_part_0100
    gPool3p53_pool53_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0109 : BasePool := (.leaf ⟨((-4625, -5770, 50), (2350,
    -1825, 6770), (-5270, 4250,
    2975)), 4, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0110 : BasePool := (.leaf ⟨((-2205, -6720, -2160), (-192,
    -2205, 7056), (-7056, 2160,
    483)), 0, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0111 : BasePool := (.node gPool3p53_pool53_part_0109
    gPool3p53_pool53_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0112 : BasePool := (.leaf ⟨((-4415, 170, -5930), (-5626,
    -2465, 4118), (-1882,
    6970, 1601)), 3, 3, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0113 : BasePool := (.leaf ⟨((-4415, -3694, 4642), (-5630,
    785, -4730), (1870, -6358,
    -3281)), 3, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0114 : BasePool := (.node gPool3p53_pool53_part_0112
    gPool3p53_pool53_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0115 : BasePool := (.node gPool3p53_pool53_part_0111
    gPool3p53_pool53_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0116 : BasePool := (.leaf ⟨((3311, 370, -6602), (4798,
    -5215, 2114),
    (-4550, -5230, -2575)), 4, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0117 : BasePool := (.leaf ⟨((1519, 4250, -5858), (-6758,
    2975, 406),
    (2590, 5270, 4495)), 3, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0118 : BasePool := (.node gPool3p53_pool53_part_0116
    gPool3p53_pool53_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0119 : BasePool := (.leaf ⟨((-3185, 3818, -5474), (230,
    -5999, -4318),
    (-6670, -2030, 2465)), 3, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0120 : BasePool := (.leaf ⟨((-145, 4930, 5510), (-6554,
    2465, -2378),
    (-3422, -4930, 4321)), 3, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0121 : BasePool := (.node gPool3p53_pool53_part_0119
    gPool3p53_pool53_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0122 : BasePool := (.node gPool3p53_pool53_part_0118
    gPool3p53_pool53_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0123 : BasePool := (.node gPool3p53_pool53_part_0115
    gPool3p53_pool53_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0124 : BasePool := (.node gPool3p53_pool53_part_0108
    gPool3p53_pool53_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0125 : BasePool := (.node gPool3p53_pool53_part_0093
    gPool3p53_pool53_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0126 : BasePool := (.node gPool3p53_pool53_part_0062
    gPool3p53_pool53_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0127 : BasePool := (.leaf ⟨((5301, 4968, -1380), (4968,
    -5451, -540), (-1380, -540, -7245)), 0, 1, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0128 : BasePool := (.leaf ⟨((-5643, -2676, -3960),
    (-4620,
    1485, 5580), (-1224, 6732, -2805)), 0, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0129 : BasePool := (.node gPool3p53_pool53_part_0127
    gPool3p53_pool53_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0130 : BasePool := (.leaf ⟨((2975, 6766, -238), (-6770,
    2975, -50), (50, 238, 7391)), 3, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0131 : BasePool := (.leaf ⟨((-7105, -290, 2030), (-1798,
    -2639, -6670), (986, -6902, 2465)), 3, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0132 : BasePool := (.node gPool3p53_pool53_part_0130
    gPool3p53_pool53_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0133 : BasePool := (.node gPool3p53_pool53_part_0129
    gPool3p53_pool53_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0134 : BasePool := (.leaf ⟨((-435, -7380, -180), (5220,
    -435, 5220), (-5220, 180, 5235)), 0, 0, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0135 : BasePool := (.leaf ⟨((-435, 7380, 180), (-5220,
    -435,
    5220), (5220, 180, 5235)), 0, 0, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0136 : BasePool := (.node gPool3p53_pool53_part_0134
    gPool3p53_pool53_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0137 : BasePool := (.leaf ⟨((-5105, -3170, 4310), (-1930,
    -4465, -5570), (4990, -4970, 2255)), 2, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0138 : BasePool := (.leaf ⟨((-5643, 3276, 3480), (-180,
    5235, -5220), (-4776, -4068, -3915)), 0, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0139 : BasePool := (.node gPool3p53_pool53_part_0137
    gPool3p53_pool53_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0140 : BasePool := (.node gPool3p53_pool53_part_0136
    gPool3p53_pool53_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0141 : BasePool := (.node gPool3p53_pool53_part_0133
    gPool3p53_pool53_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0142 : BasePool := (.leaf ⟨((-2305, -6970, 890), (6670,
    -2465, -2030), (2210, 170, 7055)),
    1, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0143 : BasePool := (.leaf ⟨((2805, -1224, 6732), (-3960,
    5643, 2676), (-5580, -4620, 1485)), 0, 6,
    14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0144 : BasePool := (.node gPool3p53_pool53_part_0142
    gPool3p53_pool53_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0145 : BasePool := (.leaf ⟨((-1825, 4250, -5770), (-2182,
    -6001, -3730), (-6826, 782, 2735)), 1,
    1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0146 : BasePool := (.leaf ⟨((1489, -6998, 1870), (-5510,
    145, 4930), (-4702, -2386, -5185)), 1, 1, 4,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0147 : BasePool := (.node gPool3p53_pool53_part_0145
    gPool3p53_pool53_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0148 : BasePool := (.node gPool3p53_pool53_part_0144
    gPool3p53_pool53_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0149 : BasePool := (.leaf ⟨((2431, 6358, 2890), (4250,
    -3775, 4730), (5542, 106, -4895)), 1,
    1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0150 : BasePool := (.leaf ⟨((2305, -2210, -6670), (-5042,
    4369, -3190), (4894, 5542, -145)), 2, 1, 2,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0151 : BasePool := (.node gPool3p53_pool53_part_0149
    gPool3p53_pool53_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0152 : BasePool := (.leaf ⟨((-65, -6530, 3470), (6158,
    -1969, -3590), (4094, 2858, 5455)), 2, 4, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0153 : BasePool := (.leaf ⟨((1903, -5654, 4370), (-4954,
    -4303, -3410), (5150, -2050, -4895)), 2, 4, 10,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0154 : BasePool := (.node gPool3p53_pool53_part_0152
    gPool3p53_pool53_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0155 : BasePool := (.node gPool3p53_pool53_part_0151
    gPool3p53_pool53_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0156 : BasePool := (.node gPool3p53_pool53_part_0148
    gPool3p53_pool53_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0157 : BasePool := (.node gPool3p53_pool53_part_0141
    gPool3p53_pool53_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0158 : BasePool := (.leaf ⟨((2737, -6866, 230), (-6766,
    -2737, -1190),
    (1190, 230, -7295)), 2, 4, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0159 : BasePool := (.leaf ⟨((-161, 6902, 2650), (3130,
    2465,
    -6230), (-6698,
    986, -2975)), 3, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0160 : BasePool := (.node gPool3p53_pool53_part_0158
    gPool3p53_pool53_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0161 : BasePool := (.leaf ⟨((-1871, 3722, -6110), (1370,
    6385, 3470), (7022,
    -254, -2305)), 3, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0162 : BasePool := (.leaf ⟨((-2639, -6670, 1798), (4798,
    -385, 5614), (-4970, 3170,
    4465)), 3, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0163 : BasePool := (.node gPool3p53_pool53_part_0161
    gPool3p53_pool53_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0164 : BasePool := (.node gPool3p53_pool53_part_0160
    gPool3p53_pool53_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0165 : BasePool := (.leaf ⟨((-463, 1666, -7190), (6034,
    -4063, -1330),
    (-4250, -5950, -1105)), 4, 1, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0166 : BasePool := (.leaf ⟨((7009, 638, 2270), (2290,
    -145,
    -7030), (-562,
    7366, -335)), 4, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0167 : BasePool := (.node gPool3p53_pool53_part_0165
    gPool3p53_pool53_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0168 : BasePool := (.leaf ⟨((-1679, -7078, -1330), (6490,
    -895, -3430), (3122,
    -1946, 6415)), 4, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0169 : BasePool := (.leaf ⟨((1485, -3780, 6180), (-1692,
    -6315, -3456), (7044,
    -720, -2133)), 0, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0170 : BasePool := (.node gPool3p53_pool53_part_0168
    gPool3p53_pool53_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0171 : BasePool := (.node gPool3p53_pool53_part_0167
    gPool3p53_pool53_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0172 : BasePool := (.node gPool3p53_pool53_part_0164
    gPool3p53_pool53_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0173 : BasePool := (.leaf ⟨((-4495, -5858, -406), (2590,
    -1519, -6758), (5270, -4250, 2975)), 3, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0174 : BasePool := (.leaf ⟨((-1519, 6758, 2590), (-4250,
    -2975, 5270), (5858, -406, 4495)), 2, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0175 : BasePool := (.node gPool3p53_pool53_part_0173
    gPool3p53_pool53_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0176 : BasePool := (.leaf ⟨((1615, -4930, -5270),
    (2686, 5423, -4250), (6698, -986, 2975)), 3, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0177 : BasePool := (.leaf ⟨((4895, -4370, 3410), (-4730,
    -5665, -470), (2890, -1870, -6545)), 3, 0, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0178 : BasePool := (.node gPool3p53_pool53_part_0176
    gPool3p53_pool53_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0179 : BasePool := (.node gPool3p53_pool53_part_0175
    gPool3p53_pool53_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0180 : BasePool := (.leaf ⟨((3555, -4080,
    5040), (240, -5661, -4752), (6480, 2448, -2589)), 0, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0181 : BasePool := (.leaf ⟨((-175, 3230, 6650),
    (1406, 6545, -3142), (-7258, 1190, -769)), 1, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0182 : BasePool := (.node gPool3p53_pool53_part_0180
    gPool3p53_pool53_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0183 : BasePool := (.leaf ⟨((-1711, 6902,
    -2030), (-3290, 1105, 6530), (6398, 2414, 2815)), 2, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0184 : BasePool := (.leaf ⟨((-161, -6698, 3130),
    (-2650, 2975, 6230), (-6902, -986, -2465)), 1, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0185 : BasePool := (.node gPool3p53_pool53_part_0183
    gPool3p53_pool53_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0186 : BasePool := (.node gPool3p53_pool53_part_0182
    gPool3p53_pool53_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0187 : BasePool := (.node gPool3p53_pool53_part_0179
    gPool3p53_pool53_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0188 : BasePool := (.node gPool3p53_pool53_part_0172
    gPool3p53_pool53_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0189 : BasePool := (.node gPool3p53_pool53_part_0157
    gPool3p53_pool53_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0190 : BasePool := (.leaf ⟨((2465, -4930, -4930), (-6862,
    -2641, -790), (-1234, 4838, -5455)), 1, 1, 13,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0191 : BasePool := (.leaf ⟨((5423, 986, -4930), (-4250,
    -2975, -5270), (-2686, 6698, -1615)), 1, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0192 : BasePool := (.node gPool3p53_pool53_part_0190
    gPool3p53_pool53_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0193 : BasePool := (.leaf ⟨((-6895, 1310, 2330), (1910,
    -2095, 6830), (1870, 6970, 1615)), 1, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0194 : BasePool := (.leaf ⟨((2305, 6670, -2210), (-6970,
    2465, 170), (890, 2030, 7055)), 1, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0195 : BasePool := (.node gPool3p53_pool53_part_0193
    gPool3p53_pool53_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0196 : BasePool := (.node gPool3p53_pool53_part_0192
    gPool3p53_pool53_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0197 : BasePool := (.leaf ⟨((4975, -4730, -2750), (-2750,
    -5375, 4270), (-4730, -1850, -5375)), 1, 0, 6,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0198 : BasePool := (.leaf ⟨((5619, -1692, 4500), (-3708,
    -5931, 2400), (3060, -4080, -5355)), 0, 4, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0199 : BasePool := (.node gPool3p53_pool53_part_0197
    gPool3p53_pool53_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0200 : BasePool := (.leaf ⟨((-4145, 4390, 4270), (3890,
    -2095, 5930), (4730, 5570, -1135)), 1, 0,
    15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0201 : BasePool := (.leaf ⟨((-4495, -5710, 1370), (-5510,
    3505, -3470), (2030, -3130, -6385)), 1, 0, 15,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0202 : BasePool := (.node gPool3p53_pool53_part_0200
    gPool3p53_pool53_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0203 : BasePool := (.node gPool3p53_pool53_part_0199
    gPool3p53_pool53_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0204 : BasePool := (.node gPool3p53_pool53_part_0196
    gPool3p53_pool53_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0205 : BasePool := (.leaf ⟨((4033, 1594, -5990), (4006,
    4783, 3970), (4730, -5410,
    1745)), 1, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0206 : BasePool := (.leaf ⟨((-881, 70, 7342), (-2842,
    6815,
    -406), (-6770, -2870, -785)),
    1, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0207 : BasePool := (.node gPool3p53_pool53_part_0205
    gPool3p53_pool53_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0208 : BasePool := (.leaf ⟨((-7183, -1450, -994), (1610,
    -7105, -1270), (-706, -1450,
    7217)), 1, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0209 : BasePool := (.leaf ⟨((-5839, 2630, 3698), (502,
    -5615, 4786), (4510, 4030, 4255)),
    1, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0210 : BasePool := (.node gPool3p53_pool53_part_0208
    gPool3p53_pool53_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0211 : BasePool := (.node gPool3p53_pool53_part_0207
    gPool3p53_pool53_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0212 : BasePool := (.leaf ⟨((-4097, -2210, 5746), (4030,
    4255, 4510), (-4654,
    5630, -1153)), 1, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0213 : BasePool := (.leaf ⟨((2689, 1798, -6650), (-1610,
    7105, 1270), (6698, 986,
    2975)), 1, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0214 : BasePool := (.node gPool3p53_pool53_part_0212
    gPool3p53_pool53_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0215 : BasePool := (.leaf ⟨((-5185, 3782, 3674), (5270,
    3551, 3782), (170, 5270,
    -5185)), 1, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0216 : BasePool := (.leaf ⟨((-5663, -3434, 3290), (2134,
    2737, 6530), (-4250, 5950,
    -1105)), 2, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0217 : BasePool := (.node gPool3p53_pool53_part_0215
    gPool3p53_pool53_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0218 : BasePool := (.node gPool3p53_pool53_part_0214
    gPool3p53_pool53_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0219 : BasePool := (.node gPool3p53_pool53_part_0211
    gPool3p53_pool53_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0220 : BasePool := (.node gPool3p53_pool53_part_0204
    gPool3p53_pool53_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0221 : BasePool := (.leaf ⟨((5551, 3170, 3718), (-4718,
    2015, 5326), (1270, -6370, 3535)), 3, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0222 : BasePool := (.leaf ⟨((2017, 350, -7106), (-6910,
    1855,
    -1870), (1694, 7150, 833)), 3, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0223 : BasePool := (.node gPool3p53_pool53_part_0221
    gPool3p53_pool53_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0224 : BasePool := (.leaf ⟨((6415, 3122, -1946), (1330,
    1679,
    7078), (3430, -6490, 895)), 3, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0225 : BasePool := (.leaf ⟨((-5999, 2030, 3818), (-4318,
    -2465, -5474),
    (-230, -6670, 3185)), 4, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0226 : BasePool := (.node gPool3p53_pool53_part_0224
    gPool3p53_pool53_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0227 : BasePool := (.node gPool3p53_pool53_part_0223
    gPool3p53_pool53_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0228 : BasePool := (.leaf ⟨((-6239, 2210, -3298), (-3298,
    -6305, 2014), (-2210, 3170, 6305)), 4, 3, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0229 : BasePool := (.leaf ⟨((-545, -2030, 7090), (6970,
    -2465,
    -170), (2410, 6670, 2095)), 1, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0230 : BasePool := (.node gPool3p53_pool53_part_0228
    gPool3p53_pool53_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0231 : BasePool := (.leaf ⟨((1035, -4536, 5748), (6120,
    3723,
    1836), (-4020, 4500, 4275)), 0, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0232 : BasePool := (.leaf ⟨((1025, 6818, -2674), (-5950,
    -799,
    -4318), (-4270, 2750, 5375)), 1, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0233 : BasePool := (.node gPool3p53_pool53_part_0231
    gPool3p53_pool53_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0234 : BasePool := (.node gPool3p53_pool53_part_0230
    gPool3p53_pool53_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0235 : BasePool := (.node gPool3p53_pool53_part_0227
    gPool3p53_pool53_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0236 : BasePool := (.leaf ⟨((-5185, 5270,
    -170), (394, 625, 7358), (5258, 5150, -719)), 2, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0237 : BasePool := (.leaf ⟨((-1745, -7030, 1490),
    (2410, -2017, -6694), (6770, -1094, 2767)), 4, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0238 : BasePool := (.node gPool3p53_pool53_part_0236
    gPool3p53_pool53_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0239 : BasePool := (.leaf ⟨((3051, 468, 6720),
    (-6732, -51, 3060), (240, -7380, 405)), 0, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0240 : BasePool := (.leaf ⟨((-2575, 6550, -2270), (-502,
    2239, 7030), (6914, 2602, -335)), 4, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0241 : BasePool := (.node gPool3p53_pool53_part_0239
    gPool3p53_pool53_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0242 : BasePool := (.node gPool3p53_pool53_part_0238
    gPool3p53_pool53_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0243 : BasePool := (.leaf ⟨((671, -5822, 4510),
    (-4510, -3905, -4370), (5822, -2354, -3905)), 4, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0244 : BasePool := (.leaf ⟨((-1135, -5930, 4270),
    (-7126, 1855, 682), (-1618, -4010, -5999)), 4, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0245 : BasePool := (.node gPool3p53_pool53_part_0243
    gPool3p53_pool53_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0246 : BasePool := (.leaf ⟨((-3843, -3240,
    5424), (-4824, -2595, -4968), (4080, -6120, -765)), 0, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0247 : BasePool := (.leaf ⟨((1073, -5510,
    4814), (4570, -3295, -4790), (5714, 3670, 2927)), 3, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0248 : BasePool := (.node gPool3p53_pool53_part_0246
    gPool3p53_pool53_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0249 : BasePool := (.node gPool3p53_pool53_part_0245
    gPool3p53_pool53_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0250 : BasePool := (.node gPool3p53_pool53_part_0242
    gPool3p53_pool53_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0251 : BasePool := (.node gPool3p53_pool53_part_0235
    gPool3p53_pool53_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0252 : BasePool := (.node gPool3p53_pool53_part_0220
    gPool3p53_pool53_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0253 : BasePool := (.node gPool3p53_pool53_part_0189
    gPool3p53_pool53_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0254 : BasePool := (.node gPool3p53_pool53_part_0126
    gPool3p53_pool53_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0255 : BasePool := (.leaf ⟨((-3185, 5198, 4186), (-6670,
    -2639, -1798), (230, -4550,
    5825)), 3, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0256 : BasePool := (.leaf ⟨((7105, 50, 2050), (-1450,
    -5105,
    5150), (1450, -5350, -4895)),
    3, 0, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0257 : BasePool := (.node gPool3p53_pool53_part_0255
    gPool3p53_pool53_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0258 : BasePool := (.leaf ⟨((5423, -2686, 4250), (4814,
    4577, -3250), (-1450, 5150,
    5105)), 1, 1, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0259 : BasePool := (.leaf ⟨((5249, -3190, 4118), (-4618,
    -145, 5774), (-2410, -6670,
    -2095)), 1, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0260 : BasePool := (.node gPool3p53_pool53_part_0258
    gPool3p53_pool53_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0261 : BasePool := (.node gPool3p53_pool53_part_0257
    gPool3p53_pool53_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0262 : BasePool := (.leaf ⟨((7395, 0, 0), (0, 1131,
    7308),
    (0, -7308,
    1131)), 0, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0263 : BasePool := (.leaf ⟨((4495, -5510, -2030), (5858,
    4031, 2030), (-406, -2842, 6815)),
    1, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0264 : BasePool := (.node gPool3p53_pool53_part_0262
    gPool3p53_pool53_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0265 : BasePool := (.leaf ⟨((2431, -2890, 6358), (-2890,
    -6545, -1870), (6358, -1870,
    -3281)), 3, 2, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0266 : BasePool := (.leaf ⟨((5185, 2822, -4454), (5270,
    -2975, 4250), (-170, -6154,
    -4097)), 3, 5, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0267 : BasePool := (.node gPool3p53_pool53_part_0265
    gPool3p53_pool53_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0268 : BasePool := (.node gPool3p53_pool53_part_0264
    gPool3p53_pool53_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0269 : BasePool := (.node gPool3p53_pool53_part_0261
    gPool3p53_pool53_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0270 : BasePool := (.leaf ⟨((-4097, -4454, -4250), (170,
    -5185,
    5270), (-6154, 2822, 2975)), 1, 4, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0271 : BasePool := (.leaf ⟨((-1105, -170, -7310), (-4250,
    -6001, 782),
    (-5950, 4318, 799)), 4, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0272 : BasePool := (.node gPool3p53_pool53_part_0270
    gPool3p53_pool53_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0273 : BasePool := (.leaf ⟨((145, 4930, -5510), (-2630,
    5185, 4570),
    (6910, 1870, 1855)), 1, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0274 : BasePool := (.leaf ⟨((2095, -1310, 6970), (-1910,
    6895, 1870), (-6830,
    -2330, 1615)), 1, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0275 : BasePool := (.node gPool3p53_pool53_part_0273
    gPool3p53_pool53_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0276 : BasePool := (.node gPool3p53_pool53_part_0272
    gPool3p53_pool53_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0277 : BasePool := (.leaf ⟨((-145, -3190, 6670), (-590,
    6655, 3170),
    (-7370, -470, -385)), 2, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0278 : BasePool := (.leaf ⟨((-895, 6250, -3850), (-7250,
    -145, 1450), (1150,
    3950, 6145)), 3, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0279 : BasePool := (.node gPool3p53_pool53_part_0277
    gPool3p53_pool53_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0280 : BasePool := (.leaf ⟨((-5455, -3470, 3590), (-170,
    -5185, -5270),
    (4990, -3970, 3745)), 3, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0281 : BasePool := (.leaf ⟨((4851, -5580, -132), (3060,
    2805, -6120), (4668,
    3960, 4149)), 0, 2, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0282 : BasePool := (.node gPool3p53_pool53_part_0280
    gPool3p53_pool53_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0283 : BasePool := (.node gPool3p53_pool53_part_0279
    gPool3p53_pool53_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0284 : BasePool := (.node gPool3p53_pool53_part_0276
    gPool3p53_pool53_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0285 : BasePool := (.node gPool3p53_pool53_part_0269
    gPool3p53_pool53_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0286 : BasePool := (.leaf ⟨((3189, -1260, 6552),
    (-1260, -7245, -780), (6552, -780, -3339)), 0, 2, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0287 : BasePool := (.leaf ⟨((2325, 1728, 6804),
    (-6480, 3285, 1380), (-2700, -6396, 2547)), 0, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0288 : BasePool := (.node gPool3p53_pool53_part_0286
    gPool3p53_pool53_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0289 : BasePool := (.leaf ⟨((-4495, -1370,
    -5710), (-2030, -6385, 3130), (-5510, 3470, 3505)), 3, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0290 : BasePool := (.leaf ⟨((-3695, 6230,
    1490), (2270, -335, 7030), (5990, 3970, -1745)), 4, 0, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0291 : BasePool := (.node gPool3p53_pool53_part_0289
    gPool3p53_pool53_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0292 : BasePool := (.node gPool3p53_pool53_part_0288
    gPool3p53_pool53_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0293 : BasePool := (.leaf ⟨((-483,
    7056, -2160), (2160, 2205, 6720), (7056, -192, -2205)), 0, 1, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0294 : BasePool := (.leaf ⟨((2763, -5700,
    3816), (516, 4275, 6012), (-6840, -1980, 1995)), 0, 3, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0295 : BasePool := (.node gPool3p53_pool53_part_0293
    gPool3p53_pool53_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0296 : BasePool := (.leaf ⟨((-4437, 5616,
    1860), (0, -2325, 7020), (5916, 4212, 1395)), 0, 4, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0297 : BasePool := (.leaf ⟨((-6915, -936, -2448),
    (-2520, 477, 6936), (-720, 7320, -765)), 0, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0298 : BasePool := (.node gPool3p53_pool53_part_0296
    gPool3p53_pool53_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0299 : BasePool := (.node gPool3p53_pool53_part_0295
    gPool3p53_pool53_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0300 : BasePool := (.node gPool3p53_pool53_part_0292
    gPool3p53_pool53_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0301 : BasePool := (.leaf ⟨((-7395, 0, 0), (0, 7011,
    -2352),
    (0, -2352, -7011)), 0, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0302 : BasePool := (.leaf ⟨((1105, -5230,
    5110), (-170, -5185, -5270), (7310, 670, -895)), 3, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0303 : BasePool := (.node gPool3p53_pool53_part_0301
    gPool3p53_pool53_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0304 : BasePool := (.leaf ⟨((3535, 2030,
    6170), (-1270, 7105, -1610), (-6370, -290, 3745)), 4, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0305 : BasePool := (.leaf ⟨((-6545, -2290, 2570),
    (-2890, 6655, -1430), (-1870, -2270, -6785)), 4, 0, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0306 : BasePool := (.node gPool3p53_pool53_part_0304
    gPool3p53_pool53_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0307 : BasePool := (.node gPool3p53_pool53_part_0303
    gPool3p53_pool53_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0308 : BasePool := (.leaf ⟨((3213,
    -5916, 3060), (-1380, -3915, -6120), (6516, 2088, -2805)), 0, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0309 : BasePool := (.leaf ⟨((-2805, 3060,
    -6120), (6516, 3213, -1380), (2088, -5916, -3915)), 0, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0310 : BasePool := (.node gPool3p53_pool53_part_0308
    gPool3p53_pool53_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0311 : BasePool := (.leaf ⟨((5451,
    4968, 540), (4968, -5301, -1380), (-540, 1380, -7245)), 0, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0312 : BasePool := (.leaf ⟨((-3573, 4536,
    -4620), (2520, 5835, 3780), (5964, 252, -4365)), 0, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0313 : BasePool := (.node gPool3p53_pool53_part_0311
    gPool3p53_pool53_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0314 : BasePool := (.node gPool3p53_pool53_part_0310
    gPool3p53_pool53_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0315 : BasePool := (.node gPool3p53_pool53_part_0307
    gPool3p53_pool53_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0316 : BasePool := (.node gPool3p53_pool53_part_0300
    gPool3p53_pool53_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0317 : BasePool := (.node gPool3p53_pool53_part_0285
    gPool3p53_pool53_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0318 : BasePool := (.leaf ⟨((-6915, -2520, 720), (-936,
    477,
    -7320), (2448, -6936, -765)), 0, 1,
    13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0319 : BasePool := (.leaf ⟨((-3243, 6480, 1476), (6624,
    3285, 132), (-540, 1380, -7245)), 0, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0320 : BasePool := (.node gPool3p53_pool53_part_0318
    gPool3p53_pool53_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0321 : BasePool := (.leaf ⟨((-4779, 1860, -5328), (1380,
    7155, 1260), (5472, -180, -4971)), 0, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0322 : BasePool := (.leaf ⟨((6165, 3156, -2592), (-4020,
    5517, -2844), (720, 3780, 6315)), 0, 5, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0323 : BasePool := (.node gPool3p53_pool53_part_0321
    gPool3p53_pool53_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0324 : BasePool := (.node gPool3p53_pool53_part_0320
    gPool3p53_pool53_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0325 : BasePool := (.leaf ⟨((6147, -1104, -3960), (-4080,
    -765, -6120), (504, 7272, -1245)), 0, 1,
    5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0326 : BasePool := (.leaf ⟨((6719, 1142, 2870), (1210,
    -7295, 70), (2842, 406, -6815)), 1, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0327 : BasePool := (.node gPool3p53_pool53_part_0325
    gPool3p53_pool53_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0328 : BasePool := (.leaf ⟨((5713, -4466, 1450), (1666,
    4063, 5950), (-4390, -4270, 4145)), 1, 1, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0329 : BasePool := (.leaf ⟨((6641, 638, -3190), (-1870,
    -5185, -4930), (-2662, 5234, -4495)), 1, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0330 : BasePool := (.node gPool3p53_pool53_part_0328
    gPool3p53_pool53_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0331 : BasePool := (.node gPool3p53_pool53_part_0327
    gPool3p53_pool53_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0332 : BasePool := (.node gPool3p53_pool53_part_0324
    gPool3p53_pool53_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0333 : BasePool := (.leaf ⟨((6481, -3542, 370), (3430,
    6415,
    1330), (-958, -994, 7265)), 1,
    1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0334 : BasePool := (.leaf ⟨((7393, -170, -26), (-170,
    -7055,
    -2210), (26, 2210, -7057)), 1, 2, 2,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0335 : BasePool := (.node gPool3p53_pool53_part_0333
    gPool3p53_pool53_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0336 : BasePool := (.leaf ⟨((-6641, 1870, 2662), (-638,
    5185, -5234), (-3190, -4930, -4495)), 1, 2,
    2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0337 : BasePool := (.leaf ⟨((4769, 5270, 2042), (-1258,
    -1615, 7106), (5510, -4930, -145)), 1, 2, 3,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0338 : BasePool := (.node gPool3p53_pool53_part_0336
    gPool3p53_pool53_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0339 : BasePool := (.node gPool3p53_pool53_part_0335
    gPool3p53_pool53_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0340 : BasePool := (.leaf ⟨((-7153, -1870, -154), (-1870,
    7055, 1190), (-154, 1190, -7297)),
    1, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0341 : BasePool := (.leaf ⟨((-4927, 3590, -4186), (4250,
    -1105, -5950), (-3514, -6370, -1327)), 1,
    2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0342 : BasePool := (.node gPool3p53_pool53_part_0340
    gPool3p53_pool53_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0343 : BasePool := (.leaf ⟨((-7217, -1610, 94), (-790,
    3905,
    6230), (-1406, 6070, -3983)), 1,
    2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0344 : BasePool := (.leaf ⟨((-2015, 6970, -1430), (1286,
    -1105, -7198), (-6998, -2210, -911)), 1, 3,
    3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0345 : BasePool := (.node gPool3p53_pool53_part_0343
    gPool3p53_pool53_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0346 : BasePool := (.node gPool3p53_pool53_part_0342
    gPool3p53_pool53_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0347 : BasePool := (.node gPool3p53_pool53_part_0339
    gPool3p53_pool53_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0348 : BasePool := (.node gPool3p53_pool53_part_0332
    gPool3p53_pool53_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0349 : BasePool := (.leaf ⟨((2111, 1610, 6902), (6202,
    -3905, -986),
    (3430, 6070, -2465)), 1, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0350 : BasePool := (.leaf ⟨((-6463, 950, -3466), (2410,
    -4145, -5630), (-2666,
    -6050, 3313)), 1, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0351 : BasePool := (.node gPool3p53_pool53_part_0349
    gPool3p53_pool53_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0352 : BasePool := (.leaf ⟨((-6161, 4090, -2), (-698,
    -1055,
    -7286), (-4030,
    -6070, 1265)), 1, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0353 : BasePool := (.leaf ⟨((-5951, -4370, 418), (-418,
    1265, 7274), (-4370, 5830,
    -1265)), 1, 3, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0354 : BasePool := (.node gPool3p53_pool53_part_0352
    gPool3p53_pool53_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0355 : BasePool := (.node gPool3p53_pool53_part_0351
    gPool3p53_pool53_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0356 : BasePool := (.leaf ⟨((-4159, -5650, -2338), (238,
    -2975, 6766),
    (-6110, 3730, 1855)), 1, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0357 : BasePool := (.leaf ⟨((2689, -6830, 898), (6802,
    2785,
    814), (-1090,
    530, 7295)), 1, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0358 : BasePool := (.node gPool3p53_pool53_part_0356
    gPool3p53_pool53_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0359 : BasePool := (.leaf ⟨((3281, -6358, -1870), (-6490,
    -3505, 530),
    (-1342, 1406, -7135)), 1, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0360 : BasePool := (.leaf ⟨((-3857, -1574, -6110), (5974,
    1393, -4130),
    (2030, -7090, 545)), 1, 4, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0361 : BasePool := (.node gPool3p53_pool53_part_0359
    gPool3p53_pool53_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0362 : BasePool := (.node gPool3p53_pool53_part_0358
    gPool3p53_pool53_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0363 : BasePool := (.node gPool3p53_pool53_part_0355
    gPool3p53_pool53_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0364 : BasePool := (.leaf ⟨((6415, 3430, 1330),
    (-3542, 6481, 370), (-994, -958, 7265)), 1, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0365 : BasePool := (.leaf ⟨((-2591, 6238, 3010), (6110,
    545, 4130), (3262, 3934, -5345)), 1, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0366 : BasePool := (.node gPool3p53_pool53_part_0364
    gPool3p53_pool53_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0367 : BasePool := (.leaf ⟨((1681, -7058, -1430), (-6610,
    -2095, 2570), (-2858, 694, -6785)), 1, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0368 : BasePool := (.leaf ⟨((6545, 1190, 3230), (3142,
    769,
    -6650), (-1406, 7258, 175)), 1, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0369 : BasePool := (.node gPool3p53_pool53_part_0367
    gPool3p53_pool53_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0370 : BasePool := (.node gPool3p53_pool53_part_0366
    gPool3p53_pool53_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0371 : BasePool := (.leaf ⟨((4255, -5930, -1190),
    (1610, 2513, -6766), (5830, 3634, 2737)), 1, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0372 : BasePool := (.leaf ⟨((6145, -3470, -2210), (1150,
    5263, -5066), (3950, 3866, 4913)), 1, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0373 : BasePool := (.node gPool3p53_pool53_part_0371
    gPool3p53_pool53_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0374 : BasePool := (.leaf ⟨((2305, -5042, 4894), (-2210,
    4369, 5542), (-6670, -3190, -145)), 1, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0375 : BasePool := (.leaf ⟨((-4975, -5038, -2134), (2750,
    191,
    -6862), (4730, -5410, 1745)), 1, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0376 : BasePool := (.node gPool3p53_pool53_part_0374
    gPool3p53_pool53_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0377 : BasePool := (.node gPool3p53_pool53_part_0373
    gPool3p53_pool53_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0378 : BasePool := (.node gPool3p53_pool53_part_0370
    gPool3p53_pool53_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0379 : BasePool := (.node gPool3p53_pool53_part_0363
    gPool3p53_pool53_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0380 : BasePool := (.node gPool3p53_pool53_part_0348
    gPool3p53_pool53_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0381 : BasePool := (.node gPool3p53_pool53_part_0317
    gPool3p53_pool53_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0382 : BasePool := (.leaf ⟨((-3745, 6170, 1610), (-3590,
    -497, -6446), (-5270, -4046, 3247)), 1, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0383 : BasePool := (.leaf ⟨((4223, -4486, 4090), (-986,
    -5423, -4930), (5990, 2270, -3695)), 2, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0384 : BasePool := (.node gPool3p53_pool53_part_0382
    gPool3p53_pool53_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0385 : BasePool := (.leaf ⟨((-4607, -3026, -4930), (4226,
    2543, -5510), (3950, -6250, 145)), 2, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0386 : BasePool := (.leaf ⟨((6481, -3542, -370), (3430,
    6415, -1330), (958, 994, 7265)), 2, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0387 : BasePool := (.node gPool3p53_pool53_part_0385
    gPool3p53_pool53_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0388 : BasePool := (.node gPool3p53_pool53_part_0384
    gPool3p53_pool53_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0389 : BasePool := (.leaf ⟨((-833, -1694, -7150), (-7106,
    2017, 350), (1870, 6910, -1855)), 2, 1, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0390 : BasePool := (.leaf ⟨((2017, -350, 7106), (6910,
    1855,
    -1870), (-1694, 7150, 833)), 2, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0391 : BasePool := (.node gPool3p53_pool53_part_0389
    gPool3p53_pool53_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0392 : BasePool := (.leaf ⟨((-2465, -170, -6970), (5626,
    -4415, -1882), (-4118, -5930, 1601)), 2, 2, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0393 : BasePool := (.leaf ⟨((-6335, 3430, 1670), (-314,
    -3695, 6398), (3802, 5410, 3311)), 2, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0394 : BasePool := (.node gPool3p53_pool53_part_0392
    gPool3p53_pool53_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0395 : BasePool := (.node gPool3p53_pool53_part_0391
    gPool3p53_pool53_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0396 : BasePool := (.node gPool3p53_pool53_part_0388
    gPool3p53_pool53_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0397 : BasePool := (.leaf ⟨((3281, -1870, 6358), (-4642,
    4415, 3694), (-4730, -5630, 785)), 2, 2,
    7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0398 : BasePool := (.leaf ⟨((4591, 5110, 2738), (-4438,
    5345, -2534), (-3730, -70, 6385)), 2, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0399 : BasePool := (.node gPool3p53_pool53_part_0397
    gPool3p53_pool53_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0400 : BasePool := (.leaf ⟨((1343, 1190, 7174), (-5110,
    5345, 70), (-5174, -4970, 1793)), 2, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0401 : BasePool := (.leaf ⟨((-4495, 2030, -5510), (3746,
    6335, -722), (4522, -3230, -4879)), 2, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0402 : BasePool := (.node gPool3p53_pool53_part_0400
    gPool3p53_pool53_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0403 : BasePool := (.node gPool3p53_pool53_part_0399
    gPool3p53_pool53_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0404 : BasePool := (.leaf ⟨((5345, -70, 5110), (2534,
    -6385,
    -2738), (4438, 3730, -4591)), 2, 2,
    16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0405 : BasePool := (.leaf ⟨((625, -5150, 5270), (1682,
    5249,
    4930), (-7174, 782, 1615)), 2, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0406 : BasePool := (.node gPool3p53_pool53_part_0404
    gPool3p53_pool53_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0407 : BasePool := (.leaf ⟨((-5249, 5182, 530), (4930,
    5185,
    -1870), (-1682, -974, -7135)), 2, 4, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0408 : BasePool := (.leaf ⟨((-5567, 4306, 2270), (-3694,
    -5983, 2290), (3170, 590, 6655)), 2, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0409 : BasePool := (.node gPool3p53_pool53_part_0407
    gPool3p53_pool53_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0410 : BasePool := (.node gPool3p53_pool53_part_0406
    gPool3p53_pool53_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0411 : BasePool := (.node gPool3p53_pool53_part_0403
    gPool3p53_pool53_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0412 : BasePool := (.node gPool3p53_pool53_part_0396
    gPool3p53_pool53_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0413 : BasePool := (.leaf ⟨((799, -782, 7310), (1010,
    7295,
    670), (-7282, 926, 895)),
    2, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0414 : BasePool := (.leaf ⟨((5839, -2402, -3850), (3970,
    -335, 6230), (-2198, -6986, 1025)), 2, 4,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0415 : BasePool := (.node gPool3p53_pool53_part_0413
    gPool3p53_pool53_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0416 : BasePool := (.leaf ⟨((3505, -2690, 5930), (-4318,
    -6001, -170), (4874, -3382, -4415)), 2,
    4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0417 : BasePool := (.leaf ⟨((3313, -1034, 6530), (134,
    7313,
    1090), (-6610, -370, 3295)), 2, 4, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0418 : BasePool := (.node gPool3p53_pool53_part_0416
    gPool3p53_pool53_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0419 : BasePool := (.node gPool3p53_pool53_part_0415
    gPool3p53_pool53_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0420 : BasePool := (.leaf ⟨((-3247, 6446, -1610), (-4046,
    -497, 6170), (5270, 3590, 3745)),
    2, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0421 : BasePool := (.leaf ⟨((4255, -5630, 2210), (-4510,
    -1153, 5746), (-4030, -4654, -4097)), 2,
    5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0422 : BasePool := (.node gPool3p53_pool53_part_0420
    gPool3p53_pool53_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0423 : BasePool := (.leaf ⟨((785, -1666, 7162), (6770,
    2975,
    -50), (-2870, 6562, 1841)), 2, 5,
    2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0424 : BasePool := (.leaf ⟨((5615, -4522, -1646), (2470,
    4879, -4978), (4130, 3230, 5215)), 2, 5, 3,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0425 : BasePool := (.node gPool3p53_pool53_part_0423
    gPool3p53_pool53_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0426 : BasePool := (.node gPool3p53_pool53_part_0422
    gPool3p53_pool53_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0427 : BasePool := (.node gPool3p53_pool53_part_0419
    gPool3p53_pool53_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0428 : BasePool := (.leaf ⟨((-145, 7106, -2042), (4930,
    1615, 5270), (5510, -1258,
    -4769)), 2, 5, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0429 : BasePool := (.leaf ⟨((1055, -7306, 442), (2470,
    -65,
    -6970), (6890, 1142, 2431)),
    2, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0430 : BasePool := (.node gPool3p53_pool53_part_0428
    gPool3p53_pool53_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0431 : BasePool := (.leaf ⟨((6305, -1234, -3662), (-3730,
    -3775, -5150), (-1010, 6238,
    -3841)), 2, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0432 : BasePool := (.leaf ⟨((-385, -5614, 4798), (3170,
    -4465, -4970), (6670, 1798,
    2639)), 2, 5, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0433 : BasePool := (.node gPool3p53_pool53_part_0431
    gPool3p53_pool53_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0434 : BasePool := (.node gPool3p53_pool53_part_0430
    gPool3p53_pool53_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0435 : BasePool := (.leaf ⟨((-5455, -2326, -4418),
    (-3130,
    -3505, 5710),
    (-3890, 6082, 1601)), 2, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0436 : BasePool := (.leaf ⟨((6145, 3850, -1450), (-3850,
    4463, -4466),
    (-1450, 4466, 5713)), 2, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0437 : BasePool := (.node gPool3p53_pool53_part_0435
    gPool3p53_pool53_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0438 : BasePool := (.leaf ⟨((-3745, 1610, -6170), (-5270,
    3247,
    4046), (3590, 6446, -497)), 2, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0439 : BasePool := (.leaf ⟨((-4495, 1370, 5710), (3190,
    6607, 926),
    (-4930, 3026, -4607)), 2, 5, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0440 : BasePool := (.node gPool3p53_pool53_part_0438
    gPool3p53_pool53_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0441 : BasePool := (.node gPool3p53_pool53_part_0437
    gPool3p53_pool53_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0442 : BasePool := (.node gPool3p53_pool53_part_0434
    gPool3p53_pool53_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0443 : BasePool := (.node gPool3p53_pool53_part_0427
    gPool3p53_pool53_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0444 : BasePool := (.node gPool3p53_pool53_part_0412
    gPool3p53_pool53_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0445 : BasePool := (.leaf ⟨((7295,
    -814, 898), (530, -2785, -6830), (1090, 6802, -2689)), 2, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0446 : BasePool := (.leaf ⟨((-7105, 50,
    2050), (2030, 1217, 7006), (-290, 7294, -1183)), 2, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0447 : BasePool := (.node gPool3p53_pool53_part_0445
    gPool3p53_pool53_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0448 : BasePool := (.leaf ⟨((7055, 1190,
    1870), (1190, -7297, 154), (1870, 154, -7153)), 2, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0449 : BasePool := (.leaf ⟨((6785, -2270, -1870),
    (2914, 5825, 3502), (398, -3950, 6239)), 3, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0450 : BasePool := (.node gPool3p53_pool53_part_0448
    gPool3p53_pool53_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0451 : BasePool := (.node gPool3p53_pool53_part_0447
    gPool3p53_pool53_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0452 : BasePool := (.leaf ⟨((5441, -4790,
    -1462), (4262, 3295, 5066), (-2630, -4570, 5185)), 3, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0453 : BasePool := (.leaf ⟨((3151, -5110, 4318),
    (518, 4945, 5474), (-6670, -2030, 2465)), 3, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0454 : BasePool := (.node gPool3p53_pool53_part_0452
    gPool3p53_pool53_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0455 : BasePool := (.leaf ⟨((1073, -5510, 4814),
    (5930, 3505, 2690), (-4286, 3470, 4927)), 3, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0456 : BasePool := (.leaf ⟨((1855, -1870, 6910), (-1666,
    -7055, -1462), (6962, -1190, -2191)), 3, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0457 : BasePool := (.node gPool3p53_pool53_part_0455
    gPool3p53_pool53_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0458 : BasePool := (.node gPool3p53_pool53_part_0454
    gPool3p53_pool53_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0459 : BasePool := (.node gPool3p53_pool53_part_0451
    gPool3p53_pool53_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0460 : BasePool := (.leaf ⟨((-2623,
    4990, -4786), (50, -5105, -5350), (-6914, -1930, 1777)), 3, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0461 : BasePool := (.leaf ⟨((-4591, -5150,
    -2662), (562, -3775, 6334), (-5770, 3730, 2735)), 3, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0462 : BasePool := (.node gPool3p53_pool53_part_0460
    gPool3p53_pool53_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0463 : BasePool := (.leaf ⟨((3905,
    -3890, -4930), (-5458, 769, -4930), (3106, 6242, -2465)), 3, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0464 : BasePool := (.leaf ⟨((6929, 2578,
    170), (1010, -2255, -6970), (-2378, 6554, -2465)), 3, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0465 : BasePool := (.node gPool3p53_pool53_part_0463
    gPool3p53_pool53_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0466 : BasePool := (.node gPool3p53_pool53_part_0462
    gPool3p53_pool53_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0467 : BasePool := (.leaf ⟨((-3679, 4522, 4550), (-5110,
    1105, -5230), (-3878, -5746, 2575)), 3, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0468 : BasePool := (.leaf ⟨((959, -3962, 6170), (-5510,
    -4495, -2030), (4838, -4334, -3535)), 3, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0469 : BasePool := (.node gPool3p53_pool53_part_0467
    gPool3p53_pool53_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0470 : BasePool := (.leaf ⟨((97, 1454, -7250), (254,
    -7247,
    -1450), (-7390, -230, -145)), 3, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0471 : BasePool := (.leaf ⟨((6833, 2506, 1310), (-2806,
    6433, 2330), (-350, -2650, 6895)), 3, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0472 : BasePool := (.node gPool3p53_pool53_part_0470
    gPool3p53_pool53_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0473 : BasePool := (.node gPool3p53_pool53_part_0469
    gPool3p53_pool53_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0474 : BasePool := (.node gPool3p53_pool53_part_0466
    gPool3p53_pool53_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0475 : BasePool := (.node gPool3p53_pool53_part_0459
    gPool3p53_pool53_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0476 : BasePool := (.leaf ⟨((-7201, 418, -1630), (-1490,
    1745, 7030), (782, 7174, -1615)),
    3, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0477 : BasePool := (.leaf ⟨((3233, 106, 6650), (5306,
    4417,
    -2650), (-4010, 5930, 1855)), 3, 4,
    15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0478 : BasePool := (.node gPool3p53_pool53_part_0476
    gPool3p53_pool53_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0479 : BasePool := (.leaf ⟨((2591, 3262, 6110), (3010,
    5345,
    -4130), (-6238, 3934, 545)), 3, 4,
    15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0480 : BasePool := (.leaf ⟨((4321, -5878, 1210), (-5510,
    -3295, 3670), (-2378, -3046, -6305)), 3, 4, 15,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0481 : BasePool := (.node gPool3p53_pool53_part_0479
    gPool3p53_pool53_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0482 : BasePool := (.node gPool3p53_pool53_part_0478
    gPool3p53_pool53_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0483 : BasePool := (.leaf ⟨((7343, 826, 290), (-874,
    7057,
    2030), (-50, -2050, 7105)), 3, 4,
    16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0484 : BasePool := (.leaf ⟨((2431, -6358, 2890), (-6970,
    -2015, 1430), (-442, -3194, -6655)), 3, 4, 17,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0485 : BasePool := (.node gPool3p53_pool53_part_0483
    gPool3p53_pool53_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0486 : BasePool := (.leaf ⟨((4097, 754, 6110), (5746,
    -3103,
    -3470), (2210, 6670, -2305)), 3, 4, 18,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0487 : BasePool := (.leaf ⟨((-3281, -4642, -4730),
    (-1870,
    -4415, 5630), (-6358, 3694, 785)), 3, 4, 18,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0488 : BasePool := (.node gPool3p53_pool53_part_0486
    gPool3p53_pool53_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0489 : BasePool := (.node gPool3p53_pool53_part_0485
    gPool3p53_pool53_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0490 : BasePool := (.node gPool3p53_pool53_part_0482
    gPool3p53_pool53_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0491 : BasePool := (.leaf ⟨((-5423, -4486, -2270), (986,
    -4223, 5990), (-4930, 4090,
    3695)), 3, 4, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0492 : BasePool := (.leaf ⟨((-1855, 6910, -1870), (-350,
    -2017, -7106), (-7150, -1694,
    833)), 3, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0493 : BasePool := (.node gPool3p53_pool53_part_0491
    gPool3p53_pool53_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0494 : BasePool := (.leaf ⟨((145, 4250, -6050), (-5510,
    4097, 2746), (4930, 4454,
    3247)), 3, 5, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0495 : BasePool := (.leaf ⟨((7055, 286, 2198), (1870,
    -4705,
    -5390), (1190, 5698, -4561)),
    3, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0496 : BasePool := (.node gPool3p53_pool53_part_0494
    gPool3p53_pool53_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0497 : BasePool := (.node gPool3p53_pool53_part_0493
    gPool3p53_pool53_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0498 : BasePool := (.leaf ⟨((-4607, 5474, -1870), (5774,
    4207, -1910), (-350,
    -2650, -6895)), 4, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0499 : BasePool := (.leaf ⟨((-4465, 1930, -5570), (5878,
    929, -4390), (-446, -7078,
    -2095)), 4, 1, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0500 : BasePool := (.node gPool3p53_pool53_part_0498
    gPool3p53_pool53_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0501 : BasePool := (.leaf ⟨((-4465, -4970, -3170), (1798,
    2639, -6670), (5614,
    -4798, -385)), 4, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0502 : BasePool := (.leaf ⟨((6545, -1190, -3230), (-3142,
    769, -6650), (1406, 7258,
    175)), 4, 1, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0503 : BasePool := (.node gPool3p53_pool53_part_0501
    gPool3p53_pool53_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0504 : BasePool := (.node gPool3p53_pool53_part_0500
    gPool3p53_pool53_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0505 : BasePool := (.node gPool3p53_pool53_part_0497
    gPool3p53_pool53_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0506 : BasePool := (.node gPool3p53_pool53_part_0490
    gPool3p53_pool53_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0507 : BasePool := (.node gPool3p53_pool53_part_0475
    gPool3p53_pool53_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0508 : BasePool := (.node gPool3p53_pool53_part_0444
    gPool3p53_pool53_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0509 : BasePool := (.node gPool3p53_pool53_part_0381
    gPool3p53_pool53_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p53_pool53_part_0510 : BasePool := (.node gPool3p53_pool53_part_0254
    gPool3p53_pool53_part_0509)

/-- Generated certificate root. -/
noncomputable def pool53 : BasePool := gPool3p53_pool53_part_0510

theorem pool53_ok : poolValid 17 29 dirs17 dirs29 pool53 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
