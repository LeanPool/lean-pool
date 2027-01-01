/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p9 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool9` for the quad geo pool3p9 case. -/
noncomputable abbrev gPool3p9_pool9Part0000 : BasePool := (.leaf ⟨((-1135, -5930, 4270), (5570,
    2095, 4390), (-4730, 3890, 4145)), 4, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0001 : BasePool := (.leaf ⟨((3695, -2270, -5990), (6230,
    -335,
    3970), (-1490, -7030, 1745)), 4, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0002 : BasePool := (.node gPool3p9_pool9Part0000
    gPool3p9_pool9Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0003 : BasePool := (.leaf ⟨((-4895, -2050, 5150), (-1450,
    7105, 1450), (-5350, -50, -5105)), 4, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0004 : BasePool := (.leaf ⟨((6545, -1190, -3230), (3010,
    5345,
    4130), (1670, -4970, 5215)), 4, 0, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0005 : BasePool := (.node gPool3p9_pool9Part0003
    gPool3p9_pool9Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0006 : BasePool := (.node gPool3p9_pool9Part0002
    gPool3p9_pool9Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0007 : BasePool := (.leaf ⟨((1105, 7190, -1330),
    (-7310, 1055, -370), (-170, 1370, 7265)), 4, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0008 : BasePool := (.leaf ⟨((-6579, 1428, 3060), (-2028,
    -7029, -1080), (2700, -1800, 6645)), 0, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0009 : BasePool := (.node gPool3p9_pool9Part0007
    gPool3p9_pool9Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0010 : BasePool := (.leaf ⟨((-5661, 4752, -240),
    (-2448, -2589, 6480), (4080, 5040, 3555)), 0, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0011 : BasePool := (.leaf ⟨((-6477, 3564, -180),
    (-3060, -5355, 4080), (1836, 3648, 6165)), 0, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0012 : BasePool := (.node gPool3p9_pool9Part0010
    gPool3p9_pool9Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0013 : BasePool := (.node gPool3p9_pool9Part0009
    gPool3p9_pool9Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0014 : BasePool := (.node gPool3p9_pool9Part0006
    gPool3p9_pool9Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0015 : BasePool := (.leaf ⟨((-4131, 5592, -2520), (408,
    -2781,
    -6840), (-6120, -3960, 1245)), 0, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0016 : BasePool := (.leaf ⟨((4779, 1380, 5472), (1860,
    -7155,
    180), (5328, 1260, -4971)), 0, 2, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0017 : BasePool := (.node gPool3p9_pool9Part0015
    gPool3p9_pool9Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0018 : BasePool := (.leaf ⟨((7029, -1080, -2028), (1800,
    6645,
    2700), (1428, -3060, 6579)), 0, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0019 : BasePool := (.leaf ⟨((51,
    7380, 468), (3060, 405, -6720), (-6732, 240, -3051)), 0, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0020 : BasePool := (.node gPool3p9_pool9Part0018
    gPool3p9_pool9Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0021 : BasePool := (.node gPool3p9_pool9Part0017
    gPool3p9_pool9Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0022 : BasePool := (.leaf ⟨((-1077, 1080, 7236), (-6264,
    -3915, -348), (3780, -6180, 1485)), 0, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0023 : BasePool := (.leaf ⟨((435, 7308, 1044), (7380, -405,
    -240), (-180, 1056, -7317)), 0, 5, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0024 : BasePool := (.node gPool3p9_pool9Part0022
    gPool3p9_pool9Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0025 : BasePool := (.leaf ⟨((765, -3096, 6672), (6120,
    -3453,
    -2304), (4080, 5760, 2205)), 0, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0026 : BasePool := (.leaf ⟨((6435, 3432, 1224), (-3480,
    6525,
    0), (-1080, -576, 7293)), 0, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0027 : BasePool := (.node gPool3p9_pool9Part0025
    gPool3p9_pool9Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0028 : BasePool := (.node gPool3p9_pool9Part0024
    gPool3p9_pool9Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0029 : BasePool := (.node gPool3p9_pool9Part0021
    gPool3p9_pool9Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0030 : BasePool := (.node gPool3p9_pool9Part0014
    gPool3p9_pool9Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0031 : BasePool := (.leaf ⟨((-1995, 5688, -4284), (2520,
    4725,
    5100), (6660, -84, -3213)), 0, 6, 4,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0032 : BasePool := (.leaf ⟨((6645, -972, 3096), (180, 7155,
    1860), (-3240, -1596, 6453)), 0, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0033 : BasePool := (.node gPool3p9_pool9Part0031
    gPool3p9_pool9Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0034 : BasePool := (.leaf ⟨((765, -3816, 6288), (-6120,
    -3837,
    -1584), (4080, -5040, -3555)), 0, 6, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0035 : BasePool := (.leaf ⟨((765, 3096, 6672), (-6120,
    -3453,
    2304), (4080, -5760, 2205)), 0, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0036 : BasePool := (.node gPool3p9_pool9Part0034
    gPool3p9_pool9Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0037 : BasePool := (.node gPool3p9_pool9Part0033
    gPool3p9_pool9Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0038 : BasePool := (.leaf ⟨((-3695, 4930, -4090), (3430,
    -2465, -6070), (-5410, -4930, -1055)), 2,
    0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0039 : BasePool := (.leaf ⟨((895, 6830, -2690), (-3430,
    2785,
    5930), (6490, 530, 3505)), 3, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0040 : BasePool := (.node gPool3p9_pool9Part0038
    gPool3p9_pool9Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0041 : BasePool := (.leaf ⟨((-4145, 950, -6050), (5950,
    -1105,
    -4250), (-1450, -7250, -145)), 3, 0, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0042 : BasePool := (.leaf ⟨((-625, -4730, -5650), (-5150,
    -3775, 3730), (-5270, 4250, -2975)), 3, 0, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0043 : BasePool := (.node gPool3p9_pool9Part0041
    gPool3p9_pool9Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0044 : BasePool := (.node gPool3p9_pool9Part0040
    gPool3p9_pool9Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0045 : BasePool := (.node gPool3p9_pool9Part0037
    gPool3p9_pool9Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0046 : BasePool := (.leaf ⟨((-2975, 6770, -50), (-4250,
    -1825,
    5770), (5270, 2350,
    4625)), 3, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0047 : BasePool := (.leaf ⟨((2975, -3230, 5950), (6650,
    175,
    -3230), (1270, 6650, 2975)),
    4, 0, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0048 : BasePool := (.node gPool3p9_pool9Part0046
    gPool3p9_pool9Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0049 : BasePool := (.leaf ⟨((-1855, 1870, 6910), (4570,
    -5185,
    2630), (5510, 4930, 145)),
    4, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0050 : BasePool := (.leaf ⟨((895, -6490, -3430), (-2690,
    -3505, 5930), (-6830, 530, -2785)), 4, 0,
    8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0051 : BasePool := (.node gPool3p9_pool9Part0049
    gPool3p9_pool9Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0052 : BasePool := (.node gPool3p9_pool9Part0048
    gPool3p9_pool9Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0053 : BasePool := (.leaf ⟨((2095, -5230, 4790), (-2570,
    -5215, -4570), (6610, -370,
    -3295)), 4, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0054 : BasePool := (.leaf ⟨((-5185, 1870, 4930), (-4730,
    -4705, -3190), (2330, -5390,
    4495)), 4, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0055 : BasePool := (.node gPool3p9_pool9Part0053
    gPool3p9_pool9Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0056 : BasePool := (.leaf ⟨((3243, 6624, -540), (6480,
    -3285,
    -1380), (-1476, 132,
    -7245)), 0, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0057 : BasePool := (.leaf ⟨((-819, 3108, -6660), (3108,
    6219,
    2520), (6660, -2520,
    -1995)), 0, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0058 : BasePool := (.node gPool3p9_pool9Part0056
    gPool3p9_pool9Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0059 : BasePool := (.node gPool3p9_pool9Part0055
    gPool3p9_pool9Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0060 : BasePool := (.node gPool3p9_pool9Part0052
    gPool3p9_pool9Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0061 : BasePool := (.node gPool3p9_pool9Part0045
    gPool3p9_pool9Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0062 : BasePool := (.node gPool3p9_pool9Part0030
    gPool3p9_pool9Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0063 : BasePool := (.leaf ⟨((-1995, 6840, -1980),
    (-3816, -2763, -5700), (-6012, -516, 4275)), 0, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0064 : BasePool := (.leaf ⟨((-435, -7380, -180),
    (-1044, -117, 7320), (-7308, 456, -1035)), 0, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0065 : BasePool := (.node gPool3p9_pool9Part0063
    gPool3p9_pool9Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0066 : BasePool := (.leaf ⟨((3213, -5100,
    4284), (-5484, -4725, -1512), (3780, -2520, -5835)), 0, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0067 : BasePool := (.leaf ⟨((5355, -4080,
    -3060), (-4992, -3285, -4356), (1044, 5220, -5133)), 0, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0068 : BasePool := (.node gPool3p9_pool9Part0066
    gPool3p9_pool9Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0069 : BasePool := (.node gPool3p9_pool9Part0065
    gPool3p9_pool9Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0070 : BasePool := (.leaf ⟨((5301, -1380, 4968), (-1380,
    -7245, -540), (4968, -540, -5451)), 0, 2, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0071 : BasePool := (.leaf ⟨((-5661, 4080, -2448), (-240,
    3555,
    6480), (4752, 5040, -2589)), 0, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0072 : BasePool := (.node gPool3p9_pool9Part0070
    gPool3p9_pool9Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0073 : BasePool := (.leaf ⟨((-3555, 6480, -240), (-5328,
    -3075, -4104), (-3696, -1800, 6147)), 0, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0074 : BasePool := (.leaf ⟨((-3075, -6480, 1800), (-5328,
    3555, 3696), (-4104, 240, -6147)), 0, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0075 : BasePool := (.node gPool3p9_pool9Part0073
    gPool3p9_pool9Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0076 : BasePool := (.node gPool3p9_pool9Part0072
    gPool3p9_pool9Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0077 : BasePool := (.node gPool3p9_pool9Part0069
    gPool3p9_pool9Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0078 : BasePool := (.leaf ⟨((-4131, 2520, 5592), (6120,
    1245,
    3960), (408, 6840, -2781)), 0,
    2, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0079 : BasePool := (.leaf ⟨((-405, 6720, -3060), (-7152,
    405,
    1836), (1836, 3060, 6477)), 0, 3, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0080 : BasePool := (.node gPool3p9_pool9Part0078
    gPool3p9_pool9Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0081 : BasePool := (.leaf ⟨((4725, 2520, 5100), (5688,
    -1995,
    -4284), (-84, 6660, -3213)), 0, 3, 1,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0082 : BasePool := (.leaf ⟨((-3837, 6120, -1584), (3816,
    765,
    -6288), (-5040, -4080, -3555)), 0, 3, 2,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0083 : BasePool := (.node gPool3p9_pool9Part0081
    gPool3p9_pool9Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0084 : BasePool := (.node gPool3p9_pool9Part0080
    gPool3p9_pool9Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0085 : BasePool := (.leaf ⟨((435, -7380, -180), (7308, 405,
    1056), (-1044, -240, 7317)), 0,
    3, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0086 : BasePool := (.leaf ⟨((5619, 4500, -1692), (3060,
    -5355,
    -4080), (-3708, 2400, -5931)), 0, 3,
    16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0087 : BasePool := (.node gPool3p9_pool9Part0085
    gPool3p9_pool9Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0088 : BasePool := (.leaf ⟨((-5931, -1692, -4080), (-3708,
    5619, 3060), (2400, 4500, -5355)), 0,
    4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0089 : BasePool := (.leaf ⟨((2589, -4752, 5040), (2448,
    5661,
    4080), (-6480, 240, 3555)), 0, 4, 8,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0090 : BasePool := (.node gPool3p9_pool9Part0088
    gPool3p9_pool9Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0091 : BasePool := (.node gPool3p9_pool9Part0087
    gPool3p9_pool9Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0092 : BasePool := (.node gPool3p9_pool9Part0084
    gPool3p9_pool9Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0093 : BasePool := (.node gPool3p9_pool9Part0077
    gPool3p9_pool9Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0094 : BasePool := (.leaf ⟨((-405, -5760, 4620), (1584,
    -4587,
    -5580), (7212,
    684, 1485)), 0, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0095 : BasePool := (.leaf ⟨((-2805, -3960, -5580), (-1224,
    -5643, 4620), (-6732,
    2676, 1485)), 0, 4, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0096 : BasePool := (.node gPool3p9_pool9Part0094
    gPool3p9_pool9Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0097 : BasePool := (.leaf ⟨((-5355, 3060, 4080), (4500, 51,
    5868), (2400,
    6732, -1899)), 0, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0098 : BasePool := (.leaf ⟨((3555, -5328, 3696), (-6480,
    -3075, 1800), (240, -4104,
    -6147)), 0, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0099 : BasePool := (.node gPool3p9_pool9Part0097
    gPool3p9_pool9Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0100 : BasePool := (.node gPool3p9_pool9Part0096
    gPool3p9_pool9Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0101 : BasePool := (.leaf ⟨((1035, 4536, 5748), (-6120,
    3723,
    -1836),
    (-4020, -4500, 4275)), 0, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0102 : BasePool := (.leaf ⟨((-4725, -1512, 5484), (2520,
    5835,
    3780),
    (-5100, 4284, -3213)), 0, 5, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0103 : BasePool := (.node gPool3p9_pool9Part0101
    gPool3p9_pool9Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0104 : BasePool := (.leaf ⟨((-7245, 540, -1380), (-540,
    5451,
    4968), (1380, 4968, -5301)), 0, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0105 : BasePool := (.leaf ⟨((-765, -2448, -6936), (6480,
    3075,
    -1800), (3480, -6264, 1827)), 0, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0106 : BasePool := (.node gPool3p9_pool9Part0104
    gPool3p9_pool9Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0107 : BasePool := (.node gPool3p9_pool9Part0103
    gPool3p9_pool9Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0108 : BasePool := (.node gPool3p9_pool9Part0100
    gPool3p9_pool9Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0109 : BasePool := (.leaf ⟨((2205, -6720,
    2160), (-6720, -2691, -1512), (2160, -1512, -6909)), 0, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0110 : BasePool := (.leaf ⟨((6525, 2088,
    -2784), (2520, 1245, 6840), (2400, -6984, 387)), 0, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0111 : BasePool := (.node gPool3p9_pool9Part0109
    gPool3p9_pool9Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0112 : BasePool := (.leaf ⟨((6165, -3372,
    -2304), (-4020, -4275, -4500), (720, 5004, -5397)), 0, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0113 : BasePool := (.leaf ⟨((6645, -3096,
    -972), (-3240, -6453, -1596), (-180, 1860, -7155)), 0, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0114 : BasePool := (.node gPool3p9_pool9Part0112
    gPool3p9_pool9Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0115 : BasePool := (.node gPool3p9_pool9Part0111
    gPool3p9_pool9Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0116 : BasePool := (.leaf ⟨((2805, 6120, -3060), (3960,
    -4149,
    -4668), (-5580, 132, -4851)), 0, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0117 : BasePool := (.leaf ⟨((765, -6288, -3816), (-4080,
    -3555, 5040), (-6120, 1584, -3837)), 0, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0118 : BasePool := (.node gPool3p9_pool9Part0116
    gPool3p9_pool9Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0119 : BasePool := (.leaf ⟨((-2805, 5364, 4248), (3060,
    -3123,
    5964), (6120, 4020, -1035)), 0, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0120 : BasePool := (.leaf ⟨((7393, -26, 170), (-26, 7057,
    2210), (-170, -2210, 7055)), 2, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0121 : BasePool := (.node gPool3p9_pool9Part0119
    gPool3p9_pool9Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0122 : BasePool := (.node gPool3p9_pool9Part0118
    gPool3p9_pool9Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0123 : BasePool := (.node gPool3p9_pool9Part0115
    gPool3p9_pool9Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0124 : BasePool := (.node gPool3p9_pool9Part0108
    gPool3p9_pool9Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0125 : BasePool := (.node gPool3p9_pool9Part0093
    gPool3p9_pool9Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0126 : BasePool := (.node gPool3p9_pool9Part0062
    gPool3p9_pool9Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0127 : BasePool := (.leaf ⟨((5665, 1870, 4370), (3502,
    -6239,
    -1870), (3214, 3502,
    -5665)), 2, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0128 : BasePool := (.leaf ⟨((895, 5110, 5270), (4922, 3521,
    -4250), (-5446, 4022, -2975)),
    2, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0129 : BasePool := (.node gPool3p9_pool9Part0127
    gPool3p9_pool9Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0130 : BasePool := (.leaf ⟨((5999, -1618, -4010), (-4270,
    -1135, -5930), (682, 7126,
    -1855)), 2, 1, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0131 : BasePool := (.leaf ⟨((-625, -5650, -4730), (7282,
    -1199, 470), (-1126, -4618,
    5665)), 2, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0132 : BasePool := (.node gPool3p9_pool9Part0130
    gPool3p9_pool9Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0133 : BasePool := (.node gPool3p9_pool9Part0129
    gPool3p9_pool9Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0134 : BasePool := (.leaf ⟨((1343, -4426, 5770), (-2074,
    -5857, -4010),
    (6970, -890, -2305)), 2, 1, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0135 : BasePool := (.leaf ⟨((4975, -2750, 4730), (638,
    6641,
    3190), (-5434,
    -1738, 4705)), 2, 4, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0136 : BasePool := (.node gPool3p9_pool9Part0134
    gPool3p9_pool9Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0137 : BasePool := (.leaf ⟨((-2767, 5606, -3950), (-1594,
    3617, 6250),
    (6670, 3190, -145)), 2, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0138 : BasePool := (.leaf ⟨((6239, -3502, 1870), (-3950,
    -5825, 2270), (398,
    -2914, -6785)), 2, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0139 : BasePool := (.node gPool3p9_pool9Part0137
    gPool3p9_pool9Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0140 : BasePool := (.node gPool3p9_pool9Part0136
    gPool3p9_pool9Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0141 : BasePool := (.node gPool3p9_pool9Part0133
    gPool3p9_pool9Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0142 : BasePool := (.leaf ⟨((4465, -3170, 4970), (3298,
    6511, 1190), (-4886, 1498, 5345)), 2, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0143 : BasePool := (.leaf ⟨((-1105, 3290, -6530), (-6902,
    1711,
    2030), (2414, 6398, 2815)), 2, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0144 : BasePool := (.node gPool3p9_pool9Part0142
    gPool3p9_pool9Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0145 : BasePool := (.leaf ⟨((-145, -6910, -2630), (-7250,
    -383,
    1406), (-1450, 2606, -6767)), 2, 5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0146 : BasePool := (.leaf ⟨((6545, -2290, -2570), (3230,
    2177,
    6286), (-1190, -6686, 2927)), 2, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0147 : BasePool := (.node gPool3p9_pool9Part0145
    gPool3p9_pool9Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0148 : BasePool := (.node gPool3p9_pool9Part0144
    gPool3p9_pool9Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0149 : BasePool := (.leaf ⟨((5105, -1930, 4990),
    (5350, 1777, -4786), (50, 6914, 2623)), 2, 6, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0150 : BasePool := (.leaf ⟨((-7265, 1198, 686), (-1330,
    -5089, -5198), (-370, -5230, 5215)), 2, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0151 : BasePool := (.node gPool3p9_pool9Part0149
    gPool3p9_pool9Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0152 : BasePool := (.leaf ⟨((6785, -694, -2858),
    (2570, -2095, 6610), (-1430, -7058, -1681)), 2, 6, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0153 : BasePool := (.leaf ⟨((-4945, 2870, 4690),
    (-2870, 4033, -5494), (-4690, -5494, -1583)), 2, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0154 : BasePool := (.node gPool3p9_pool9Part0152
    gPool3p9_pool9Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0155 : BasePool := (.node gPool3p9_pool9Part0151
    gPool3p9_pool9Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0156 : BasePool := (.node gPool3p9_pool9Part0148
    gPool3p9_pool9Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0157 : BasePool := (.node gPool3p9_pool9Part0141
    gPool3p9_pool9Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0158 : BasePool := (.leaf ⟨((7055, 2198, 286), (1190,
    -4561,
    5698), (1870, -5390, -4705)), 2, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0159 : BasePool := (.leaf ⟨((337, 7310, 1066), (3250,
    -1105,
    6550), (6634, 170, -3263)), 3, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0160 : BasePool := (.node gPool3p9_pool9Part0158
    gPool3p9_pool9Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0161 : BasePool := (.leaf ⟨((-7265, 1370, -170), (1286,
    6385,
    -3502), (-502, -3470, -6511)), 3, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0162 : BasePool := (.leaf ⟨((5263, -1150, -5066), (3470,
    6145,
    2210), (3866, -3950, 4913)), 3, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0163 : BasePool := (.node gPool3p9_pool9Part0161
    gPool3p9_pool9Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0164 : BasePool := (.node gPool3p9_pool9Part0160
    gPool3p9_pool9Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0165 : BasePool := (.leaf ⟨((271, 6830, -2822), (-5678,
    -1615,
    -4454), (-4730, 2330, 5185)), 3, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0166 : BasePool := (.leaf ⟨((-4031, 2030, -5858), (-5858,
    -3535, 2806), (-2030, 6170, 3535)), 3, 2, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0167 : BasePool := (.node gPool3p9_pool9Part0165
    gPool3p9_pool9Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0168 : BasePool := (.leaf ⟨((6385, -70, 3730), (2534,
    -5345,
    -4438), (2738, 5110, -4591)), 3, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0169 : BasePool := (.leaf ⟨((-4577, -5410, -2114), (1490,
    -3695, 6230), (-5614, 3430, 3377)), 3, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0170 : BasePool := (.node gPool3p9_pool9Part0168
    gPool3p9_pool9Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0171 : BasePool := (.node gPool3p9_pool9Part0167
    gPool3p9_pool9Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0172 : BasePool := (.node gPool3p9_pool9Part0164
    gPool3p9_pool9Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0173 : BasePool := (.leaf ⟨((6239, 1870, -3502), (3502,
    -5665,
    3214), (-1870, -4370,
    -5665)), 3, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0174 : BasePool := (.leaf ⟨((1679, -3122, -6490), (1330,
    -6415, 3430), (-7078, -1946,
    -895)), 3, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0175 : BasePool := (.node gPool3p9_pool9Part0173
    gPool3p9_pool9Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0176 : BasePool := (.leaf ⟨((-1343, -7126, 1450), (-7174,
    1057, -1450), (1190,
    -1670, -7105)), 3, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0177 : BasePool := (.leaf ⟨((6335, -314, -3802), (3430,
    3695,
    5410), (1670, -6398,
    3311)), 3, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0178 : BasePool := (.node gPool3p9_pool9Part0176
    gPool3p9_pool9Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0179 : BasePool := (.node gPool3p9_pool9Part0175
    gPool3p9_pool9Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0180 : BasePool := (.leaf ⟨((4655, 2002, -5386), (-2290,
    -5711, -4102),
    (-5270, 4250, -2975)), 3, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0181 : BasePool := (.leaf ⟨((4655, 3430, 4610), (5270,
    -4913,
    -1666),
    (2290, 4334, -5537)), 3, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0182 : BasePool := (.node gPool3p9_pool9Part0180
    gPool3p9_pool9Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0183 : BasePool := (.leaf ⟨((5599, 4682, 1190), (3850,
    -5425,
    3230),
    (2918, -1826, -6545)), 4, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0184 : BasePool := (.leaf ⟨((2431, -5542, 4250), (3670,
    -2815,
    -5770),
    (5942, 4006, 1825)), 4, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0185 : BasePool := (.node gPool3p9_pool9Part0183
    gPool3p9_pool9Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0186 : BasePool := (.node gPool3p9_pool9Part0182
    gPool3p9_pool9Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0187 : BasePool := (.node gPool3p9_pool9Part0179
    gPool3p9_pool9Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0188 : BasePool := (.node gPool3p9_pool9Part0172
    gPool3p9_pool9Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0189 : BasePool := (.node gPool3p9_pool9Part0157
    gPool3p9_pool9Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0190 : BasePool := (.leaf ⟨((-5887,
    4234, 1450), (-3034, -5537, 3850), (3290, 2470, 6145)), 4, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0191 : BasePool := (.leaf ⟨((-5999, -682,
    -4270), (4010, 1855, -5930), (1618, -7126, -1135)), 4, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0192 : BasePool := (.node gPool3p9_pool9Part0190
    gPool3p9_pool9Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0193 : BasePool := (.leaf ⟨((-6815,
    -70, 2870), (2842, 881, 6770), (-406, 7342, -785)), 4, 1, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0194 : BasePool := (.leaf ⟨((-4591, 2662,
    -5150), (5770, 2735, -3730), (562, -6334, -3775)), 4, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0195 : BasePool := (.node gPool3p9_pool9Part0193
    gPool3p9_pool9Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0196 : BasePool := (.node gPool3p9_pool9Part0192
    gPool3p9_pool9Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0197 : BasePool := (.leaf ⟨((2975, 5650, 3730), (6562,
    -3409,
    -70), (1666, 3338, -6385)), 4, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0198 : BasePool := (.leaf ⟨((65,
    2470, 6970), (-7306, -1055, 442), (1142, -6890, 2431)), 4, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0199 : BasePool := (.node gPool3p9_pool9Part0197
    gPool3p9_pool9Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0200 : BasePool := (.leaf ⟨((3103,
    -1450, 6554), (-5350, -4895, 1450), (4054, -5350, -3103)), 4, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0201 : BasePool := (.leaf ⟨((5615,
    -4130, 2470), (1646, 5215, 4978), (-4522, -3230, 4879)), 4, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0202 : BasePool := (.node gPool3p9_pool9Part0200
    gPool3p9_pool9Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0203 : BasePool := (.node gPool3p9_pool9Part0199
    gPool3p9_pool9Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0204 : BasePool := (.node gPool3p9_pool9Part0196
    gPool3p9_pool9Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0205 : BasePool := (.leaf ⟨((4913, -2210, -5066), (-3950,
    -6145, -1150), (-3866, 3470, -5263)), 4, 2, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0206 : BasePool := (.leaf ⟨((-2465, 2030, -6670), (-4046,
    5345, 3122), (5678, 4690, -671)), 4, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0207 : BasePool := (.node gPool3p9_pool9Part0205
    gPool3p9_pool9Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0208 : BasePool := (.leaf ⟨((1105, -6970, 2210), (6694, 65,
    -3142), (2942, 2470, 6319)), 4, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0209 : BasePool := (.leaf ⟨((1343, 5770, 4426), (-6970,
    2305,
    -890), (-2074, -4010, 5857)), 4, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0210 : BasePool := (.node gPool3p9_pool9Part0208
    gPool3p9_pool9Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0211 : BasePool := (.node gPool3p9_pool9Part0207
    gPool3p9_pool9Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0212 : BasePool := (.leaf ⟨((-833, -7150, 1694), (-1870,
    1855,
    6910), (-7106, 350, -2017)), 4, 3,
    18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0213 : BasePool := (.leaf ⟨((-5425, 3850, -3230), (4682,
    5599,
    -1190), (1826, -2918, -6545)), 4, 4, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0214 : BasePool := (.node gPool3p9_pool9Part0212
    gPool3p9_pool9Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0215 : BasePool := (.leaf ⟨((-2095, 6610, -2570), (7058,
    1681,
    -1430), (-694, -2858, -6785)), 4, 4,
    8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0216 : BasePool := (.leaf ⟨((-6545, 3410, 470), (238, -559,
    7370), (3434, 6538, 385)), 4, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0217 : BasePool := (.node gPool3p9_pool9Part0215
    gPool3p9_pool9Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0218 : BasePool := (.node gPool3p9_pool9Part0214
    gPool3p9_pool9Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0219 : BasePool := (.node gPool3p9_pool9Part0211
    gPool3p9_pool9Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0220 : BasePool := (.node gPool3p9_pool9Part0204
    gPool3p9_pool9Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0221 : BasePool := (.leaf ⟨((6415, 3542, -994), (-3430,
    6481,
    958), (1330, -370,
    7265)), 4, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0222 : BasePool := (.leaf ⟨((7105, -1450, -1450), (1190,
    -1343, 7174), (-1670, -7126,
    -1057)), 4, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0223 : BasePool := (.node gPool3p9_pool9Part0221
    gPool3p9_pool9Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0224 : BasePool := (.leaf ⟨((2465, -4930, 4930), (6902,
    2465,
    -986), (-986, 4930,
    5423)), 2, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0225 : BasePool := (.leaf ⟨((145, -6670, -3190), (4930,
    2465,
    -4930), (5510, -2030, 4495)),
    4, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0226 : BasePool := (.node gPool3p9_pool9Part0224
    gPool3p9_pool9Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0227 : BasePool := (.node gPool3p9_pool9Part0223
    gPool3p9_pool9Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0228 : BasePool := (.leaf ⟨((3281, 6358, 1870), (-6358,
    2431,
    2890), (1870, -2890,
    6545)), 4, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0229 : BasePool := (.leaf ⟨((2431, -5542, 4250), (-442,
    4369,
    5950), (-6970, -2210, 1105)),
    4, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0230 : BasePool := (.node gPool3p9_pool9Part0228
    gPool3p9_pool9Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0231 : BasePool := (.leaf ⟨((-5249, -3190, -4118), (1682,
    4495, -5626), (4930, -4930,
    -2465)), 3, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0232 : BasePool := (.leaf ⟨((3555, 5040, -4080), (-4080,
    5355,
    3060), (5040, 780, 5355)),
    0, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0233 : BasePool := (.node gPool3p9_pool9Part0231
    gPool3p9_pool9Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0234 : BasePool := (.node gPool3p9_pool9Part0230
    gPool3p9_pool9Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0235 : BasePool := (.node gPool3p9_pool9Part0227
    gPool3p9_pool9Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0236 : BasePool := (.leaf ⟨((-527, -6970, 2414), (-986,
    2465,
    6902), (-7310,
    170, -1105)), 4, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0237 : BasePool := (.leaf ⟨((-765, 3480, -6480), (-6120,
    -3915, -1380), (-4080, 5220,
    3285)), 0, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0238 : BasePool := (.node gPool3p9_pool9Part0236
    gPool3p9_pool9Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0239 : BasePool := (.leaf ⟨((-335, -3970, 6230), (7030,
    1745,
    1490), (-2270, 5990,
    3695)), 4, 0, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0240 : BasePool := (.leaf ⟨((1615, -6970, -1870), (-1870,
    -2255, 6790), (-6970, -1010,
    -2255)), 4, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0241 : BasePool := (.node gPool3p9_pool9Part0239
    gPool3p9_pool9Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0242 : BasePool := (.node gPool3p9_pool9Part0238
    gPool3p9_pool9Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0243 : BasePool := (.leaf ⟨((2975, 5950, 3230), (4250,
    1105,
    -5950),
    (-5270, 4250, -2975)), 3, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0244 : BasePool := (.leaf ⟨((-3555, 240, 6480), (-6480,
    -405,
    -3540), (240,
    -7380, 405)), 0, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0245 : BasePool := (.node gPool3p9_pool9Part0243
    gPool3p9_pool9Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0246 : BasePool := (.leaf ⟨((4275, 5700, 1980), (4500,
    -1395,
    -5700),
    (-4020, 4500, -4275)), 0, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0247 : BasePool := (.leaf ⟨((6545, -2890, 1870), (986,
    5423,
    4930), (-3298,
    -4114, 5185)), 2, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0248 : BasePool := (.node gPool3p9_pool9Part0246
    gPool3p9_pool9Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0249 : BasePool := (.node gPool3p9_pool9Part0245
    gPool3p9_pool9Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0250 : BasePool := (.node gPool3p9_pool9Part0242
    gPool3p9_pool9Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0251 : BasePool := (.node gPool3p9_pool9Part0235
    gPool3p9_pool9Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0252 : BasePool := (.node gPool3p9_pool9Part0220
    gPool3p9_pool9Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0253 : BasePool := (.node gPool3p9_pool9Part0189
    gPool3p9_pool9Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0254 : BasePool := (.node gPool3p9_pool9Part0126
    gPool3p9_pool9Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0255 : BasePool := (.leaf ⟨((-1615, 5678, -4454), (4930,
    -2465, -4930), (-5270, -4046, -3247)), 2, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0256 : BasePool := (.leaf ⟨((-799, 5950, 4318), (7310,
    1105,
    -170), (-782, 4250, -6001)), 4, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0257 : BasePool := (.node gPool3p9_pool9Part0255
    gPool3p9_pool9Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0258 : BasePool := (.leaf ⟨((3505, -5510, 3470), (-5710,
    -4495, -1370), (3130, -2030, -6385)), 2, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0259 : BasePool := (.leaf ⟨((-1615, -7030, 1630), (4930,
    145,
    5510), (-5270, 2290, 4655)), 2, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0260 : BasePool := (.node gPool3p9_pool9Part0258
    gPool3p9_pool9Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0261 : BasePool := (.node gPool3p9_pool9Part0257
    gPool3p9_pool9Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0262 : BasePool := (.leaf ⟨((-3905, 3890, -4930), (-790,
    5455,
    4930), (6230, 3130, -2465)), 4, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0263 : BasePool := (.leaf ⟨((-1135, -5570, -4730), (-5930,
    -2095, 3890), (-4270, 4390, -4145)), 4, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0264 : BasePool := (.node gPool3p9_pool9Part0262
    gPool3p9_pool9Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0265 : BasePool := (.leaf ⟨((-1035, -4020, 6120), (-5964,
    -3123, -3060), (4248, -5364, -2805)), 0, 4, 1,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0266 : BasePool := (.leaf ⟨((6813, -2784, 720), (-2400,
    -6525,
    -2520), (1584, 2088, -6915)), 0, 4, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0267 : BasePool := (.node gPool3p9_pool9Part0265
    gPool3p9_pool9Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0268 : BasePool := (.node gPool3p9_pool9Part0264
    gPool3p9_pool9Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0269 : BasePool := (.node gPool3p9_pool9Part0261
    gPool3p9_pool9Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0270 : BasePool := (.leaf ⟨((2735, 3470, -5930), (478,
    6271,
    3890), (6854, -1822,
    2095)), 2, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0271 : BasePool := (.leaf ⟨((-5425, 4270, -2650), (274,
    4145,
    6118), (5018, 4390, -3199)),
    3, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0272 : BasePool := (.node gPool3p9_pool9Part0270
    gPool3p9_pool9Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0273 : BasePool := (.leaf ⟨((1903, 4370, 5654), (5150,
    -4895,
    2050), (4954, 3410, -4303)),
    4, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0274 : BasePool := (.leaf ⟨((-961, 5098, -5270), (-3190,
    4495,
    4930), (6602, 2914, 1615)), 4, 4, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0275 : BasePool := (.node gPool3p9_pool9Part0273
    gPool3p9_pool9Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0276 : BasePool := (.node gPool3p9_pool9Part0272
    gPool3p9_pool9Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0277 : BasePool := (.leaf ⟨((1057, -7126, 1670), (-7174,
    -1343, -1190), (1450, -1450,
    -7105)), 4, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0278 : BasePool := (.leaf ⟨((-1855, 6910, 1870), (-350,
    -2017,
    7106), (7150, 1694, 833)),
    4, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0279 : BasePool := (.node gPool3p9_pool9Part0277
    gPool3p9_pool9Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0280 : BasePool := (.leaf ⟨((-1105, 5746, 4522), (5230,
    -2575,
    4550), (5110, 3878, -3679)),
    4, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0281 : BasePool := (.leaf ⟨((-5423, -4930, 986), (986,
    -2465,
    -6902), (4930, -4930, 2465)), 4, 2,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0282 : BasePool := (.node gPool3p9_pool9Part0280
    gPool3p9_pool9Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0283 : BasePool := (.node gPool3p9_pool9Part0279
    gPool3p9_pool9Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0284 : BasePool := (.node gPool3p9_pool9Part0276
    gPool3p9_pool9Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0285 : BasePool := (.node gPool3p9_pool9Part0269
    gPool3p9_pool9Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0286 : BasePool := (.leaf ⟨((145, 1450, -7250), (-1450,
    -7105,
    -1450),
    (-7250, 1450, 145)), 1, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0287 : BasePool := (.leaf ⟨((-7105, 1450, 1450), (-1450,
    145,
    -7250), (-1450,
    -7250, 145)), 4, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0288 : BasePool := (.node gPool3p9_pool9Part0286
    gPool3p9_pool9Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0289 : BasePool := (.leaf ⟨((-5185, -1870, -4930), (5270,
    -1615, -4930), (170,
    -6970, 2465)), 1, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0290 : BasePool := (.leaf ⟨((-4131, -6120, -408), (408,
    -765,
    7344), (-6120, 4080,
    765)), 0, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0291 : BasePool := (.node gPool3p9_pool9Part0289
    gPool3p9_pool9Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0292 : BasePool := (.node gPool3p9_pool9Part0288
    gPool3p9_pool9Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0293 : BasePool := (.leaf ⟨((-4495, -4930, 3190), (-5626,
    2465, -4118),
    (1682, -4930, -5249)), 2, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0294 : BasePool := (.leaf ⟨((3857, 5510, -3074), (2030,
    -4495,
    -5510),
    (-5974, 2030, -3857)), 2, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0295 : BasePool := (.node gPool3p9_pool9Part0293
    gPool3p9_pool9Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0296 : BasePool := (.leaf ⟨((-6641, 3190, 638), (-638, 145,
    -7366),
    (-3190, -6670, 145)), 2, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0297 : BasePool := (.leaf ⟨((-145, 7250, 1450), (5510,
    1073,
    -4814), (-4930,
    986, -5423)), 2, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0298 : BasePool := (.node gPool3p9_pool9Part0296
    gPool3p9_pool9Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0299 : BasePool := (.node gPool3p9_pool9Part0295
    gPool3p9_pool9Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0300 : BasePool := (.node gPool3p9_pool9Part0292
    gPool3p9_pool9Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0301 : BasePool := (.leaf ⟨((-145, 6554, -3422), (4930,
    -2465, -4930), (-5510, -2378, -4321)), 2, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0302 : BasePool := (.leaf ⟨((4321, -4930, -3422), (2378,
    -2465, 6554), (-5510, -4930, 145)), 3, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0303 : BasePool := (.node gPool3p9_pool9Part0301
    gPool3p9_pool9Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0304 : BasePool := (.leaf ⟨((2639, 6670, -1798), (6902,
    -2465, 986), (290, -2030, -7105)), 3, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0305 : BasePool := (.leaf ⟨((-2465, -4930, 4930), (-6554,
    -145,
    -3422), (2378, -5510, -4321)), 3, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0306 : BasePool := (.node gPool3p9_pool9Part0304
    gPool3p9_pool9Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0307 : BasePool := (.node gPool3p9_pool9Part0303
    gPool3p9_pool9Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0308 : BasePool := (.leaf ⟨((4495, 5510, 2030),
    (2030, -3857, 5974), (5510, -3074, -3857)), 4, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0309 : BasePool := (.leaf ⟨((-4031, -5510, 2842),
    (-5858, 4495, 406), (-2030, -2030, -6815)), 1, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0310 : BasePool := (.node gPool3p9_pool9Part0308
    gPool3p9_pool9Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0311 : BasePool := (.leaf ⟨((-7105, -986,
    -1798), (2030, -2465, -6670), (290, -6902, 2639)), 3, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0312 : BasePool := (.leaf ⟨((-145, -7250, -1450),
    (-5510, 1073, -4814), (4930, 986, -5423)), 3, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0313 : BasePool := (.node gPool3p9_pool9Part0311
    gPool3p9_pool9Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0314 : BasePool := (.node gPool3p9_pool9Part0310
    gPool3p9_pool9Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0315 : BasePool := (.node gPool3p9_pool9Part0307
    gPool3p9_pool9Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0316 : BasePool := (.node gPool3p9_pool9Part0300
    gPool3p9_pool9Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0317 : BasePool := (.node gPool3p9_pool9Part0285
    gPool3p9_pool9Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0318 : BasePool := (.leaf ⟨((1711, 6902, -2030), (-2030,
    2465,
    6670), (6902, -986, 2465)), 3, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0319 : BasePool := (.leaf ⟨((-4031, -2842, -5510), (-2030,
    6815, -2030), (5858, 406, -4495)), 3, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0320 : BasePool := (.node gPool3p9_pool9Part0318
    gPool3p9_pool9Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0321 : BasePool := (.leaf ⟨((6815, 2030, 2030), (-406,
    -4495,
    5858), (2842, -5510, -4031)), 1, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0322 : BasePool := (.leaf ⟨((-3103, -1450, 6554), (6670,
    145,
    3190), (-754, 7250, 1247)), 1, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0323 : BasePool := (.node gPool3p9_pool9Part0321
    gPool3p9_pool9Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0324 : BasePool := (.node gPool3p9_pool9Part0320
    gPool3p9_pool9Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0325 : BasePool := (.leaf ⟨((-7105, 290, 2030), (1798,
    -2639,
    6670), (986, 6902, 2465)), 1, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0326 : BasePool := (.leaf ⟨((7395, 0, 0), (0, 7125, 1980),
    (0,
    -1980, 7125)), 0, 0, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0327 : BasePool := (.node gPool3p9_pool9Part0325
    gPool3p9_pool9Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0328 : BasePool := (.leaf ⟨((-2205, -4080, 5760), (2160,
    5355,
    4620), (-6720, 3060, -405)), 0, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0329 : BasePool := (.leaf ⟨((1995, 6840, -1980), (-2520,
    -1245, -6840), (-6660, 2520, 1995)), 0, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0330 : BasePool := (.node gPool3p9_pool9Part0328
    gPool3p9_pool9Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0331 : BasePool := (.node gPool3p9_pool9Part0327
    gPool3p9_pool9Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0332 : BasePool := (.node gPool3p9_pool9Part0324
    gPool3p9_pool9Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0333 : BasePool := (.leaf ⟨((-2805, -6120, 3060), (-6840,
    2595, -1080), (-180, -3240, -6645)), 0,
    0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0334 : BasePool := (.leaf ⟨((-2325, -6480, 2700), (-6480,
    3075, 1800), (-2700, -1800, -6645)), 0, 0,
    5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0335 : BasePool := (.node gPool3p9_pool9Part0333
    gPool3p9_pool9Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0336 : BasePool := (.leaf ⟨((7125, 0, 1980), (0, 7395, 0),
    (-1980, 0, 7125)), 0, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0337 : BasePool := (.leaf ⟨((6525, 2400, 2520), (0, 5355,
    -5100), (-3480, 4500, 4725)), 0, 0, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0338 : BasePool := (.node gPool3p9_pool9Part0336
    gPool3p9_pool9Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0339 : BasePool := (.node gPool3p9_pool9Part0335
    gPool3p9_pool9Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0340 : BasePool := (.leaf ⟨((-6545, 1870, -2890), (1870,
    -3281, -6358), (-2890, -6358, 2431)), 2, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0341 : BasePool := (.leaf ⟨((-799, -4318, 5950), (782,
    -6001,
    -4250), (7310, 170, 1105)), 2, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0342 : BasePool := (.node gPool3p9_pool9Part0340
    gPool3p9_pool9Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0343 : BasePool := (.leaf ⟨((-6001, -170, 4318), (4250,
    1105,
    5950), (-782, 7310, -799)), 4, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0344 : BasePool := (.leaf ⟨((-6645, -3060, -1080), (-180,
    2805, -6840), (3240, -6120, -2595)), 0, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0345 : BasePool := (.node gPool3p9_pool9Part0343
    gPool3p9_pool9Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0346 : BasePool := (.node gPool3p9_pool9Part0342
    gPool3p9_pool9Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0347 : BasePool := (.node gPool3p9_pool9Part0339
    gPool3p9_pool9Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0348 : BasePool := (.node gPool3p9_pool9Part0332
    gPool3p9_pool9Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0349 : BasePool := (.leaf ⟨((-405, 6480, -3540), (-240,
    -3555,
    -6480), (-7380, -240, 405)),
    0, 0, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0350 : BasePool := (.leaf ⟨((-6545, 238, 3434), (-3230,
    -2975,
    -5950), (1190, -6766, 2737)), 2, 5,
    0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0351 : BasePool := (.node gPool3p9_pool9Part0349
    gPool3p9_pool9Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0352 : BasePool := (.leaf ⟨((5185, -4930, -1870), (4114,
    5423,
    -2890), (3298, 986, 6545)), 4, 4,
    0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0353 : BasePool := (.leaf ⟨((-1105, 5950, -4250), (-2210,
    -4369, -5542), (-6970, 442, 2431)), 4, 5, 0,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0354 : BasePool := (.node gPool3p9_pool9Part0352
    gPool3p9_pool9Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0355 : BasePool := (.node gPool3p9_pool9Part0351
    gPool3p9_pool9Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0356 : BasePool := (.leaf ⟨((4725, -4500, -3480), (5100,
    5355,
    0), (2520, -2400, 6525)), 0,
    0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0357 : BasePool := (.leaf ⟨((-7055, 2210, 170), (-1870,
    -6239,
    3502), (1190, 3298, 6511)), 4, 6, 0,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0358 : BasePool := (.node gPool3p9_pool9Part0356
    gPool3p9_pool9Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0359 : BasePool := (.leaf ⟨((3915, 3480, -5220), (1080,
    -6435,
    -3480), (-6180, 1080, -3915)), 0, 0,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0360 : BasePool := (.leaf ⟨((3915, 5220, 3480), (-1380,
    -3285,
    6480), (6120, -4080, -765)), 0, 0, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0361 : BasePool := (.node gPool3p9_pool9Part0359
    gPool3p9_pool9Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0362 : BasePool := (.node gPool3p9_pool9Part0358
    gPool3p9_pool9Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0363 : BasePool := (.node gPool3p9_pool9Part0355
    gPool3p9_pool9Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0364 : BasePool := (.leaf ⟨((-5185, -4930, -1870), (-4318,
    2465, 5474), (-3026,
    4930, -4607)), 1, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0365 : BasePool := (.leaf ⟨((4879, -4522, -3230), (4522,
    5729,
    -1190), (3230, -1190,
    6545)), 3, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0366 : BasePool := (.node gPool3p9_pool9Part0364
    gPool3p9_pool9Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0367 : BasePool := (.leaf ⟨((-4275, -4500, -4020), (5700,
    -1395, -4500), (1980,
    -5700, 4275)), 0, 0, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0368 : BasePool := (.leaf ⟨((-405, -3540, 6480), (-7380,
    405,
    -240), (-240, -6480,
    -3555)), 0, 0, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0369 : BasePool := (.node gPool3p9_pool9Part0367
    gPool3p9_pool9Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0370 : BasePool := (.node gPool3p9_pool9Part0366
    gPool3p9_pool9Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0371 : BasePool := (.leaf ⟨((-4913, 5270, 1666), (5066,
    5185,
    -1462),
    (-2210, 170, -7055)), 3, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0372 : BasePool := (.leaf ⟨((2205, 2160, -6720), (-4080,
    -5355, -3060),
    (-5760, 4620, -405)), 0, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0373 : BasePool := (.node gPool3p9_pool9Part0371
    gPool3p9_pool9Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0374 : BasePool := (.leaf ⟨((7135, 1870, -530), (1930,
    -7055,
    1090),
    (-230, -1190, -7295)), 1, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0375 : BasePool := (.leaf ⟨((-1055, -4930, 5410), (-6070,
    -2465, -3430),
    (4090, -4930, -3695)), 3, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0376 : BasePool := (.node gPool3p9_pool9Part0374
    gPool3p9_pool9Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0377 : BasePool := (.node gPool3p9_pool9Part0373
    gPool3p9_pool9Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0378 : BasePool := (.node gPool3p9_pool9Part0370
    gPool3p9_pool9Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0379 : BasePool := (.node gPool3p9_pool9Part0363
    gPool3p9_pool9Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0380 : BasePool := (.node gPool3p9_pool9Part0348
    gPool3p9_pool9Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0381 : BasePool := (.node gPool3p9_pool9Part0317
    gPool3p9_pool9Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0382 : BasePool := (.leaf ⟨((3185, -230, -6670), (6670,
    -145,
    3190), (-230, -7390, 145)), 3, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0383 : BasePool := (.leaf ⟨((-1135,
    -4270, 5930), (4730, 4145, 3890), (-5570, 4390, 2095)), 1, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0384 : BasePool := (.node gPool3p9_pool9Part0382
    gPool3p9_pool9Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0385 : BasePool := (.leaf ⟨((2095,
    4390, -5570), (3890, 4145, 4730), (5930, -4270, -1135)), 1, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0386 : BasePool := (.leaf ⟨((7055, -1870,
    1190), (170, 4415, 5930), (-2210, -5630, 4255)), 1, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0387 : BasePool := (.node gPool3p9_pool9Part0385
    gPool3p9_pool9Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0388 : BasePool := (.node gPool3p9_pool9Part0384
    gPool3p9_pool9Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0389 : BasePool := (.leaf ⟨((545,
    -6970, 2410), (-2030, -2465, -6670), (7090, -170, -2095)), 2, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0390 : BasePool := (.leaf ⟨((-6785,
    1870, 2270), (-2570, -6545, -2290), (1430, -2890, 6655)), 2, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0391 : BasePool := (.node gPool3p9_pool9Part0389
    gPool3p9_pool9Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0392 : BasePool := (.leaf ⟨((2095,
    -1310, -6970), (-1910, 6895, -1870), (6830, 2330, 1615)), 2, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0393 : BasePool := (.leaf ⟨((2255, 5570,
    -4310), (4970, -4465, -3170), (-4990, -1930, -5105)), 2, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0394 : BasePool := (.node gPool3p9_pool9Part0392
    gPool3p9_pool9Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0395 : BasePool := (.node gPool3p9_pool9Part0391
    gPool3p9_pool9Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0396 : BasePool := (.node gPool3p9_pool9Part0388
    gPool3p9_pool9Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0397 : BasePool := (.leaf ⟨((5185, 5230, -670), (-170,
    1105,
    7310), (5270, -5110, 895)), 2, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0398 : BasePool := (.leaf ⟨((-6545, -2570, -2290), (1870,
    -6785, 2270), (-2890, 1430, 6655)), 2, 0, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0399 : BasePool := (.node gPool3p9_pool9Part0397
    gPool3p9_pool9Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0400 : BasePool := (.leaf ⟨((-5615, 2630, 4030), (4130,
    -545,
    6110), (2470, 6890, -1055)), 3, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0401 : BasePool := (.leaf ⟨((-2785, -530, 6830), (-5930,
    -3505, -2690), (3430, -6490, 895)), 3, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0402 : BasePool := (.node gPool3p9_pool9Part0400
    gPool3p9_pool9Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0403 : BasePool := (.node gPool3p9_pool9Part0399
    gPool3p9_pool9Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0404 : BasePool := (.leaf ⟨((-5185, -170, 5270), (-3470,
    -5455, -3590), (3970, -4990, 3745)), 3, 0, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0405 : BasePool := (.leaf ⟨((-1855, -5930, 4010), (-3730,
    -2735, -5770), (6110, -3470, -2305)), 3, 0, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0406 : BasePool := (.node gPool3p9_pool9Part0404
    gPool3p9_pool9Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0407 : BasePool := (.leaf ⟨((5215, 4970, -1670), (-4130,
    5345,
    3010), (3230, -1190, 6545)), 3, 0, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0408 : BasePool := (.leaf ⟨((-2305, -3470, 6110), (-5770,
    -2735, -3730), (4010, -5930, -1855)), 3, 0, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0409 : BasePool := (.node gPool3p9_pool9Part0407
    gPool3p9_pool9Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0410 : BasePool := (.node gPool3p9_pool9Part0406
    gPool3p9_pool9Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0411 : BasePool := (.node gPool3p9_pool9Part0403
    gPool3p9_pool9Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0412 : BasePool := (.node gPool3p9_pool9Part0396
    gPool3p9_pool9Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0413 : BasePool := (.leaf ⟨((-3505, -2690, 5930), (-6490,
    895,
    -3430), (530,
    -6830, -2785)), 3, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0414 : BasePool := (.leaf ⟨((-1055, -4030, 6110), (2470,
    5615,
    4130), (-6890,
    2630, 545)), 4, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0415 : BasePool := (.node gPool3p9_pool9Part0413
    gPool3p9_pool9Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0416 : BasePool := (.leaf ⟨((-5825, 4550, 230), (2270,
    2575,
    6550), (3950,
    5230, -3425)), 4, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0417 : BasePool := (.leaf ⟨((7011, 0, 2352), (0, -7395, 0),
    (2352, 0, -7011)), 0,
    3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0418 : BasePool := (.node gPool3p9_pool9Part0416
    gPool3p9_pool9Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0419 : BasePool := (.node gPool3p9_pool9Part0415
    gPool3p9_pool9Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0420 : BasePool := (.leaf ⟨((-1131, 0, 7308), (5040, 5355,
    780), (-5292, 5100, -819)),
    0, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0421 : BasePool := (.leaf ⟨((5355, 4080, 3060), (-3648,
    6165,
    -1836), (-3564, -180, 6477)), 0, 3,
    4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0422 : BasePool := (.node gPool3p9_pool9Part0420
    gPool3p9_pool9Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0423 : BasePool := (.leaf ⟨((7029, 1428, -1800), (-2028,
    6579,
    -2700), (1080, 3060, 6645)), 0, 4,
    2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0424 : BasePool := (.leaf ⟨((7155, 1860, 180), (1596,
    -6453,
    3240), (972, -3096, -6645)), 0, 4, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0425 : BasePool := (.node gPool3p9_pool9Part0423
    gPool3p9_pool9Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0426 : BasePool := (.node gPool3p9_pool9Part0422
    gPool3p9_pool9Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0427 : BasePool := (.node gPool3p9_pool9Part0419
    gPool3p9_pool9Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0428 : BasePool := (.leaf ⟨((-4149, 5832, 1860), (-2232,
    651,
    -7020), (-5700, -4500,
    1395)), 0, 4, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0429 : BasePool := (.leaf ⟨((-5355, 4080, -3060), (2400,
    5931,
    3708), (4500, 1692,
    -5619)), 0, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0430 : BasePool := (.node gPool3p9_pool9Part0428
    gPool3p9_pool9Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0431 : BasePool := (.leaf ⟨((5355, 0, 5100), (5040, 1131,
    -5292), (-780, 7308,
    819)), 0, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0432 : BasePool := (.leaf ⟨((-5355, 1044, 4992), (3060,
    -5133,
    4356), (4080, 5220, 3285)),
    0, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0433 : BasePool := (.node gPool3p9_pool9Part0431
    gPool3p9_pool9Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0434 : BasePool := (.node gPool3p9_pool9Part0430
    gPool3p9_pool9Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0435 : BasePool := (.leaf ⟨((-2015, -1430, 6970), (3170,
    6305,
    2210), (-6370, 3590,
    -1105)), 1, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0436 : BasePool := (.leaf ⟨((5425, 4270, 2650), (3850,
    -1025,
    -6230), (-3230, 5950,
    -2975)), 1, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0437 : BasePool := (.node gPool3p9_pool9Part0435
    gPool3p9_pool9Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0438 : BasePool := (.leaf ⟨((145, -2630, 6910), (-4930,
    -5185,
    -1870), (5510,
    -4570, -1855)), 1, 0, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0439 : BasePool := (.leaf ⟨((-1615, -4930, 5270), (-7030,
    -145, -2290), (1630,
    -5510, -4655)), 1, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0440 : BasePool := (.node gPool3p9_pool9Part0438
    gPool3p9_pool9Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0441 : BasePool := (.node gPool3p9_pool9Part0437
    gPool3p9_pool9Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0442 : BasePool := (.node gPool3p9_pool9Part0434
    gPool3p9_pool9Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0443 : BasePool := (.node gPool3p9_pool9Part0427
    gPool3p9_pool9Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0444 : BasePool := (.node gPool3p9_pool9Part0412
    gPool3p9_pool9Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0445 : BasePool := (.leaf ⟨((3745, 6370,
    -290), (-6170, 3535, -2030), (-1610, 1270, 7105)), 1, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0446 : BasePool := (.leaf ⟨((-4145, -5630,
    -2410), (-2870, -785, 6770), (-5410, 4730, -1745)), 2, 0, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0447 : BasePool := (.node gPool3p9_pool9Part0445
    gPool3p9_pool9Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0448 : BasePool := (.leaf ⟨((-6145,
    -3950, -1150), (1450, -145, -7250), (3850, -6250, 895)), 3, 0, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0449 : BasePool := (.leaf ⟨((4975, 4730,
    -2750), (2750, -5375, -4270), (-4730, 1850, -5375)), 3, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0450 : BasePool := (.node gPool3p9_pool9Part0448
    gPool3p9_pool9Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0451 : BasePool := (.node gPool3p9_pool9Part0447
    gPool3p9_pool9Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0452 : BasePool := (.leaf ⟨((-3775, 3730, 5150), (4250,
    -2975,
    5270), (4730, 5650, -625)), 3, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0453 : BasePool := (.leaf ⟨((-2305,
    -6110, 3470), (-4010, -1855, -5930), (5770, -3730, -2735)), 3, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0454 : BasePool := (.node gPool3p9_pool9Part0452
    gPool3p9_pool9Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0455 : BasePool := (.leaf ⟨((1855, 6650, -2650), (-7150,
    1855,
    -350), (350, 2650, 6895)), 4, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0456 : BasePool := (.leaf ⟨((-6145,
    1450, 3850), (3950, 145, 6250), (1150, 7250, -895)), 4, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0457 : BasePool := (.node gPool3p9_pool9Part0455
    gPool3p9_pool9Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0458 : BasePool := (.node gPool3p9_pool9Part0454
    gPool3p9_pool9Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0459 : BasePool := (.node gPool3p9_pool9Part0451
    gPool3p9_pool9Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0460 : BasePool := (.leaf ⟨((3745, 6170, 1610), (6370,
    -3535,
    -1270), (-290, 2030, -7105)), 4, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0461 : BasePool := (.leaf ⟨((-7295, 530, -1090), (230,
    7135,
    1930), (1190, 1870, -7055)), 4, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0462 : BasePool := (.node gPool3p9_pool9Part0460
    gPool3p9_pool9Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0463 : BasePool := (.leaf ⟨((4941, 4620, 2988), (-3540,
    -405,
    6480), (4212, -5760, 1941)), 0, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0464 : BasePool := (.leaf ⟨((4149,
    6120, -132), (3960, -2805, -5580), (-4668, 3060, -4851)), 0, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0465 : BasePool := (.node gPool3p9_pool9Part0463
    gPool3p9_pool9Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0466 : BasePool := (.node gPool3p9_pool9Part0462
    gPool3p9_pool9Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0467 : BasePool := (.leaf ⟨((2325, 6480, 2700), (-1728,
    3285,
    -6396), (-6804, 1380, 2547)), 0, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0468 : BasePool := (.leaf ⟨((-387, 6840, -2784), (6984,
    1245,
    2088), (2400, -2520, -6525)), 0, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0469 : BasePool := (.node gPool3p9_pool9Part0467
    gPool3p9_pool9Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0470 : BasePool := (.leaf ⟨((3573, -2520, -5964), (-4536,
    -5835, -252), (-4620, 3780, -4365)), 0, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0471 : BasePool := (.leaf ⟨((6813, -720, -2784), (-1584,
    -6915, -2088), (-2400, 2520, -6525)), 0, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0472 : BasePool := (.node gPool3p9_pool9Part0470
    gPool3p9_pool9Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0473 : BasePool := (.node gPool3p9_pool9Part0469
    gPool3p9_pool9Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0474 : BasePool := (.node gPool3p9_pool9Part0466
    gPool3p9_pool9Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0475 : BasePool := (.node gPool3p9_pool9Part0459
    gPool3p9_pool9Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0476 : BasePool := (.leaf ⟨((6525, 2520, 2400), (2088,
    1245,
    -6984), (-2784, 6840, 387)), 0,
    3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0477 : BasePool := (.leaf ⟨((-7245, 1380, -540), (-132,
    -3285,
    -6624), (-1476, -6480, 3243)), 0, 3,
    13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0478 : BasePool := (.node gPool3p9_pool9Part0476
    gPool3p9_pool9Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0479 : BasePool := (.leaf ⟨((-3915, -3480, 5220), (2568,
    4725,
    5076), (-5724, 4500, -1293)), 0,
    3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0480 : BasePool := (.leaf ⟨((5133, 5220, -1044), (-4356,
    3285,
    -4992), (-3060, 4080, 5355)), 0, 3,
    14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0481 : BasePool := (.node gPool3p9_pool9Part0479
    gPool3p9_pool9Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0482 : BasePool := (.node gPool3p9_pool9Part0478
    gPool3p9_pool9Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0483 : BasePool := (.leaf ⟨((-3843, 3240, 5424), (4824,
    -2595,
    4968), (4080, 6120,
    -765)), 0, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0484 : BasePool := (.leaf ⟨((7125, 0, -1980), (-1584, 4437,
    -5700), (1188, 5916, 4275)),
    0, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0485 : BasePool := (.node gPool3p9_pool9Part0483
    gPool3p9_pool9Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0486 : BasePool := (.leaf ⟨((-867, -7344, 0), (-6480, 765,
    3480), (-3456, 408, -6525)), 0,
    4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0487 : BasePool := (.leaf ⟨((-6645, 3060, 1080), (2484,
    3213,
    6180), (2088, 5916, -3915)), 0, 4, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0488 : BasePool := (.node gPool3p9_pool9Part0486
    gPool3p9_pool9Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0489 : BasePool := (.node gPool3p9_pool9Part0485
    gPool3p9_pool9Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0490 : BasePool := (.node gPool3p9_pool9Part0482
    gPool3p9_pool9Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0491 : BasePool := (.leaf ⟨((3051, 6732, -240), (-468, -51,
    -7380), (-6720, 3060,
    405)), 0, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0492 : BasePool := (.leaf ⟨((5355, 3060, 4080), (-3564,
    6477,
    -180), (-3648, -1836, 6165)),
    0, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0493 : BasePool := (.node gPool3p9_pool9Part0491
    gPool3p9_pool9Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0494 : BasePool := (.leaf ⟨((-7245, -540, 1380), (-1476,
    3243,
    -6480), (-132, -6624,
    -3285)), 0, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0495 : BasePool := (.leaf ⟨((3915, 3480, -5220), (4776,
    -5643,
    -180), (-4068, -3276,
    -5235)), 0, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0496 : BasePool := (.node gPool3p9_pool9Part0494
    gPool3p9_pool9Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0497 : BasePool := (.node gPool3p9_pool9Part0493
    gPool3p9_pool9Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0498 : BasePool := (.leaf ⟨((-3075, 1800, 6480), (-6264,
    1827,
    -3480),
    (-2448, -6936, 765)), 0, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0499 : BasePool := (.leaf ⟨((5301, -4968, -1380), (-4968,
    -5451, 540),
    (-1380, 540, -7245)), 0, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0500 : BasePool := (.node gPool3p9_pool9Part0498
    gPool3p9_pool9Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0501 : BasePool := (.leaf ⟨((765, 3480, -6480), (6936,
    1827,
    1800),
    (2448, -6264, -3075)), 0, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0502 : BasePool := (.leaf ⟨((-7155, -1836, -348), (-1260,
    3723, 6264),
    (-1380, 6120, -3915)), 0, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0503 : BasePool := (.node gPool3p9_pool9Part0501
    gPool3p9_pool9Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0504 : BasePool := (.node gPool3p9_pool9Part0500
    gPool3p9_pool9Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0505 : BasePool := (.node gPool3p9_pool9Part0497
    gPool3p9_pool9Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0506 : BasePool := (.node gPool3p9_pool9Part0490
    gPool3p9_pool9Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0507 : BasePool := (.node gPool3p9_pool9Part0475
    gPool3p9_pool9Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0508 : BasePool := (.node gPool3p9_pool9Part0444
    gPool3p9_pool9Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0509 : BasePool := (.node gPool3p9_pool9Part0381
    gPool3p9_pool9Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p9_pool9Part0510 : BasePool := (.node gPool3p9_pool9Part0254
    gPool3p9_pool9Part0509)

/-- Generated certificate root. -/
noncomputable def pool9 : BasePool := gPool3p9_pool9Part0510

theorem pool9_ok : poolValid 17 29 dirs17 dirs29 pool9 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
