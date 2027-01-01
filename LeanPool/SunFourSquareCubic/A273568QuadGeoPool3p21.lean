/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p21 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool21` for the quad geo pool3p21 case. -/
noncomputable abbrev gPool3p21_pool21_part_0000 : BasePool := (.leaf ⟨((5355, -4080, -3060), (3648,
    6165, -1836), (3564, -180, 6477)), 0, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0001 : BasePool := (.leaf ⟨((-1131, 0, -7308), (-5040,
    5355,
    780), (5292, 5100, -819)), 0, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0002 : BasePool := (.node gPool3p21_pool21_part_0000
    gPool3p21_pool21_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0003 : BasePool := (.leaf ⟨((7011, 0, -2352), (0, -7395,
    0),
    (-2352, 0, -7011)), 0, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0004 : BasePool := (.leaf ⟨((-5355, -4080, 3060), (-2400,
    5931, 3708), (-4500,
    1692, -5619)), 0, 5, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0005 : BasePool := (.node gPool3p21_pool21_part_0003
    gPool3p21_pool21_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0006 : BasePool := (.node gPool3p21_pool21_part_0002
    gPool3p21_pool21_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0007 : BasePool := (.leaf ⟨((5355, 0, -5100), (-5040,
    1131,
    -5292),
    (780, 7308, 819)), 0, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0008 : BasePool := (.leaf ⟨((-5355, -1044, -4992),
    (-3060,
    -5133, 4356), (-4080,
    5220, 3285)), 0, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0009 : BasePool := (.node gPool3p21_pool21_part_0007
    gPool3p21_pool21_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0010 : BasePool := (.leaf ⟨((-7295, -530, 1090), (-230,
    7135, 1930), (-1190,
    1870, -7055)), 1, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0011 : BasePool := (.leaf ⟨((-6145, -1450, -3850),
    (-3950,
    145, 6250), (-1150, 7250,
    -895)), 1, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0012 : BasePool := (.node gPool3p21_pool21_part_0010
    gPool3p21_pool21_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0013 : BasePool := (.node gPool3p21_pool21_part_0009
    gPool3p21_pool21_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0014 : BasePool := (.node gPool3p21_pool21_part_0006
    gPool3p21_pool21_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0015 : BasePool := (.leaf ⟨((3745, -6170, -1610), (-6370,
    -3535,
    -1270), (290, 2030, -7105)), 1, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0016 : BasePool := (.leaf ⟨((1855, -6650, 2650), (7150,
    1855, -350),
    (-350, 2650, 6895)), 1, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0017 : BasePool := (.node gPool3p21_pool21_part_0015
    gPool3p21_pool21_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0018 : BasePool := (.leaf ⟨((-6145, 3950, 1150), (-1450,
    -145,
    -7250), (-3850, -6250, 895)), 2, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0019 : BasePool := (.leaf ⟨((-2305, 6110, -3470), (4010,
    -1855,
    -5930), (-5770, -3730, -2735)), 2, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0020 : BasePool := (.node gPool3p21_pool21_part_0018
    gPool3p21_pool21_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0021 : BasePool := (.node gPool3p21_pool21_part_0017
    gPool3p21_pool21_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0022 : BasePool := (.leaf ⟨((-3775, -3730, -5150),
    (-4250, -2975, 5270), (-4730, 5650, -625)), 2, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0023 : BasePool := (.leaf ⟨((-4145, 5630, 2410),
    (2870, -785, 6770), (5410, 4730, -1745)), 3, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0024 : BasePool := (.node gPool3p21_pool21_part_0022
    gPool3p21_pool21_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0025 : BasePool := (.leaf ⟨((-2015, 1430,
    -6970), (-3170, 6305, 2210), (6370, 3590, -1105)), 4, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0026 : BasePool := (.leaf ⟨((3745, -6370, 290),
    (6170, 3535, -2030), (1610, 1270, 7105)), 4, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0027 : BasePool := (.node gPool3p21_pool21_part_0025
    gPool3p21_pool21_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0028 : BasePool := (.node gPool3p21_pool21_part_0024
    gPool3p21_pool21_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0029 : BasePool := (.node gPool3p21_pool21_part_0021
    gPool3p21_pool21_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0030 : BasePool := (.node gPool3p21_pool21_part_0014
    gPool3p21_pool21_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0031 : BasePool := (.leaf ⟨((-1615, 4930, -5270), (7030,
    -145, -2290), (-1630, -5510, -4655)), 4, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0032 : BasePool := (.leaf ⟨((5425, -4270, -2650), (-3850,
    -1025, -6230), (3230, 5950, -2975)), 4, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0033 : BasePool := (.node gPool3p21_pool21_part_0031
    gPool3p21_pool21_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0034 : BasePool := (.leaf ⟨((3051, -6732, 240), (468,
    -51,
    -7380), (6720, 3060, 405)), 0, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0035 : BasePool := (.leaf ⟨((5355, -3060, -4080), (3564,
    6477, -180), (3648, -1836, 6165)), 0, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0036 : BasePool := (.node gPool3p21_pool21_part_0034
    gPool3p21_pool21_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0037 : BasePool := (.node gPool3p21_pool21_part_0033
    gPool3p21_pool21_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0038 : BasePool := (.leaf ⟨((-867, 7344, 0), (6480, 765,
    3480), (3456, 408, -6525)), 0, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0039 : BasePool := (.leaf ⟨((7125, 0, 1980), (1584, 4437,
    -5700), (-1188, 5916, 4275)), 0, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0040 : BasePool := (.node gPool3p21_pool21_part_0038
    gPool3p21_pool21_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0041 : BasePool := (.leaf ⟨((-6645, -3060, -1080),
    (-2484,
    3213, 6180), (-2088, 5916, -3915)), 0, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0042 : BasePool := (.leaf ⟨((5301, 4968, 1380), (4968,
    -5451, 540), (1380, 540, -7245)), 0, 1, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0043 : BasePool := (.node gPool3p21_pool21_part_0041
    gPool3p21_pool21_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0044 : BasePool := (.node gPool3p21_pool21_part_0040
    gPool3p21_pool21_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0045 : BasePool := (.node gPool3p21_pool21_part_0037
    gPool3p21_pool21_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0046 : BasePool := (.leaf ⟨((3915, -3480, 5220), (-4776,
    -5643, -180), (4068, -3276, -5235)), 0, 1, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0047 : BasePool := (.leaf ⟨((-3075, -1800, -6480), (6264,
    1827, -3480), (2448, -6936, 765)), 0, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0048 : BasePool := (.node gPool3p21_pool21_part_0046
    gPool3p21_pool21_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0049 : BasePool := (.leaf ⟨((-7245, 540, -1380), (1476,
    3243, -6480), (132, -6624, -3285)), 0, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0050 : BasePool := (.leaf ⟨((765, -3480, 6480), (-6936,
    1827, 1800), (-2448, -6264, -3075)), 0, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0051 : BasePool := (.node gPool3p21_pool21_part_0049
    gPool3p21_pool21_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0052 : BasePool := (.node gPool3p21_pool21_part_0048
    gPool3p21_pool21_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0053 : BasePool := (.leaf ⟨((4149, -6120, 132), (-3960,
    -2805, -5580), (4668, 3060, -4851)), 0, 2,
    2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0054 : BasePool := (.leaf ⟨((2325, -6480, -2700), (1728,
    3285, -6396), (6804, 1380, 2547)), 0, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0055 : BasePool := (.node gPool3p21_pool21_part_0053
    gPool3p21_pool21_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0056 : BasePool := (.leaf ⟨((-3843, -3240, -5424),
    (-4824,
    -2595, 4968), (-4080, 6120, -765)), 0, 2, 9,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0057 : BasePool := (.leaf ⟨((5133, -5220, 1044), (4356,
    3285, -4992), (3060, 4080, 5355)), 0, 2, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0058 : BasePool := (.node gPool3p21_pool21_part_0056
    gPool3p21_pool21_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0059 : BasePool := (.node gPool3p21_pool21_part_0055
    gPool3p21_pool21_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0060 : BasePool := (.node gPool3p21_pool21_part_0052
    gPool3p21_pool21_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0061 : BasePool := (.node gPool3p21_pool21_part_0045
    gPool3p21_pool21_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0062 : BasePool := (.node gPool3p21_pool21_part_0030
    gPool3p21_pool21_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0063 : BasePool := (.leaf ⟨((-7245, -1380, 540), (132,
    -3285,
    -6624), (1476, -6480, 3243)), 0, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0064 : BasePool := (.leaf ⟨((6525, -2520, -2400), (-2088,
    1245,
    -6984), (2784, 6840, 387)), 0, 2, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0065 : BasePool := (.node gPool3p21_pool21_part_0063
    gPool3p21_pool21_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0066 : BasePool := (.leaf ⟨((-387, -6840, 2784), (-6984,
    1245,
    2088), (-2400, -2520, -6525)), 0, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0067 : BasePool := (.leaf ⟨((3573, 2520, 5964), (4536,
    -5835, -252),
    (4620, 3780, -4365)), 0, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0068 : BasePool := (.node gPool3p21_pool21_part_0066
    gPool3p21_pool21_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0069 : BasePool := (.node gPool3p21_pool21_part_0065
    gPool3p21_pool21_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0070 : BasePool := (.leaf ⟨((4941, -4620, -2988), (3540,
    -405, 6480), (-4212, -5760, 1941)), 0, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0071 : BasePool := (.leaf ⟨((-7155, 1836, 348), (1260,
    3723,
    6264), (1380, 6120, -3915)), 0, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0072 : BasePool := (.node gPool3p21_pool21_part_0070
    gPool3p21_pool21_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0073 : BasePool := (.leaf ⟨((1395, -5700, 4500), (1860,
    -4149,
    -5832), (7020, 2232, 651)), 0, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0074 : BasePool := (.leaf ⟨((-6915, -2088, -1584),
    (-2520,
    6525, 2400),
    (720, 2784, -6813)), 0, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0075 : BasePool := (.node gPool3p21_pool21_part_0073
    gPool3p21_pool21_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0076 : BasePool := (.node gPool3p21_pool21_part_0072
    gPool3p21_pool21_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0077 : BasePool := (.node gPool3p21_pool21_part_0069
    gPool3p21_pool21_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0078 : BasePool := (.leaf ⟨((-2595, 4824, -4968),
    (3240, -3843, -5424), (-6120, -4080, -765)), 0, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0079 : BasePool := (.leaf ⟨((2805, -6732, 1224),
    (-5580, -1485, 4620), (-3960, -2676, -5643)), 0, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0080 : BasePool := (.node gPool3p21_pool21_part_0078
    gPool3p21_pool21_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0081 : BasePool := (.leaf ⟨((-7125, -1584,
    1188), (0, 4437, 5916), (-1980, 5700, -4275)), 0, 5, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0082 : BasePool := (.leaf ⟨((2325, -6804, 1728),
    (-2700, -2547, -6396), (6480, 1380, -3285)), 0, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0083 : BasePool := (.node gPool3p21_pool21_part_0081
    gPool3p21_pool21_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0084 : BasePool := (.node gPool3p21_pool21_part_0080
    gPool3p21_pool21_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0085 : BasePool := (.leaf ⟨((-6315,
    -2592, 2844), (-720, 6165, 4020), (-3780, 3156, -5517)), 0, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0086 : BasePool := (.leaf ⟨((6525, -2088,
    -2784), (-2520, -6915, -720), (-2400, 1584, -6813)), 0, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0087 : BasePool := (.node gPool3p21_pool21_part_0085
    gPool3p21_pool21_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0088 : BasePool := (.leaf ⟨((4275,
    -5916, 1188), (-5700, -4437, -1584), (1980, 0, -7125)), 0, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0089 : BasePool := (.leaf ⟨((-6525, -408,
    -3456), (3480, -765, -6480), (0, -7344, 867)), 0, 6, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0090 : BasePool := (.node gPool3p21_pool21_part_0088
    gPool3p21_pool21_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0091 : BasePool := (.node gPool3p21_pool21_part_0087
    gPool3p21_pool21_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0092 : BasePool := (.node gPool3p21_pool21_part_0084
    gPool3p21_pool21_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0093 : BasePool := (.node gPool3p21_pool21_part_0077
    gPool3p21_pool21_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0094 : BasePool := (.leaf ⟨((6525, 2088, -2784), (2520,
    -6915, 720), (-2400, -1584, -6813)), 0, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0095 : BasePool := (.leaf ⟨((-6655, 590, 3170), (3190,
    145,
    6670), (470, 7370, -385)), 1, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0096 : BasePool := (.node gPool3p21_pool21_part_0094
    gPool3p21_pool21_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0097 : BasePool := (.leaf ⟨((6655, 2890, 1430), (2290,
    -6545, 2570), (2270, -1870, -6785)), 2, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0098 : BasePool := (.leaf ⟨((3745, -6370, -290), (6170,
    3535, 2030), (-1610, -1270, 7105)), 3, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0099 : BasePool := (.node gPool3p21_pool21_part_0097
    gPool3p21_pool21_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0100 : BasePool := (.node gPool3p21_pool21_part_0096
    gPool3p21_pool21_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0101 : BasePool := (.leaf ⟨((-5825, 3950, 2270), (230,
    -3425, 6550), (4550, 5230, 2575)), 4, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0102 : BasePool := (.leaf ⟨((-6385, -2030, 3130), (-1370,
    -4495, -5710), (3470, -5510, 3505)), 4, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0103 : BasePool := (.node gPool3p21_pool21_part_0101
    gPool3p21_pool21_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0104 : BasePool := (.leaf ⟨((-5517, 2844, -4020), (3780,
    6315, -720), (3156, -2592, -6165)), 0, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0105 : BasePool := (.leaf ⟨((-5643, 3480, 3276), (4776,
    3915, 4068), (180, 5220, -5235)), 0, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0106 : BasePool := (.node gPool3p21_pool21_part_0104
    gPool3p21_pool21_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0107 : BasePool := (.node gPool3p21_pool21_part_0103
    gPool3p21_pool21_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0108 : BasePool := (.node gPool3p21_pool21_part_0100
    gPool3p21_pool21_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0109 : BasePool := (.leaf ⟨((6147, -3960, -1104), (-504,
    1245, -7272), (4080, 6120, 765)), 0, 2, 5,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0110 : BasePool := (.leaf ⟨((5451, -540, 4968), (540,
    -7245,
    -1380), (4968, 1380, -5301)), 0, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0111 : BasePool := (.node gPool3p21_pool21_part_0109
    gPool3p21_pool21_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0112 : BasePool := (.leaf ⟨((-6147, 4080, -504), (1104,
    765,
    -7272), (-3960, -6120, -1245)), 0, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0113 : BasePool := (.leaf ⟨((-5133, 3060, -4356), (1044,
    -5355, -4992), (-5220, -4080, 3285)), 0, 3, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0114 : BasePool := (.node gPool3p21_pool21_part_0112
    gPool3p21_pool21_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0115 : BasePool := (.node gPool3p21_pool21_part_0111
    gPool3p21_pool21_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0116 : BasePool := (.leaf ⟨((-3843, 4080, 4824), (-5424,
    765, -4968), (-3240, -6120, 2595)), 0, 3,
    3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0117 : BasePool := (.leaf ⟨((-4053, 2160, -5796), (4896,
    5355, -1428), (3780, -4620, -4365)), 0, 3, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0118 : BasePool := (.node gPool3p21_pool21_part_0116
    gPool3p21_pool21_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0119 : BasePool := (.leaf ⟨((-3243, 6480, -1476), (6624,
    3285, -132), (540, -1380, -7245)), 0, 3, 8,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0120 : BasePool := (.leaf ⟨((5133, 5220, -1044), (2844,
    -3915, -5592), (-4500, 3480, -4725)), 0, 3, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0121 : BasePool := (.node gPool3p21_pool21_part_0119
    gPool3p21_pool21_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0122 : BasePool := (.node gPool3p21_pool21_part_0118
    gPool3p21_pool21_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0123 : BasePool := (.node gPool3p21_pool21_part_0115
    gPool3p21_pool21_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0124 : BasePool := (.node gPool3p21_pool21_part_0108
    gPool3p21_pool21_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0125 : BasePool := (.node gPool3p21_pool21_part_0093
    gPool3p21_pool21_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0126 : BasePool := (.node gPool3p21_pool21_part_0062
    gPool3p21_pool21_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0127 : BasePool := (.leaf ⟨((-5835, -252, -4536), (-3780,
    4365, 4620), (2520, 5964, -3573)), 0, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0128 : BasePool := (.leaf ⟨((6645, -3240, 180), (-1800,
    -3339,
    6348), (-2700, -5748, -3789)), 0, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0129 : BasePool := (.node gPool3p21_pool21_part_0127
    gPool3p21_pool21_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0130 : BasePool := (.leaf ⟨((6645, -2700, -1800), (180,
    -3789, 6348), (-3240, -5748, -3339)), 0, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0131 : BasePool := (.leaf ⟨((5355, 4620, 2160), (5100,
    -4851, -2268), (0, 3132, -6699)), 0, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0132 : BasePool := (.node gPool3p21_pool21_part_0130
    gPool3p21_pool21_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0133 : BasePool := (.node gPool3p21_pool21_part_0129
    gPool3p21_pool21_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0134 : BasePool := (.leaf ⟨((6645, 3240, 180),
    (1800, -3339, -6348), (-2700, 5748, -3789)), 0, 6, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0135 : BasePool := (.leaf ⟨((-6915, 1584, 2088), (720,
    6813, -2784), (-2520, -2400, -6525)), 0, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0136 : BasePool := (.node gPool3p21_pool21_part_0134
    gPool3p21_pool21_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0137 : BasePool := (.leaf ⟨((-4275, -3372, -5004),
    (4020, -6165, 720), (-4500, -2304, 5397)), 0, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0138 : BasePool := (.leaf ⟨((1395, -7020, 1860), (-4500,
    651, 5832), (-5700, -2232, -4149)), 0, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0139 : BasePool := (.node gPool3p21_pool21_part_0137
    gPool3p21_pool21_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0140 : BasePool := (.node gPool3p21_pool21_part_0136
    gPool3p21_pool21_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0141 : BasePool := (.node gPool3p21_pool21_part_0133
    gPool3p21_pool21_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0142 : BasePool := (.leaf ⟨((7155,
    -1260, 1380), (-180, 4971, 5472), (-1860, -5328, 4779)), 0, 6, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0143 : BasePool := (.leaf ⟨((-3425, 5230,
    -3950), (6550, 2575, -2270), (-230, -4550, -5825)), 1, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0144 : BasePool := (.node gPool3p21_pool21_part_0142
    gPool3p21_pool21_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0145 : BasePool := (.leaf ⟨((-5105,
    -1930, -4990), (-3170, -4465, 4970), (-4310, 5570, 2255)), 4, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0146 : BasePool := (.leaf ⟨((-6813,
    -2400, -1584), (-2784, 6525, 2088), (720, 2520, -6915)), 0, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0147 : BasePool := (.node gPool3p21_pool21_part_0145
    gPool3p21_pool21_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0148 : BasePool := (.node gPool3p21_pool21_part_0144
    gPool3p21_pool21_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0149 : BasePool := (.leaf ⟨((-2547, 2700, -6396), (6804,
    2325, -1728), (1380, -6480, -3285)), 0, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0150 : BasePool := (.leaf ⟨((-4851, -4620, -3132),
    (-5100,
    5355, 0), (2268, 2160, -6699)), 0, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0151 : BasePool := (.node gPool3p21_pool21_part_0149
    gPool3p21_pool21_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0152 : BasePool := (.leaf ⟨((-3915, 1080, -6180), (-2088,
    6645, 2484), (5916, 3060, -3213)), 0, 3, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0153 : BasePool := (.leaf ⟨((1293, -5220, 5076), (-5724,
    -3915, -2568), (4500, -3480, -4725)), 0, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0154 : BasePool := (.node gPool3p21_pool21_part_0152
    gPool3p21_pool21_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0155 : BasePool := (.node gPool3p21_pool21_part_0151
    gPool3p21_pool21_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0156 : BasePool := (.node gPool3p21_pool21_part_0148
    gPool3p21_pool21_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0157 : BasePool := (.node gPool3p21_pool21_part_0141
    gPool3p21_pool21_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0158 : BasePool := (.leaf ⟨((-5517, -4020, -2844), (3156,
    -6165, 2592), (-3780, 720, 6315)),
    0, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0159 : BasePool := (.leaf ⟨((2691, -6720, 1512), (-6720,
    -2205, 2160), (-1512, -2160, -6909)), 0,
    3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0160 : BasePool := (.node gPool3p21_pool21_part_0158
    gPool3p21_pool21_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0161 : BasePool := (.leaf ⟨((3915, 5220, 3480), (4572,
    435,
    -5796), (-4296, 5220, -2997)), 0,
    3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0162 : BasePool := (.leaf ⟨((-3555, 6480, 240), (5040,
    2589,
    4752), (4080, 2448, -5661)), 0, 5, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0163 : BasePool := (.node gPool3p21_pool21_part_0161
    gPool3p21_pool21_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0164 : BasePool := (.node gPool3p21_pool21_part_0160
    gPool3p21_pool21_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0165 : BasePool := (.leaf ⟨((6645, 1800, -2700), (-1080,
    7029, 2028), (3060, -1428, 6579)),
    0, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0166 : BasePool := (.leaf ⟨((-1995, 6012, -3816), (-1980,
    -4275, -5700), (-6840, -516, 2763)), 0,
    6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0167 : BasePool := (.node gPool3p21_pool21_part_0165
    gPool3p21_pool21_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0168 : BasePool := (.leaf ⟨((-1485, 7044, -1692), (6180,
    2133, 3456), (3780, -720, -6315)),
    0, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0169 : BasePool := (.leaf ⟨((3377, -5614, -3430), (-2114,
    -4577, 5410), (-6230, -1490, -3695)), 1,
    1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0170 : BasePool := (.node gPool3p21_pool21_part_0168
    gPool3p21_pool21_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0171 : BasePool := (.node gPool3p21_pool21_part_0167
    gPool3p21_pool21_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0172 : BasePool := (.node gPool3p21_pool21_part_0164
    gPool3p21_pool21_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0173 : BasePool := (.leaf ⟨((7105, -1610, 1270), (1798,
    2689, -6650), (986,
    6698, 2975)), 1, 1, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0174 : BasePool := (.leaf ⟨((-5711, 4102, 2290), (4250,
    2975, 5270), (2002, 5386,
    -4655)), 1, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0175 : BasePool := (.node gPool3p21_pool21_part_0173
    gPool3p21_pool21_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0176 : BasePool := (.leaf ⟨((3233, -106, 6650), (-5306,
    4417, 2650), (-4010,
    -5930, 1855)), 1, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0177 : BasePool := (.leaf ⟨((-6767, -2906, 670), (-2806,
    6767, 1010), (-1010, 670,
    -7295)), 1, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0178 : BasePool := (.node gPool3p21_pool21_part_0176
    gPool3p21_pool21_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0179 : BasePool := (.node gPool3p21_pool21_part_0175
    gPool3p21_pool21_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0180 : BasePool := (.leaf ⟨((5311, -5102, 670), (-3950,
    -3425, 5230),
    (-3298, -4114, -5185)), 1, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0181 : BasePool := (.leaf ⟨((5551, 3718, -3170), (-1270,
    -3535, -6370),
    (-4718, 5326, -2015)), 1, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0182 : BasePool := (.node gPool3p21_pool21_part_0180
    gPool3p21_pool21_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0183 : BasePool := (.leaf ⟨((6641, 638, -3190), (-2750,
    4975,
    -4730), (1738, 5434, 4705)), 1, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0184 : BasePool := (.leaf ⟨((2305, -4010, 5770), (6442,
    3631, -50),
    (-2806, 5042, 4625)), 1, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0185 : BasePool := (.node gPool3p21_pool21_part_0183
    gPool3p21_pool21_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0186 : BasePool := (.node gPool3p21_pool21_part_0182
    gPool3p21_pool21_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0187 : BasePool := (.node gPool3p21_pool21_part_0179
    gPool3p21_pool21_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0188 : BasePool := (.node gPool3p21_pool21_part_0172
    gPool3p21_pool21_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0189 : BasePool := (.node gPool3p21_pool21_part_0157
    gPool3p21_pool21_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0190 : BasePool := (.leaf ⟨((6785,
    2270, -1870), (-2914, 5825, -3502), (398, 3950, 6239)), 1, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0191 : BasePool := (.leaf ⟨((4801, -5570,
    -782), (5518, 4465, 2074), (-1090, -1930, 7055)), 1, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0192 : BasePool := (.node gPool3p21_pool21_part_0190
    gPool3p21_pool21_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0193 : BasePool := (.leaf ⟨((671, -4690,
    5678), (3122, 5345, 4046), (-6670, 2030, 2465)), 1, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0194 : BasePool := (.leaf ⟨((-5249, -5150, -782),
    (-1682, 625, 7174), (-4930, 5270, -1615)), 1, 2, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0195 : BasePool := (.node gPool3p21_pool21_part_0193
    gPool3p21_pool21_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0196 : BasePool := (.node gPool3p21_pool21_part_0192
    gPool3p21_pool21_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0197 : BasePool := (.leaf ⟨((6335, 3230,
    2030), (3394, -2975, -5858), (-1742, 5950, -4031)), 1, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0198 : BasePool := (.leaf ⟨((5249, -4930, 1682),
    (-5182, -5185, 974), (530, -1870, -7135)), 1, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0199 : BasePool := (.node gPool3p21_pool21_part_0197
    gPool3p21_pool21_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0200 : BasePool := (.leaf ⟨((6719, 2210, -2158),
    (2158, -7055, -506), (-2210, -170, -7055)), 1, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0201 : BasePool := (.leaf ⟨((-4031, -2030, -5858),
    (5858, -3535, -2806), (-2030, -6170, 3535)), 1, 2, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0202 : BasePool := (.node gPool3p21_pool21_part_0200
    gPool3p21_pool21_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0203 : BasePool := (.node gPool3p21_pool21_part_0199
    gPool3p21_pool21_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0204 : BasePool := (.node gPool3p21_pool21_part_0196
    gPool3p21_pool21_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0205 : BasePool := (.leaf ⟨((2465, -6970, 170), (6554,
    2255,
    -2578), (2378, 1010, 6929)), 1, 2, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0206 : BasePool := (.leaf ⟨((4831,
    4690, 3058), (1442, -4945, 5306), (5410, -2870, -4145)), 1, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0207 : BasePool := (.node gPool3p21_pool21_part_0205
    gPool3p21_pool21_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0208 : BasePool := (.leaf ⟨((-6463, -2410, 2666), (950,
    4145, 6050), (-3466, 5630, -3313)), 1, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0209 : BasePool := (.leaf ⟨((-559, 5630, -4762), (-7138,
    785, 1766), (1850, 4730, 5375)), 1, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0210 : BasePool := (.node gPool3p21_pool21_part_0208
    gPool3p21_pool21_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0211 : BasePool := (.node gPool3p21_pool21_part_0207
    gPool3p21_pool21_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0212 : BasePool := (.leaf ⟨((2015, -6370, 3170), (-5326,
    -3535, -3718), (4718, -1270, -5551)), 1, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0213 : BasePool := (.leaf ⟨((-6001, 4250, 782), (-2182,
    -1825, -6826), (-3730, -5770, 2735)), 1, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0214 : BasePool := (.node gPool3p21_pool21_part_0212
    gPool3p21_pool21_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0215 : BasePool := (.leaf ⟨((-2767, 6770, 1094), (1490,
    1745, -7030), (-6694, -2410, -2017)), 1, 2, 11,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0216 : BasePool := (.leaf ⟨((4033, -5990, 1594), (-4730,
    -1745, 5410), (-4006, -3970, -4783)), 1, 2, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0217 : BasePool := (.node gPool3p21_pool21_part_0215
    gPool3p21_pool21_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0218 : BasePool := (.node gPool3p21_pool21_part_0214
    gPool3p21_pool21_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0219 : BasePool := (.node gPool3p21_pool21_part_0211
    gPool3p21_pool21_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0220 : BasePool := (.node gPool3p21_pool21_part_0204
    gPool3p21_pool21_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0221 : BasePool := (.leaf ⟨((5185, 670, 5230), (-3026,
    6385,
    2182), (-4318,
    -3670, 4751)), 1, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0222 : BasePool := (.leaf ⟨((-3505, 4874, -4318), (-5930,
    -4415, -170), (-2690,
    3382, 6001)), 1, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0223 : BasePool := (.node gPool3p21_pool21_part_0221
    gPool3p21_pool21_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0224 : BasePool := (.leaf ⟨((-5215, 3434, 3962), (2570,
    6545, -2290), (-4570,
    -238, -5809)), 1, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0225 : BasePool := (.leaf ⟨((5185, 3298, 4114), (-3970,
    6239, 2), (-3470, -2210,
    6145)), 1, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0226 : BasePool := (.node gPool3p21_pool21_part_0224
    gPool3p21_pool21_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0227 : BasePool := (.node gPool3p21_pool21_part_0223
    gPool3p21_pool21_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0228 : BasePool := (.leaf ⟨((5455, 4954, 622), (-170,
    1105,
    -7310), (-4990,
    5378, 929)), 1, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0229 : BasePool := (.leaf ⟨((-2735, 6334, 2662), (-3730,
    -3775, 5150), (5770, 562,
    4591)), 1, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0230 : BasePool := (.node gPool3p21_pool21_part_0228
    gPool3p21_pool21_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0231 : BasePool := (.leaf ⟨((5185, -4454, -2822), (2630,
    5615, -4030), (4570, 1822,
    5521)), 1, 5, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0232 : BasePool := (.leaf ⟨((7105, -50, 2050), (290,
    7343,
    -826), (-2030, 874, 7057)), 1,
    5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0233 : BasePool := (.node gPool3p21_pool21_part_0231
    gPool3p21_pool21_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0234 : BasePool := (.node gPool3p21_pool21_part_0230
    gPool3p21_pool21_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0235 : BasePool := (.node gPool3p21_pool21_part_0227
    gPool3p21_pool21_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0236 : BasePool := (.leaf ⟨((335, -2602, 6914), (7030,
    2239,
    502), (-2270,
    6550, 2575)), 1, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0237 : BasePool := (.leaf ⟨((3505, -1406, 6358), (-530,
    7135, 1870), (-6490, -1342,
    3281)), 1, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0238 : BasePool := (.node gPool3p21_pool21_part_0236
    gPool3p21_pool21_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0239 : BasePool := (.leaf ⟨((5185, -3026, 4318), (-3970,
    1745, 5990), (-3470,
    -6518, -401)), 1, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0240 : BasePool := (.leaf ⟨((-2095, 6854, -1822), (-5930,
    -2735, -3470), (-3890,
    478, 6271)), 1, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0241 : BasePool := (.node gPool3p21_pool21_part_0239
    gPool3p21_pool21_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0242 : BasePool := (.node gPool3p21_pool21_part_0238
    gPool3p21_pool21_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0243 : BasePool := (.leaf ⟨((-1745, 5410, -4730), (-3970,
    -4783,
    -4006), (-5990, 1594, 4033)), 1, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0244 : BasePool := (.leaf ⟨((7105, -1982, 526), (290,
    2849,
    6818),
    (-2030, -6530, 2815)), 1, 6, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0245 : BasePool := (.node gPool3p21_pool21_part_0243
    gPool3p21_pool21_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0246 : BasePool := (.leaf ⟨((2255, -4990, 4970), (-1870,
    4607,
    5474), (-6790, -2926, 143)), 1, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0247 : BasePool := (.leaf ⟨((5345, -3262, -3934), (-3010,
    2591,
    -6238), (4130, 6110, 545)), 1, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0248 : BasePool := (.node gPool3p21_pool21_part_0246
    gPool3p21_pool21_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0249 : BasePool := (.node gPool3p21_pool21_part_0245
    gPool3p21_pool21_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0250 : BasePool := (.node gPool3p21_pool21_part_0242
    gPool3p21_pool21_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0251 : BasePool := (.node gPool3p21_pool21_part_0235
    gPool3p21_pool21_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0252 : BasePool := (.node gPool3p21_pool21_part_0220
    gPool3p21_pool21_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0253 : BasePool := (.node gPool3p21_pool21_part_0189
    gPool3p21_pool21_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0254 : BasePool := (.node gPool3p21_pool21_part_0126
    gPool3p21_pool21_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0255 : BasePool := (.leaf ⟨((4705, -4730, 3190), (-3190,
    1247, 6554), (-4730, -5546, -1247)), 1, 6, 11,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0256 : BasePool := (.leaf ⟨((2735, -478, 6854), (-3470,
    6271, 1822), (-5930, -3890, 2095)), 1, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0257 : BasePool := (.node gPool3p21_pool21_part_0255
    gPool3p21_pool21_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0258 : BasePool := (.leaf ⟨((2255, -2578, 6554), (1010,
    6929, 2378), (-6970, 170, 2465)), 1, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0259 : BasePool := (.leaf ⟨((-7135, -1342, 1406), (-1870,
    3281, -6358), (530, -6490, -3505)), 1, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0260 : BasePool := (.node gPool3p21_pool21_part_0258
    gPool3p21_pool21_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0261 : BasePool := (.node gPool3p21_pool21_part_0257
    gPool3p21_pool21_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0262 : BasePool := (.leaf ⟨((1105, -7250, -950), (-2210,
    -1247, 6946), (-6970, -754, -2353)), 1, 6,
    18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0263 : BasePool := (.leaf ⟨((6545, 1670, -3010), (-2890,
    -847, -6754), (-1870, 7154, -97)), 1, 6, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0264 : BasePool := (.node gPool3p21_pool21_part_0262
    gPool3p21_pool21_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0265 : BasePool := (.leaf ⟨((-5711, 2002, 4250), (-2290,
    4655, -5270), (-4102, -5386, -2975)), 2, 1,
    1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0266 : BasePool := (.leaf ⟨((-5777, -986, -4510), (2486,
    5423, -4370), (3890, -4930, -3905)), 2, 1, 3,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0267 : BasePool := (.node gPool3p21_pool21_part_0265
    gPool3p21_pool21_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0268 : BasePool := (.node gPool3p21_pool21_part_0264
    gPool3p21_pool21_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0269 : BasePool := (.node gPool3p21_pool21_part_0261
    gPool3p21_pool21_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0270 : BasePool := (.leaf ⟨((6785, -1870, -2270), (-398,
    -6239, 3950), (-2914, -3502,
    -5825)), 2, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0271 : BasePool := (.leaf ⟨((-7265, -170, 1370), (502,
    6511,
    3470), (-1286, 3502, -6385)),
    2, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0272 : BasePool := (.node gPool3p21_pool21_part_0270
    gPool3p21_pool21_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0273 : BasePool := (.leaf ⟨((6287, 1766, -3470), (166,
    6463,
    3590), (3890, -3130, 5455)),
    2, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0274 : BasePool := (.leaf ⟨((2465, 170, 6970), (-2378,
    -6929, 1010), (6554, -2578, -2255)), 2, 1, 5,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0275 : BasePool := (.node gPool3p21_pool21_part_0273
    gPool3p21_pool21_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0276 : BasePool := (.node gPool3p21_pool21_part_0272
    gPool3p21_pool21_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0277 : BasePool := (.leaf ⟨((1297, -6554, 3170), (-5146,
    -3103, -4310), (5150, -1450,
    -5105)), 2, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0278 : BasePool := (.leaf ⟨((-3409, -2062, -6230), (4990,
    3745, -3970), (4262, -6034,
    -335)), 2, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0279 : BasePool := (.node gPool3p21_pool21_part_0277
    gPool3p21_pool21_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0280 : BasePool := (.leaf ⟨((6815, 2870, 70), (2842,
    -6719,
    -1210), (-406, 1142,
    -7295)), 2, 1, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0281 : BasePool := (.leaf ⟨((-5215, -370, 5230), (4798,
    -3311, 4550), (2114, 6602,
    2575)), 2, 1, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0282 : BasePool := (.node gPool3p21_pool21_part_0280
    gPool3p21_pool21_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0283 : BasePool := (.node gPool3p21_pool21_part_0279
    gPool3p21_pool21_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0284 : BasePool := (.node gPool3p21_pool21_part_0276
    gPool3p21_pool21_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0285 : BasePool := (.node gPool3p21_pool21_part_0269
    gPool3p21_pool21_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0286 : BasePool := (.leaf ⟨((3185, -6670, -230), (5198,
    2639, -4550), (4186, 1798, 5825)), 2, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0287 : BasePool := (.leaf ⟨((6257, 3926, -350), (1274,
    -1393,
    7150), (3730, -6110, -1855)), 2, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0288 : BasePool := (.node gPool3p21_pool21_part_0286
    gPool3p21_pool21_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0289 : BasePool := (.leaf ⟨((6641, 638, 3190), (-1870,
    -5185,
    4930), (2662, -5234, -4495)), 2, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0290 : BasePool := (.leaf ⟨((-6049, 4250, -182), (-2282,
    -2975,
    6374), (3590, 5270, 3745)), 2, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0291 : BasePool := (.node gPool3p21_pool21_part_0289
    gPool3p21_pool21_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0292 : BasePool := (.node gPool3p21_pool21_part_0288
    gPool3p21_pool21_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0293 : BasePool := (.leaf ⟨((5425, -3230, -3850),
    (5006, 2975, 4558), (-442, -5950, 4369)), 2, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0294 : BasePool := (.leaf ⟨((-2255, 1870, -6790), (-3374,
    -6545, -682), (-6182, 2890, 2849)), 2, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0295 : BasePool := (.node gPool3p21_pool21_part_0293
    gPool3p21_pool21_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0296 : BasePool := (.leaf ⟨((5119, -5270, 842), (5158,
    5185, 1094), (-1370, -170, 7265)), 2, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0297 : BasePool := (.leaf ⟨((-6463, 950, 3466), (2410,
    -4145,
    5630), (2666, 6050, 3313)), 2, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0298 : BasePool := (.node gPool3p21_pool21_part_0296
    gPool3p21_pool21_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0299 : BasePool := (.node gPool3p21_pool21_part_0295
    gPool3p21_pool21_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0300 : BasePool := (.node gPool3p21_pool21_part_0292
    gPool3p21_pool21_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0301 : BasePool := (.leaf ⟨((-3695, 3430,
    -5410), (-314, -6335, -3802), (-6398, -1670, 3311)), 2, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0302 : BasePool := (.leaf ⟨((-5119, 1370,
    5158), (-842, -7265, 1094), (5270, 170, 5185)), 2, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0303 : BasePool := (.node gPool3p21_pool21_part_0301
    gPool3p21_pool21_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0304 : BasePool := (.leaf ⟨((7057, -2030,
    -874), (2050, 7105, 50), (826, -290, 7343)), 2, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0305 : BasePool := (.leaf ⟨((4433, -1210, 5794),
    (-3590, -6305, 1430), (4706, -3670, -4367)), 2, 2, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0306 : BasePool := (.node gPool3p21_pool21_part_0304
    gPool3p21_pool21_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0307 : BasePool := (.node gPool3p21_pool21_part_0303
    gPool3p21_pool21_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0308 : BasePool := (.leaf ⟨((6385,
    3670, -670), (-2294, 2815, -6442), (-2942, 5770, 3569)), 2, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0309 : BasePool := (.leaf ⟨((-6161, 4090,
    2), (-698, -1055, 7286), (4030, 6070, 1265)), 2, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0310 : BasePool := (.node gPool3p21_pool21_part_0308
    gPool3p21_pool21_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0311 : BasePool := (.leaf ⟨((1681, -1430,
    7058), (-2858, -6785, -694), (6610, -2570, -2095)), 2, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0312 : BasePool := (.leaf ⟨((-5249, -4730,
    -2182), (-4118, 5665, -2374), (3190, -470, -6655)), 2, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0313 : BasePool := (.node gPool3p21_pool21_part_0311
    gPool3p21_pool21_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0314 : BasePool := (.node gPool3p21_pool21_part_0310
    gPool3p21_pool21_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0315 : BasePool := (.node gPool3p21_pool21_part_0307
    gPool3p21_pool21_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0316 : BasePool := (.node gPool3p21_pool21_part_0300
    gPool3p21_pool21_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0317 : BasePool := (.node gPool3p21_pool21_part_0285
    gPool3p21_pool21_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0318 : BasePool := (.leaf ⟨((-4465, 3170, -4970), (-5614,
    -385, 4798), (1798, 6670, 2639)), 2, 2,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0319 : BasePool := (.leaf ⟨((-5665, 470, -4730), (-2374,
    -6655, 2182), (-4118, 3190, 5249)), 2, 3, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0320 : BasePool := (.node gPool3p21_pool21_part_0318
    gPool3p21_pool21_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0321 : BasePool := (.leaf ⟨((4223, -4090, 4486), (5990,
    3695, -2270), (-986, 4930, 5423)), 2, 3, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0322 : BasePool := (.leaf ⟨((-2431, -3670, -5942),
    (-5542,
    -2815, 4006), (-4250, 5770, -1825)), 2, 3, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0323 : BasePool := (.node gPool3p21_pool21_part_0321
    gPool3p21_pool21_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0324 : BasePool := (.node gPool3p21_pool21_part_0320
    gPool3p21_pool21_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0325 : BasePool := (.leaf ⟨((4895, 4730, 2890), (-5350,
    3023, 4114), (1450, -4814, 5423)),
    2, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0326 : BasePool := (.leaf ⟨((-4495, -2590, -5270), (2030,
    -6913, 1666), (-5510, -434, 4913)), 2, 5,
    1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0327 : BasePool := (.node gPool3p21_pool21_part_0325
    gPool3p21_pool21_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0328 : BasePool := (.leaf ⟨((1745, -7174, 418), (7030,
    1615,
    -1630), (1490, 782, 7201)), 2, 5, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0329 : BasePool := (.leaf ⟨((4895, -5350, 1450), (-1450,
    -3103, -6554), (5350, 4054, -3103)), 2, 5, 5,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0330 : BasePool := (.node gPool3p21_pool21_part_0328
    gPool3p21_pool21_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0331 : BasePool := (.node gPool3p21_pool21_part_0327
    gPool3p21_pool21_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0332 : BasePool := (.node gPool3p21_pool21_part_0324
    gPool3p21_pool21_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0333 : BasePool := (.leaf ⟨((785, -406, 7342), (2870,
    6815,
    70), (-6770, 2842, 881)),
    2, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0334 : BasePool := (.leaf ⟨((-4625, -5042, -2806), (50,
    -3631, 6442), (-5770, 4010, 2305)), 2, 5, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0335 : BasePool := (.node gPool3p21_pool21_part_0333
    gPool3p21_pool21_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0336 : BasePool := (.leaf ⟨((-7135, 1682, -974), (530,
    5249,
    5182), (1870, 4930, -5185)), 2, 5, 10,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0337 : BasePool := (.leaf ⟨((5105, 50, 5350), (4990,
    2623,
    -4786), (-1930, 6914, 1777)), 2, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0338 : BasePool := (.node gPool3p21_pool21_part_0336
    gPool3p21_pool21_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0339 : BasePool := (.node gPool3p21_pool21_part_0335
    gPool3p21_pool21_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0340 : BasePool := (.leaf ⟨((-1055, 6994, -2158), (-4030,
    1265, 6070), (6110, 2042, 3631)), 2, 5,
    10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0341 : BasePool := (.leaf ⟨((7265, 842, -1094), (-1370,
    5119, -5158), (170, 5270, 5185)), 2, 5, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0342 : BasePool := (.node gPool3p21_pool21_part_0340
    gPool3p21_pool21_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0343 : BasePool := (.leaf ⟨((-7265, -686, -1198), (370,
    5215, -5230), (1330, -5198, -5089)), 2, 5,
    12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0344 : BasePool := (.leaf ⟨((5105, -1546, 5122), (1930,
    7135, 230), (-4990, 1178, 5329)), 2, 5, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0345 : BasePool := (.node gPool3p21_pool21_part_0343
    gPool3p21_pool21_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0346 : BasePool := (.node gPool3p21_pool21_part_0342
    gPool3p21_pool21_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0347 : BasePool := (.node gPool3p21_pool21_part_0339
    gPool3p21_pool21_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0348 : BasePool := (.node gPool3p21_pool21_part_0332
    gPool3p21_pool21_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0349 : BasePool := (.leaf ⟨((6145, 1450, -3850), (-3290,
    5887, -3034),
    (2470, 4234, 5537)), 2, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0350 : BasePool := (.leaf ⟨((-7105, -622, 1954), (290,
    6671,
    3178), (-2030,
    3130, -6385)), 2, 5, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0351 : BasePool := (.node gPool3p21_pool21_part_0349
    gPool3p21_pool21_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0352 : BasePool := (.leaf ⟨((1745, -418, 7174), (1490,
    -7201, -782), (7030,
    1630, -1615)), 2, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0353 : BasePool := (.leaf ⟨((-5215, 3434, -3962), (2570,
    6545, 2290), (4570, 238,
    -5809)), 2, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0354 : BasePool := (.node gPool3p21_pool21_part_0352
    gPool3p21_pool21_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0355 : BasePool := (.node gPool3p21_pool21_part_0351
    gPool3p21_pool21_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0356 : BasePool := (.leaf ⟨((-4495, -5626, -1682), (5770,
    -4625, 50),
    (-1090, -1282, 7201)), 2, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0357 : BasePool := (.leaf ⟨((-5375, 4894, 1358), (-4270,
    -5425, 2650), (2750,
    1142, 6769)), 2, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0358 : BasePool := (.node gPool3p21_pool21_part_0356
    gPool3p21_pool21_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0359 : BasePool := (.leaf ⟨((-2095, -694, -7058), (-2570,
    -6785, 1430),
    (-6610, 2858, 1681)), 2, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0360 : BasePool := (.leaf ⟨((2975, -6766, 238), (3730,
    1855,
    6110), (-5650,
    -2338, 4159)), 2, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0361 : BasePool := (.node gPool3p21_pool21_part_0359
    gPool3p21_pool21_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0362 : BasePool := (.node gPool3p21_pool21_part_0358
    gPool3p21_pool21_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0363 : BasePool := (.node gPool3p21_pool21_part_0355
    gPool3p21_pool21_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0364 : BasePool := (.leaf ⟨((-6335, -722, 3746), (3230,
    -4879, 4522), (2030, 5510, 4495)), 2, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0365 : BasePool := (.leaf ⟨((7295, -1090, -530), (530,
    5777,
    -4586), (1090, 4486, 5777)), 2, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0366 : BasePool := (.node gPool3p21_pool21_part_0364
    gPool3p21_pool21_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0367 : BasePool := (.leaf ⟨((4145, -5410, -2870), (5950,
    2737,
    3434), (-1450, -4234, 5887)), 2, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0368 : BasePool := (.leaf ⟨((6545, 1406, 3142), (3230,
    -175,
    -6650),
    (-1190, 7258, -769)), 2, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0369 : BasePool := (.node gPool3p21_pool21_part_0367
    gPool3p21_pool21_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0370 : BasePool := (.node gPool3p21_pool21_part_0366
    gPool3p21_pool21_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0371 : BasePool := (.leaf ⟨((-5185, -5182, -974), (-4930,
    5249, -1682), (1870, -530, -7135)), 2, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0372 : BasePool := (.leaf ⟨((-4577, -2686, -5150),
    (-4814,
    5423, 1450), (3250, 4250, -5105)), 3, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0373 : BasePool := (.node gPool3p21_pool21_part_0371
    gPool3p21_pool21_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0374 : BasePool := (.leaf ⟨((-401, 1682, -7190), (-5710,
    4495, 1370), (4682, 5626, 1055)), 3, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0375 : BasePool := (.leaf ⟨((2017, -6694, 2410), (-1094,
    -2767,
    -6770), (7030, 1490, -1745)), 3, 1, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0376 : BasePool := (.node gPool3p21_pool21_part_0374
    gPool3p21_pool21_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0377 : BasePool := (.node gPool3p21_pool21_part_0373
    gPool3p21_pool21_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0378 : BasePool := (.node gPool3p21_pool21_part_0370
    gPool3p21_pool21_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0379 : BasePool := (.node gPool3p21_pool21_part_0363
    gPool3p21_pool21_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0380 : BasePool := (.node gPool3p21_pool21_part_0348
    gPool3p21_pool21_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0381 : BasePool := (.node gPool3p21_pool21_part_0317
    gPool3p21_pool21_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0382 : BasePool := (.leaf ⟨((6511, -3502, -170), (3470,
    6385, 1370), (-502, -1286, 7265)), 3, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0383 : BasePool := (.leaf ⟨((-6385, 70, -3730), (3338,
    3409,
    -5650), (1666, -6562, -2975)), 3, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0384 : BasePool := (.node gPool3p21_pool21_part_0382
    gPool3p21_pool21_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0385 : BasePool := (.leaf ⟨((6767, 2806, 1010), (2906,
    -6767, -670), (670, 1010, -7295)), 3, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0386 : BasePool := (.leaf ⟨((7105,
    290, -2030), (-1982, 2849, -6530), (526, 6818, 2815)), 3, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0387 : BasePool := (.node gPool3p21_pool21_part_0385
    gPool3p21_pool21_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0388 : BasePool := (.node gPool3p21_pool21_part_0384
    gPool3p21_pool21_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0389 : BasePool := (.leaf ⟨((3775, 5150, 3730), (6238,
    -3841, -1010), (1234, 3662, -6305)), 3, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0390 : BasePool := (.leaf ⟨((4769, -5510, -1258), (-2042,
    -145, -7106), (5270, 4930, -1615)), 3, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0391 : BasePool := (.node gPool3p21_pool21_part_0389
    gPool3p21_pool21_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0392 : BasePool := (.leaf ⟨((5999, -230, -4318), (-3818,
    3185, -5474), (2030, 6670, 2465)), 3, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0393 : BasePool := (.leaf ⟨((-3521, 3170, -5678), (-6178,
    385, 4046), (2030, 6670, 2465)), 3, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0394 : BasePool := (.node gPool3p21_pool21_part_0392
    gPool3p21_pool21_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0395 : BasePool := (.node gPool3p21_pool21_part_0391
    gPool3p21_pool21_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0396 : BasePool := (.node gPool3p21_pool21_part_0388
    gPool3p21_pool21_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0397 : BasePool := (.leaf ⟨((497, -6170, 4046), (-3590,
    -3745, -5270), (6446, -1610, -3247)), 3, 2,
    1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0398 : BasePool := (.leaf ⟨((3887, 3730, 5066), (-3170,
    6305, -2210), (-5434, -1010, 4913)), 3, 2, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0399 : BasePool := (.node gPool3p21_pool21_part_0397
    gPool3p21_pool21_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0400 : BasePool := (.leaf ⟨((-5887, -2870, 3434), (1450,
    4145, 5950), (-4234, 5410, -2737)), 3, 2,
    1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0401 : BasePool := (.leaf ⟨((4625, -5270, -2350), (-4586,
    -5185, 2602), (-3502, -170, -6511)), 3, 2, 2,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0402 : BasePool := (.node gPool3p21_pool21_part_0400
    gPool3p21_pool21_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0403 : BasePool := (.node gPool3p21_pool21_part_0399
    gPool3p21_pool21_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0404 : BasePool := (.leaf ⟨((3857, 1870, 6026), (-2030,
    7055, -890), (-5974, -1190, 4193)),
    3, 2, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0405 : BasePool := (.leaf ⟨((-6641, -1870, 2662), (638,
    5185, 5234), (-3190, 4930, -4495)), 3, 2,
    2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0406 : BasePool := (.node gPool3p21_pool21_part_0404
    gPool3p21_pool21_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0407 : BasePool := (.leaf ⟨((1793, -4970, 5174), (-70,
    -5345, -5110), (7174, 1190, -1343)), 3, 2,
    6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0408 : BasePool := (.leaf ⟨((4033, 2870, 5494), (-2870,
    -4945, 4690), (5494, -4690, -1583)), 3, 2, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0409 : BasePool := (.node gPool3p21_pool21_part_0407
    gPool3p21_pool21_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0410 : BasePool := (.node gPool3p21_pool21_part_0406
    gPool3p21_pool21_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0411 : BasePool := (.node gPool3p21_pool21_part_0403
    gPool3p21_pool21_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0412 : BasePool := (.node gPool3p21_pool21_part_0396
    gPool3p21_pool21_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0413 : BasePool := (.leaf ⟨((-4031, 2030, -5858), (1742,
    -6335, -3394),
    (-5950, -3230, 2975)), 3, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0414 : BasePool := (.leaf ⟨((6145, -2470, -3290), (-314,
    5615, -4802), (4102,
    4130, 4561)), 3, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0415 : BasePool := (.node gPool3p21_pool21_part_0413
    gPool3p21_pool21_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0416 : BasePool := (.leaf ⟨((-5839, -2630, 3698), (-502,
    -5615, -4786),
    (4510, -4030, 4255)), 3, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0417 : BasePool := (.leaf ⟨((-5839, 3970, 2198), (2402,
    -335, 6986), (3850,
    6230, -1025)), 3, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0418 : BasePool := (.node gPool3p21_pool21_part_0416
    gPool3p21_pool21_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0419 : BasePool := (.node gPool3p21_pool21_part_0415
    gPool3p21_pool21_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0420 : BasePool := (.leaf ⟨((-3505, -530, -6490), (-1406,
    -7135,
    1342), (-6358, 1870, 3281)), 3, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0421 : BasePool := (.leaf ⟨((785, -5630, 4730), (-3694,
    -4415,
    -4642), (6358, -1870, -3281)), 3, 2, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0422 : BasePool := (.node gPool3p21_pool21_part_0420
    gPool3p21_pool21_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0423 : BasePool := (.leaf ⟨((4255, -5830, -1610), (6026,
    4255, 518), (518, -1610, 7199)), 3, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0424 : BasePool := (.leaf ⟨((7217, 1270, -994), (-1450,
    7105,
    -1450), (706, 1610, 7183)), 3, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0425 : BasePool := (.node gPool3p21_pool21_part_0423
    gPool3p21_pool21_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0426 : BasePool := (.node gPool3p21_pool21_part_0422
    gPool3p21_pool21_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0427 : BasePool := (.node gPool3p21_pool21_part_0419
    gPool3p21_pool21_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0428 : BasePool := (.leaf ⟨((-5857, -4010,
    -2074), (-890, -2305, 6970), (-4426, 5770, 1343)), 3, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0429 : BasePool := (.leaf ⟨((1073, -7250, 986),
    (670, -895, -7310), (7286, 1150, 527)), 3, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0430 : BasePool := (.node gPool3p21_pool21_part_0428
    gPool3p21_pool21_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0431 : BasePool := (.leaf ⟨((4063, -5950, 1666),
    (1330, -1105, -7190), (6034, 4250, 463)), 3, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0432 : BasePool := (.leaf ⟨((175, 3230, -6650), (6574,
    2975, 1618), (3382, -5950, -2801)), 3, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0433 : BasePool := (.node gPool3p21_pool21_part_0431
    gPool3p21_pool21_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0434 : BasePool := (.node gPool3p21_pool21_part_0430
    gPool3p21_pool21_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0435 : BasePool := (.leaf ⟨((6895, -1870,
    -1910), (-2446, -6545, -2422), (-1078, 2890, -6721)), 3, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0436 : BasePool := (.leaf ⟨((5105, -3170,
    4310), (2834, 6655, 1538), (-4538, 590, 5809)), 3, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0437 : BasePool := (.node gPool3p21_pool21_part_0435
    gPool3p21_pool21_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0438 : BasePool := (.leaf ⟨((7135, -1930,
    -230), (1546, 5105, 5122), (-1178, -4990, 5329)), 3, 3, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0439 : BasePool := (.leaf ⟨((2975, -5270, 4250),
    (-406, 4495, 5858), (-6758, -2590, 1519)), 3, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0440 : BasePool := (.node gPool3p21_pool21_part_0438
    gPool3p21_pool21_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0441 : BasePool := (.node gPool3p21_pool21_part_0437
    gPool3p21_pool21_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0442 : BasePool := (.node gPool3p21_pool21_part_0434
    gPool3p21_pool21_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0443 : BasePool := (.node gPool3p21_pool21_part_0427
    gPool3p21_pool21_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0444 : BasePool := (.node gPool3p21_pool21_part_0412
    gPool3p21_pool21_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0445 : BasePool := (.leaf ⟨((2927, 3670, 5714), (4790,
    3295,
    -4570), (-4814, 5510, -1073)), 3, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0446 : BasePool := (.leaf ⟨((-895, 3430, -6490), (-1946,
    -6415, -3122), (-7078, 1330, 1679)), 3, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0447 : BasePool := (.node gPool3p21_pool21_part_0445
    gPool3p21_pool21_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0448 : BasePool := (.leaf ⟨((1297, -7090, 1654), (3890,
    2095, 5930), (-6154, -170, 4097)), 3, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0449 : BasePool := (.leaf ⟨((-1871, 6110, -3722), (-7022,
    -2305, -254), (-1370, 3470, 6385)), 3, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0450 : BasePool := (.node gPool3p21_pool21_part_0448
    gPool3p21_pool21_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0451 : BasePool := (.node gPool3p21_pool21_part_0447
    gPool3p21_pool21_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0452 : BasePool := (.leaf ⟨((5249, 3190, 4118), (-2182,
    6655, -2374), (-4730, 470, 5665)), 3, 3,
    10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0453 : BasePool := (.leaf ⟨((7295, 70, -1210), (-406,
    -6815,
    -2842), (-1142, 2870, -6719)), 3, 3, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0454 : BasePool := (.node gPool3p21_pool21_part_0452
    gPool3p21_pool21_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0455 : BasePool := (.leaf ⟨((5537, 2290, 4334), (4610,
    -4655, -3430), (1666, 5270, -4913)), 3, 3, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0456 : BasePool := (.leaf ⟨((-785, 2870, -6770), (-406,
    -6815, -2842), (-7342, 70, 881)), 3, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0457 : BasePool := (.node gPool3p21_pool21_part_0455
    gPool3p21_pool21_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0458 : BasePool := (.node gPool3p21_pool21_part_0454
    gPool3p21_pool21_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0459 : BasePool := (.node gPool3p21_pool21_part_0451
    gPool3p21_pool21_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0460 : BasePool := (.leaf ⟨((-5455, 3130, 3890), (-2326,
    3505, -6082), (-4418, -5710,
    -1601)), 3, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0461 : BasePool := (.leaf ⟨((2975, -5270, 4250), (-5386,
    -4655, -2002), (4102, -2290,
    -5711)), 3, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0462 : BasePool := (.node gPool3p21_pool21_part_0460
    gPool3p21_pool21_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0463 : BasePool := (.leaf ⟨((-4159, 5650, -2338), (-238,
    -2975, -6766), (-6110,
    -3730, 1855)), 3, 3, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0464 : BasePool := (.leaf ⟨((5903, 2410, 3746), (4390,
    -2095, -5570), (-754, 6670,
    -3103)), 3, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0465 : BasePool := (.node gPool3p21_pool21_part_0463
    gPool3p21_pool21_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0466 : BasePool := (.node gPool3p21_pool21_part_0462
    gPool3p21_pool21_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0467 : BasePool := (.leaf ⟨((-6271, -3470, -1822), (-478,
    -2735, 6854),
    (-3890, 5930, 2095)), 3, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0468 : BasePool := (.leaf ⟨((-2575, -2270, -6550), (6914,
    -335, -2602),
    (502, -7030, 2239)), 3, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0469 : BasePool := (.node gPool3p21_pool21_part_0467
    gPool3p21_pool21_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0470 : BasePool := (.leaf ⟨((1183, -2050, 7006), (290,
    7105,
    2030),
    (-7294, -50, 1217)), 3, 3, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0471 : BasePool := (.leaf ⟨((-3377, 6230, -2114), (3430,
    3695, 5410), (5614,
    1490, -4577)), 3, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0472 : BasePool := (.node gPool3p21_pool21_part_0470
    gPool3p21_pool21_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0473 : BasePool := (.node gPool3p21_pool21_part_0469
    gPool3p21_pool21_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0474 : BasePool := (.node gPool3p21_pool21_part_0466
    gPool3p21_pool21_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0475 : BasePool := (.node gPool3p21_pool21_part_0459
    gPool3p21_pool21_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0476 : BasePool := (.leaf ⟨((4369, -3850, 4558),
    (-442, 5425, 5006), (-5950, -3230, 2975)), 3, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0477 : BasePool := (.leaf ⟨((-1105, -6530, 3290), (2414,
    2815, 6398), (-6902, 2030, 1711)), 3, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0478 : BasePool := (.node gPool3p21_pool21_part_0476
    gPool3p21_pool21_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0479 : BasePool := (.leaf ⟨((5185, 2630, 4570), (-4454,
    5615, 1822), (-2822, -4030, 5521)), 3, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0480 : BasePool := (.leaf ⟨((6385, -1666, -3338), (-3730,
    -2975, -5650), (-70, 6562, -3409)), 3, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0481 : BasePool := (.node gPool3p21_pool21_part_0479
    gPool3p21_pool21_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0482 : BasePool := (.node gPool3p21_pool21_part_0478
    gPool3p21_pool21_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0483 : BasePool := (.leaf ⟨((3425, 4114, 5102),
    (-5230, 5185, -670), (-3950, -3298, 5311)), 3, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0484 : BasePool := (.leaf ⟨((4465, -2074, 5518), (1930,
    7055, 1090), (-5570, 782, 4801)), 3, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0485 : BasePool := (.node gPool3p21_pool21_part_0483
    gPool3p21_pool21_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0486 : BasePool := (.leaf ⟨((-3745, -2414, -5902),
    (-6370,
    1105, 3590), (-290, 6902, -2639)), 3, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0487 : BasePool := (.leaf ⟨((-7295, -670, -1010), (-1010,
    6767,
    2806), (670, 2906, -6767)), 3, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0488 : BasePool := (.node gPool3p21_pool21_part_0486
    gPool3p21_pool21_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0489 : BasePool := (.node gPool3p21_pool21_part_0485
    gPool3p21_pool21_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0490 : BasePool := (.node gPool3p21_pool21_part_0482
    gPool3p21_pool21_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0491 : BasePool := (.leaf ⟨((-7105, 1270,
    1610), (1450, 7217, 706), (-1450, 994, -7183)), 3, 5, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0492 : BasePool := (.leaf ⟨((-5615, -4786, 502),
    (4030, -4255, 4510), (-2630, 3698, 5839)), 3, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0493 : BasePool := (.node gPool3p21_pool21_part_0491
    gPool3p21_pool21_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0494 : BasePool := (.leaf ⟨((-2255, 6974, 982),
    (-5570, -1135, -4730), (-4310, -2182, 5599)), 3, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0495 : BasePool := (.leaf ⟨((6655, -3190, -470),
    (-2890, -5423, -4114), (1430, 3886, -6127)), 3, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0496 : BasePool := (.node gPool3p21_pool21_part_0494
    gPool3p21_pool21_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0497 : BasePool := (.node gPool3p21_pool21_part_0493
    gPool3p21_pool21_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0498 : BasePool := (.leaf ⟨((4655,
    -4610, -3430), (-2290, -5537, 4334), (-5270, -1666, -4913)), 3, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0499 : BasePool := (.leaf ⟨((-5455,
    3130, 3890), (-3590, -6463, 166), (3470, -1766, 6287)), 3, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0500 : BasePool := (.node gPool3p21_pool21_part_0498
    gPool3p21_pool21_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0501 : BasePool := (.leaf ⟨((7055,
    -1190, -1870), (-890, 4193, -6026), (2030, 5974, 3857)), 3, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0502 : BasePool := (.leaf ⟨((3695, -2270,
    5990), (4930, 5423, -986), (-4090, 4486, 4223)), 3, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0503 : BasePool := (.node gPool3p21_pool21_part_0501
    gPool3p21_pool21_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0504 : BasePool := (.node gPool3p21_pool21_part_0500
    gPool3p21_pool21_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0505 : BasePool := (.node gPool3p21_pool21_part_0497
    gPool3p21_pool21_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0506 : BasePool := (.node gPool3p21_pool21_part_0490
    gPool3p21_pool21_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0507 : BasePool := (.node gPool3p21_pool21_part_0475
    gPool3p21_pool21_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0508 : BasePool := (.node gPool3p21_pool21_part_0444
    gPool3p21_pool21_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0509 : BasePool := (.node gPool3p21_pool21_part_0381
    gPool3p21_pool21_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p21_pool21_part_0510 : BasePool := (.node gPool3p21_pool21_part_0254
    gPool3p21_pool21_part_0509)

/-- Generated certificate root. -/
noncomputable def pool21 : BasePool := gPool3p21_pool21_part_0510

theorem pool21_ok : poolValid 17 29 dirs17 dirs29 pool21 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
