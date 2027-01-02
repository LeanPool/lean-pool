/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p62 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool62` for the quad geo pool8p62 case. -/
noncomputable abbrev gPool8p62_pool62Part0000 : BasePool := (.leaf ⟨((245, 7880, 6160), (7480,
    -4235, 5120), (6640, 4480, -5995)), 2, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0001 : BasePool := (.leaf ⟨((-8845, 3760, -2780), (4640,
    7795,
    -4220), (580, -5020, -8635)), 4, 0, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0002 : BasePool := (.node gPool8p62_pool62Part0000
    gPool8p62_pool62Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0003 : BasePool := (.leaf ⟨((-825, 3762, -9234), (5130,
    -7785, -3630), (-8550, -5034, -1287)), 0, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0004 : BasePool := (.leaf ⟨((-1067, -5240, -8456), (9640,
    1555, -2180), (2456, -8380, 4883)), 1, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0005 : BasePool := (.node gPool8p62_pool62Part0003
    gPool8p62_pool62Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0006 : BasePool := (.node gPool8p62_pool62Part0002
    gPool8p62_pool62Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0007 : BasePool := (.leaf ⟨((-7483, -1060,
    -6556), (6380, 1595, -7540), (1844, -9820, -517)), 1, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0008 : BasePool := (.leaf ⟨((6835, 6196,
    -3872), (-7220, 4915, -4880), (-1120, 6128, 7829)), 1, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0009 : BasePool := (.node gPool8p62_pool62Part0007
    gPool8p62_pool62Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0010 : BasePool := (.leaf ⟨((3245,
    -9460, -280), (-1100, -83, -9944), (9400, 3256, -1067)), 1, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0011 : BasePool := (.leaf ⟨((1285, -8708,
    4756), (-8980, 1019, 4292), (-4220, -4820, -7685)), 1, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0012 : BasePool := (.node gPool8p62_pool62Part0010
    gPool8p62_pool62Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0013 : BasePool := (.node gPool8p62_pool62Part0009
    gPool8p62_pool62Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0014 : BasePool := (.node gPool8p62_pool62Part0006
    gPool8p62_pool62Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0015 : BasePool := (.leaf ⟨((235, 6976, 7168), (9920,
    755,
    -1060), (-1280, 7132, -6899)), 1, 5, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0016 : BasePool := (.leaf ⟨((-7685, 4756, -4292), (-4220,
    1285, 8980), (4820, 8708, 1019)), 1, 5, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0017 : BasePool := (.node gPool8p62_pool62Part0015
    gPool8p62_pool62Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0018 : BasePool := (.leaf ⟨((-3245, -5720, 7540), (-2600,
    8203, 5104), (-9100, -304, -4147)), 1, 5, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0019 : BasePool := (.leaf ⟨((1427, -5020, 8536), (-6940,
    5645, 4480), (-7064, -6560, -2677)), 2, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0020 : BasePool := (.node gPool8p62_pool62Part0018
    gPool8p62_pool62Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0021 : BasePool := (.node gPool8p62_pool62Part0017
    gPool8p62_pool62Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0022 : BasePool := (.leaf ⟨((3949, 2020, -8968), (-7132,
    -5485, -4376), (-5800, 8120, -725)), 2, 2,
    3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0023 : BasePool := (.leaf ⟨((4613, -6820, -5684), (-8780,
    -2555, -4060), (1316, 6860, -7163)), 2, 3, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0024 : BasePool := (.node gPool8p62_pool62Part0022
    gPool8p62_pool62Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0025 : BasePool := (.leaf ⟨((-4997, -7220, 4796), (7580,
    -955, 6460), (-4204, 6860, 5947)), 2, 3, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0026 : BasePool := (.leaf ⟨((7675, 700, 6380), (-428,
    9979,
    -580), (-6404, 172, 7685)), 2, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0027 : BasePool := (.node gPool8p62_pool62Part0025
    gPool8p62_pool62Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0028 : BasePool := (.node gPool8p62_pool62Part0024
    gPool8p62_pool62Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0029 : BasePool := (.node gPool8p62_pool62Part0021
    gPool8p62_pool62Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0030 : BasePool := (.node gPool8p62_pool62Part0014
    gPool8p62_pool62Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0031 : BasePool := (.leaf ⟨((-725, -9800, 1880), (-232,
    1901, 9820), (-9976, 668,
    -365)), 2, 4, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0032 : BasePool := (.leaf ⟨((301, 8468, -5320), (-3500,
    5075, 7880), (9368, 1624, 3115)),
    4, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0033 : BasePool := (.node gPool8p62_pool62Part0031
    gPool8p62_pool62Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0034 : BasePool := (.leaf ⟨((-5075, 200, -8620), (7192,
    -5419, -4360), (-4756, -8408,
    2605)), 4, 1, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0035 : BasePool := (.leaf ⟨((-6035, -2020, -7720),
    (-4316,
    -7315, 5288), (-6712, 6520,
    3541)), 4, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0036 : BasePool := (.node gPool8p62_pool62Part0034
    gPool8p62_pool62Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0037 : BasePool := (.node gPool8p62_pool62Part0033
    gPool8p62_pool62Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0038 : BasePool := (.leaf ⟨((-7685, -580, 6380), (6196,
    -3205, 7172),
    (1628, 9460, 2821)), 4, 3, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0039 : BasePool := (.leaf ⟨((3115, -472, -9496), (-6520,
    -7379, -1772),
    (-6920, 6740, -2605)), 4, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0040 : BasePool := (.node gPool8p62_pool62Part0038
    gPool8p62_pool62Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0041 : BasePool := (.leaf ⟨((2995, 1088, -9484), (9440,
    1141, 3112),
    (1420, -9880, -685)), 4, 6, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0042 : BasePool := (.leaf ⟨((-9715, 2204, -928), (-580,
    1595, 9860), (2320,
    9628, -1421)), 1, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0043 : BasePool := (.node gPool8p62_pool62Part0041
    gPool8p62_pool62Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0044 : BasePool := (.node gPool8p62_pool62Part0040
    gPool8p62_pool62Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0045 : BasePool := (.node gPool8p62_pool62Part0037
    gPool8p62_pool62Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0046 : BasePool := (.leaf ⟨((-1305, 9810, -1470), (9570,
    855,
    -2790), (-2610, -1770, -9495)), 0, 0, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0047 : BasePool := (.leaf ⟨((2285, 8120, -5380), (-8744,
    -725,
    -4808), (-4292, 5800, 6931)), 1, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0048 : BasePool := (.node gPool8p62_pool62Part0046
    gPool8p62_pool62Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0049 : BasePool := (.leaf ⟨((8645, -2980, 4060), (2324,
    -4795,
    -8468), (4468, 8260, -3451)), 2, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0050 : BasePool := (.leaf ⟨((3973, 2740, -8764), (-580,
    9605, 2740),
    (9164, -580, 3973)), 2, 3, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0051 : BasePool := (.node gPool8p62_pool62Part0049
    gPool8p62_pool62Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0052 : BasePool := (.node gPool8p62_pool62Part0048
    gPool8p62_pool62Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0053 : BasePool := (.leaf ⟨((5365, -7280, 4280), (5104,
    6835,
    5228), (-6728, -620, 7379)), 2, 3, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0054 : BasePool := (.leaf ⟨((7085, 6920, 1420), (-1928,
    3829, -9040),
    (-6796, 6128, 4045)), 2, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0055 : BasePool := (.node gPool8p62_pool62Part0053
    gPool8p62_pool62Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0056 : BasePool := (.leaf ⟨((5683, -3520, -7444), (1760,
    9355,
    -3080), (8044, 440, 5933)), 4, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0057 : BasePool := (.leaf ⟨((8173, -280, -5764), (1240,
    9845, 1280),
    (5636, -1760, 8077)), 4, 3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0058 : BasePool := (.node gPool8p62_pool62Part0056
    gPool8p62_pool62Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0059 : BasePool := (.node gPool8p62_pool62Part0055
    gPool8p62_pool62Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0060 : BasePool := (.node gPool8p62_pool62Part0052
    gPool8p62_pool62Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0061 : BasePool := (.node gPool8p62_pool62Part0045
    gPool8p62_pool62Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0062 : BasePool := (.node gPool8p62_pool62Part0030
    gPool8p62_pool62Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0063 : BasePool := (.leaf ⟨((-5965,
    -3520, 7220), (4880, 5555, 6740), (-6380, 7540, -1595)), 1, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0064 : BasePool := (.leaf ⟨((4455, 8910,
    -930), (3630, -2745, -8910), (-8190, 3630, -4455)), 0, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0065 : BasePool := (.node gPool8p62_pool62Part0063
    gPool8p62_pool62Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0066 : BasePool := (.leaf ⟨((9325, 200,
    3620), (-1880, -8275, 5300), (3100, -5620, -7675)), 4, 0, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0067 : BasePool := (.leaf ⟨((-3205, 9460, 580),
    (9260, 2995, 2320), (2020, 1280, -9715)), 4, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0068 : BasePool := (.node gPool8p62_pool62Part0066
    gPool8p62_pool62Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0069 : BasePool := (.node gPool8p62_pool62Part0065
    gPool8p62_pool62Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0070 : BasePool := (.leaf ⟨((8005, 4420,
    4060), (5356, -8315, -1508), (2708, 3380, -9019)), 1, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0071 : BasePool := (.leaf ⟨((6707, 7424, 20),
    (-6976, 6293, 3440), (2540, -2320, 9395)), 1, 4, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0072 : BasePool := (.node gPool8p62_pool62Part0070
    gPool8p62_pool62Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0073 : BasePool := (.leaf ⟨((-4045, -9040,
    -1420), (-8240, 2923, 4864), (-3980, 3136, -8627)), 1, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0074 : BasePool := (.leaf ⟨((4525, -7064,
    5452), (-8120, -725, 5800), (-3700, -7048, -6061)), 1, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0075 : BasePool := (.node gPool8p62_pool62Part0073
    gPool8p62_pool62Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0076 : BasePool := (.node gPool8p62_pool62Part0072
    gPool8p62_pool62Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0077 : BasePool := (.node gPool8p62_pool62Part0069
    gPool8p62_pool62Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0078 : BasePool := (.leaf ⟨((-7867, 5900, -1844), (5380,
    8005, 2660), (3044, 1100, -9467)), 2, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0079 : BasePool := (.leaf ⟨((5965, -8032, -76), (3520,
    2699,
    -8968), (7220, 5320, 4435)), 4, 5, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0080 : BasePool := (.node gPool8p62_pool62Part0078
    gPool8p62_pool62Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0081 : BasePool := (.leaf ⟨((9355, -2464, 2552), (-3520,
    -5555, 7540), (-440, -7948, -6061)), 4, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0082 : BasePool := (.leaf ⟨((-5075, -8120, -2900),
    (-8584,
    5075, 812), (812, 2900, -9541)), 1, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0083 : BasePool := (.node gPool8p62_pool62Part0081
    gPool8p62_pool62Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0084 : BasePool := (.node gPool8p62_pool62Part0080
    gPool8p62_pool62Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0085 : BasePool := (.leaf ⟨((-7545, -5058, -4194),
    (-6570,
    5895, 4710), (90, 6306, -7767)), 0, 5, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0086 : BasePool := (.leaf ⟨((-7685, -4820, -4220), (6380,
    -6355, -4360), (-580, -6040, 7955)), 1, 0, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0087 : BasePool := (.node gPool8p62_pool62Part0085
    gPool8p62_pool62Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0088 : BasePool := (.leaf ⟨((-2245, -8260, -5180),
    (-2660,
    -4595, 8480), (-9380, 3280, -1165)), 2, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0089 : BasePool := (.leaf ⟨((-4311, 2010, 8802), (-7710,
    -5895, -2430), (4698, -7830, 4089)), 0, 2, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0090 : BasePool := (.node gPool8p62_pool62Part0088
    gPool8p62_pool62Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0091 : BasePool := (.node gPool8p62_pool62Part0087
    gPool8p62_pool62Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0092 : BasePool := (.node gPool8p62_pool62Part0084
    gPool8p62_pool62Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0093 : BasePool := (.node gPool8p62_pool62Part0077
    gPool8p62_pool62Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0094 : BasePool := (.leaf ⟨((-3661, 8180, 4448), (-7052,
    685, -7064), (-6080, -5720,
    5515)), 1, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0095 : BasePool := (.leaf ⟨((-301, 3500, 9368), (-8468,
    -5075, 1624), (5320, -7880, 3115)),
    1, 3, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0096 : BasePool := (.node gPool8p62_pool62Part0094
    gPool8p62_pool62Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0097 : BasePool := (.leaf ⟨((1595, -580, 9860), (6740,
    -7237, -1516), (7220, 6884, -763)),
    1, 5, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0098 : BasePool := (.leaf ⟨((-461, -4640, 8852), (-2848,
    8555, 4336), (-9580, -2320, -1715)), 2,
    2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0099 : BasePool := (.node gPool8p62_pool62Part0097
    gPool8p62_pool62Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0100 : BasePool := (.node gPool8p62_pool62Part0096
    gPool8p62_pool62Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0101 : BasePool := (.leaf ⟨((1805, -9820, 640), (8284,
    1165,
    -5488), (5312, 1520,
    8341)), 2, 2, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0102 : BasePool := (.leaf ⟨((-4085, 7720, 4880), (2264,
    6035, -7652), (-8848, -2020,
    -4211)), 2, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0103 : BasePool := (.node gPool8p62_pool62Part0101
    gPool8p62_pool62Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0104 : BasePool := (.leaf ⟨((-9331, 1508, 3280), (-2020,
    -9715, -1280), (2992,
    -1856, 9365)), 2, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0105 : BasePool := (.leaf ⟨((-1861, -5452, -8180), (5020,
    -7685, 3980), (-8452,
    -3364, 4165)), 2, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0106 : BasePool := (.node gPool8p62_pool62Part0104
    gPool8p62_pool62Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0107 : BasePool := (.node gPool8p62_pool62Part0103
    gPool8p62_pool62Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0108 : BasePool := (.node gPool8p62_pool62Part0100
    gPool8p62_pool62Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0109 : BasePool := (.leaf ⟨((4019, -2992, -8660), (9040,
    -245, 4280), (-1492, -9544, 2605)), 2, 4, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0110 : BasePool := (.leaf ⟨((-2797, -200, 9604), (-440,
    9995,
    80), (-9596, -400, -2803)), 4, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0111 : BasePool := (.node gPool8p62_pool62Part0109
    gPool8p62_pool62Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0112 : BasePool := (.leaf ⟨((-4235, 7480, -5120), (7880,
    245,
    -6160), (-4480, -6640, -5995)), 1, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0113 : BasePool := (.leaf ⟨((1595, -9820, 1060), (580,
    1165,
    9920),
    (-9860, -1520, 755)), 2, 0, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0114 : BasePool := (.node gPool8p62_pool62Part0112
    gPool8p62_pool62Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0115 : BasePool := (.node gPool8p62_pool62Part0111
    gPool8p62_pool62Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0116 : BasePool := (.leaf ⟨((-1525, -9880, -400), (-8600,
    1525, -4880), (4880, -400, -8725)), 1, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0117 : BasePool := (.leaf ⟨((-395, 9920, -1240), (-9920,
    -235,
    1280), (1240, 1280, 9845)), 4, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0118 : BasePool := (.node gPool8p62_pool62Part0116
    gPool8p62_pool62Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0119 : BasePool := (.leaf ⟨((-3465, 6330, -6930), (-4386,
    -7623, -4770), (-8298, 1386, 5415)), 0, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0120 : BasePool := (.leaf ⟨((9995, -400, -200), (400,
    5995,
    8000), (-200, -8000, 6005)), 2, 0, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0121 : BasePool := (.node gPool8p62_pool62Part0119
    gPool8p62_pool62Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0122 : BasePool := (.node gPool8p62_pool62Part0118
    gPool8p62_pool62Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0123 : BasePool := (.node gPool8p62_pool62Part0115
    gPool8p62_pool62Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0124 : BasePool := (.node gPool8p62_pool62Part0108
    gPool8p62_pool62Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0125 : BasePool := (.node gPool8p62_pool62Part0093
    gPool8p62_pool62Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0126 : BasePool := (.node gPool8p62_pool62Part0062
    gPool8p62_pool62Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0127 : BasePool := (.leaf ⟨((5995, -6160, 5120), (6640,
    245,
    -7480), (4480, 7880, 4235)), 4, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0128 : BasePool := (.leaf ⟨((9495, 3090, -630), (-3066,
    9513, 450), (738, -234, 9975)), 0, 4, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0129 : BasePool := (.node gPool8p62_pool62Part0127
    gPool8p62_pool62Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0130 : BasePool := (.leaf ⟨((-5491, 2780, -7888), (-7388,
    -6035, 3016), (-3920, 7480, 5365)), 1, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0131 : BasePool := (.leaf ⟨((3221, 80, -9472), (-5072,
    -8435, -1796), (-8000, 5380, -2675)), 1, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0132 : BasePool := (.node gPool8p62_pool62Part0130
    gPool8p62_pool62Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0133 : BasePool := (.node gPool8p62_pool62Part0129
    gPool8p62_pool62Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0134 : BasePool := (.leaf ⟨((-1229, -9920, -428), (4928,
    -235, -8704), (8620, -1280, 4915)), 1, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0135 : BasePool := (.leaf ⟨((-109, -3100, 9512), (-2012,
    9325, 3016), (-9800, -1880, -725)), 1, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0136 : BasePool := (.node gPool8p62_pool62Part0134
    gPool8p62_pool62Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0137 : BasePool := (.leaf ⟨((1555, 4420, -8840), (-9724,
    2285, -568), (1768, 8680, 4651)), 1, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0138 : BasePool := (.leaf ⟨((7795, -6020, -1760), (5636,
    7955, -2248), (2752, 760, 9589)), 1, 3, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0139 : BasePool := (.node gPool8p62_pool62Part0137
    gPool8p62_pool62Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0140 : BasePool := (.node gPool8p62_pool62Part0136
    gPool8p62_pool62Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0141 : BasePool := (.node gPool8p62_pool62Part0133
    gPool8p62_pool62Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0142 : BasePool := (.leaf ⟨((4403, -7504, 4940), (1904,
    -4597, -8680), (8780, 4760, -595)),
    1, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0143 : BasePool := (.leaf ⟨((6317, -7756, 200), (4556,
    3917,
    8000), (-6280, -4960, 6005)), 1, 4,
    18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0144 : BasePool := (.node gPool8p62_pool62Part0142
    gPool8p62_pool62Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0145 : BasePool := (.leaf ⟨((-5125, 8588, 284), (-6500,
    -4091, 6412), (5620, 3100, 7675)), 1, 5,
    23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0146 : BasePool := (.leaf ⟨((6355, -7724, 232), (-6380,
    -5075, 5800), (-4360, -3832, -8149)), 1, 6, 21,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0147 : BasePool := (.node gPool8p62_pool62Part0145
    gPool8p62_pool62Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0148 : BasePool := (.node gPool8p62_pool62Part0144
    gPool8p62_pool62Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0149 : BasePool := (.leaf ⟨((9101, -2020, -3632), (3868,
    7315, 5624), (1520, -6520, 7435)),
    2, 2, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0150 : BasePool := (.leaf ⟨((-6853, 7220, -1004), (2020,
    3205, 9260), (7004, 6140, -3653)), 2, 2,
    22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0151 : BasePool := (.node gPool8p62_pool62Part0149
    gPool8p62_pool62Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0152 : BasePool := (.leaf ⟨((685, -8180, 5720), (8756,
    3245,
    3592), (-4792, 4760, 7381)), 2, 3,
    2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0153 : BasePool := (.leaf ⟨((-4597, 5096, -7280), (-5096,
    5203, 6860), (7280, 6860, 205)), 2, 4, 14,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0154 : BasePool := (.node gPool8p62_pool62Part0152
    gPool8p62_pool62Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0155 : BasePool := (.node gPool8p62_pool62Part0151
    gPool8p62_pool62Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0156 : BasePool := (.node gPool8p62_pool62Part0148
    gPool8p62_pool62Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0157 : BasePool := (.node gPool8p62_pool62Part0141
    gPool8p62_pool62Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0158 : BasePool := (.leaf ⟨((4909, -812, -8680), (7700,
    5075, 3880), (4088,
    -8584, 3115)), 2, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0159 : BasePool := (.leaf ⟨((5237, -6016, 6040), (-3616,
    -7987, -4820), (7720, 340,
    -6355)), 2, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0160 : BasePool := (.node gPool8p62_pool62Part0158
    gPool8p62_pool62Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0161 : BasePool := (.leaf ⟨((3445, -7160, 6080), (9272,
    3629, -980), (-1504,
    5972, 7885)), 2, 4, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0162 : BasePool := (.leaf ⟨((-1165, 580, -9920), (-7108,
    6931, 1240), (6944, 7192,
    -395)), 4, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0163 : BasePool := (.node gPool8p62_pool62Part0161
    gPool8p62_pool62Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0164 : BasePool := (.node gPool8p62_pool62Part0160
    gPool8p62_pool62Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0165 : BasePool := (.leaf ⟨((-3115, -9320, -1880),
    (-2104,
    2605, -9428),
    (9272, -2540, -2771)), 4, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0166 : BasePool := (.leaf ⟨((-6355, 7720, 340), (-7480,
    -6035, -2780),
    (-1940, -2020, 9605)), 4, 0, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0167 : BasePool := (.node gPool8p62_pool62Part0165
    gPool8p62_pool62Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0168 : BasePool := (.leaf ⟨((-6345, -4770, -6090),
    (-7578,
    5415,
    3654), (1554, 6930, -7047)), 0, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0169 : BasePool := (.leaf ⟨((-4787, -3440, -8084),
    (-3440,
    9205,
    -1880), (8084, 1880, -5587)), 1, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0170 : BasePool := (.node gPool8p62_pool62Part0168
    gPool8p62_pool62Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0171 : BasePool := (.node gPool8p62_pool62Part0167
    gPool8p62_pool62Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0172 : BasePool := (.node gPool8p62_pool62Part0164
    gPool8p62_pool62Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0173 : BasePool := (.leaf ⟨((-4019, 9040,
    -1492), (-2992, 245, 9544), (8660, 4280, 2605)), 2, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0174 : BasePool := (.leaf ⟨((-5755, 3620, -7340),
    (7780, -365, -6280), (-2540, -9320, -2605)), 2, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0175 : BasePool := (.node gPool8p62_pool62Part0173
    gPool8p62_pool62Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0176 : BasePool := (.leaf ⟨((-3835, -620,
    9220), (-3644, 9275, -892), (-8492, -3700, -3781)), 4, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0177 : BasePool := (.leaf ⟨((-5481, -450,
    -8358), (7830, 3255, -5310), (2958, -9450, -1431)), 0, 2, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0178 : BasePool := (.node gPool8p62_pool62Part0176
    gPool8p62_pool62Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0179 : BasePool := (.node gPool8p62_pool62Part0175
    gPool8p62_pool62Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0180 : BasePool := (.leaf ⟨((6125, -4168, -6724), (-5800,
    -8149, -232), (-5380, 4040, -7405)), 1, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0181 : BasePool := (.leaf ⟨((9395, -3424, 332), (2080,
    4885,
    -8480), (2740, 8032, 5299)), 1, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0182 : BasePool := (.node gPool8p62_pool62Part0180
    gPool8p62_pool62Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0183 : BasePool := (.leaf ⟨((8939, -4000, -2048), (-4448,
    -8525, -2764), (-640, 3380, -9395)), 2, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0184 : BasePool := (.leaf ⟨((1709, -4840, -8588), (6712,
    6955, -2584), (7220, -5320, 4435)), 2, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0185 : BasePool := (.node gPool8p62_pool62Part0183
    gPool8p62_pool62Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0186 : BasePool := (.node gPool8p62_pool62Part0182
    gPool8p62_pool62Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0187 : BasePool := (.node gPool8p62_pool62Part0179
    gPool8p62_pool62Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0188 : BasePool := (.node gPool8p62_pool62Part0172
    gPool8p62_pool62Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0189 : BasePool := (.node gPool8p62_pool62Part0157
    gPool8p62_pool62Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0190 : BasePool := (.leaf ⟨((6227, -3380, -7064), (-2740,
    -9395, 2080), (-7336, 640,
    -6773)), 4, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0191 : BasePool := (.leaf ⟨((7379, -1940, 6472), (-5972,
    -6355, 4904), (3160, -7480,
    -5845)), 4, 2, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0192 : BasePool := (.node gPool8p62_pool62Part0190
    gPool8p62_pool62Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0193 : BasePool := (.leaf ⟨((2555, -2020, 9460), (6820,
    7315, -280), (-6860,
    6520, 3245)), 2, 0, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0194 : BasePool := (.leaf ⟨((7085, -5620, 4280), (-1420,
    4805, 8660), (-6920, -6740,
    2605)), 1, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0195 : BasePool := (.node gPool8p62_pool62Part0193
    gPool8p62_pool62Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0196 : BasePool := (.node gPool8p62_pool62Part0192
    gPool8p62_pool62Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0197 : BasePool := (.leaf ⟨((5261, 8260, -2048), (7748,
    -5645, -2864),
    (-3520, -80, -9365)), 4, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0198 : BasePool := (.leaf ⟨((713, -1334, -9890), (-9430,
    -3335, -230),
    (-3266, 9338, -1495)), 4, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0199 : BasePool := (.node gPool8p62_pool62Part0197
    gPool8p62_pool62Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0200 : BasePool := (.leaf ⟨((8855, -2530, 3910), (-4462,
    -7015,
    5566), (1334, -6670, -7337)), 2, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0201 : BasePool := (.leaf ⟨((8441, 4738, 2530), (-4462,
    8809, -1610),
    (-2990, 230, 9545)), 4, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0202 : BasePool := (.node gPool8p62_pool62Part0200
    gPool8p62_pool62Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0203 : BasePool := (.node gPool8p62_pool62Part0199
    gPool8p62_pool62Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0204 : BasePool := (.node gPool8p62_pool62Part0196
    gPool8p62_pool62Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0205 : BasePool := (.leaf ⟨((4045, 8980, 1760),
    (-1420, -1285, 9820), (9040, -4220, 755)), 2, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0206 : BasePool := (.leaf ⟨((-4085, 5720, 7120), (7720,
    -2005, 6040), (4880, 7960, -3595)), 3, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0207 : BasePool := (.node gPool8p62_pool62Part0205
    gPool8p62_pool62Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0208 : BasePool := (.leaf ⟨((4595, 2960, -8380),
    (4640, -8845, -580), (-7580, -3620, -5435)), 1, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0209 : BasePool := (.leaf ⟨((8315, -2780, 4820),
    (-5380, -1805, 8240), (-1420, -9440, -2995)), 3, 0, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0210 : BasePool := (.node gPool8p62_pool62Part0208
    gPool8p62_pool62Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0211 : BasePool := (.node gPool8p62_pool62Part0207
    gPool8p62_pool62Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0212 : BasePool := (.leaf ⟨((-8005,
    1100, 5900), (-5900, -3245, -7400), (1100, -9400, 3245)), 1, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0213 : BasePool := (.leaf ⟨((3445,
    -2080, 9160), (-8480, -4885, 2080), (4040, -8480, -3445)), 3, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0214 : BasePool := (.node gPool8p62_pool62Part0212
    gPool8p62_pool62Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0215 : BasePool := (.leaf ⟨((-8275, -200, -5620), (-1880,
    -9325, 3100), (-5300, 3620, 7675)), 3, 0, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0216 : BasePool := (.leaf ⟨((-7085, -1420, -6920),
    (-5620,
    -4805, 6740), (-4280, 8660, 2605)), 3, 0, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0217 : BasePool := (.node gPool8p62_pool62Part0215
    gPool8p62_pool62Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0218 : BasePool := (.node gPool8p62_pool62Part0214
    gPool8p62_pool62Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0219 : BasePool := (.node gPool8p62_pool62Part0211
    gPool8p62_pool62Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0220 : BasePool := (.node gPool8p62_pool62Part0204
    gPool8p62_pool62Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0221 : BasePool := (.leaf ⟨((-9, -6090, 7938), (-9870,
    1305,
    990), (-1638, -7830, -6009)),
    0, 2, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0222 : BasePool := (.leaf ⟨((1929, -4950, 8478), (8910,
    -2745, -3630), (4122, 8250, 3879)), 0, 3,
    3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0223 : BasePool := (.node gPool8p62_pool62Part0221
    gPool8p62_pool62Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0224 : BasePool := (.leaf ⟨((-903, -1530, -9846), (-9954,
    585, 822), (450, 9870, -1575)), 0, 3,
    5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0225 : BasePool := (.leaf ⟨((-8679, -4950, 522), (990,
    -2745, -9570), (4878, -8250, 2871)), 0, 3, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0226 : BasePool := (.node gPool8p62_pool62Part0224
    gPool8p62_pool62Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0227 : BasePool := (.node gPool8p62_pool62Part0223
    gPool8p62_pool62Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0228 : BasePool := (.leaf ⟨((-7113, 2610, 6534), (6966,
    1305, 7062), (990, 9570, -2745)), 0,
    3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0229 : BasePool := (.leaf ⟨((4617, -8406, -2850), (-7470,
    -5415, 3870), (-4794, 342, -8775)), 0, 4, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0230 : BasePool := (.node gPool8p62_pool62Part0228
    gPool8p62_pool62Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0231 : BasePool := (.leaf ⟨((8841, 3762, 2790), (-4662,
    7641, 4470), (-450, -5250, 8505)), 0, 4, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0232 : BasePool := (.leaf ⟨((-5165, 4180, 7480), (4180,
    -6395, 6460), (7480, 6460, 1555)), 1, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0233 : BasePool := (.node gPool8p62_pool62Part0231
    gPool8p62_pool62Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0234 : BasePool := (.node gPool8p62_pool62Part0230
    gPool8p62_pool62Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0235 : BasePool := (.node gPool8p62_pool62Part0227
    gPool8p62_pool62Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0236 : BasePool := (.leaf ⟨((8435, 80, 5380), (-4480,
    5645,
    6940), (-2980, -8260, 4795)), 2,
    0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0237 : BasePool := (.leaf ⟨((-8845, -2780, -3760), (580,
    -8635, 5020), (-4640, 4220, 7795)), 3, 0, 4,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0238 : BasePool := (.node gPool8p62_pool62Part0236
    gPool8p62_pool62Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0239 : BasePool := (.leaf ⟨((-8793, 4470, -1674), (-2526,
    -7335, -6318), (-4050, -5130, 7575)), 0,
    2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0240 : BasePool := (.leaf ⟨((7335, 1530, 6630), (5202,
    -7545, -4014), (4386, 6390, -6327)), 0, 2, 21,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0241 : BasePool := (.node gPool8p62_pool62Part0239
    gPool8p62_pool62Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0242 : BasePool := (.node gPool8p62_pool62Part0238
    gPool8p62_pool62Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0243 : BasePool := (.leaf ⟨((-441, 9270, 3738), (-4050,
    3255, -8550), (-9138, -1890, 3609)),
    0, 3, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0244 : BasePool := (.leaf ⟨((-5415, 4770, -6930), (-1386,
    7623, 6330), (8298, 4386, -3465)), 0, 4,
    20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0245 : BasePool := (.node gPool8p62_pool62Part0243
    gPool8p62_pool62Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0246 : BasePool := (.leaf ⟨((2295, -3930, 8910), (5790,
    7911, 1998), (-7830, 4698, 4089)), 0, 5,
    13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0247 : BasePool := (.leaf ⟨((-4455, 1602, -8814), (8730,
    2985, -3870), (2010, -9414, -2727)), 0, 5, 14,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0248 : BasePool := (.node gPool8p62_pool62Part0246
    gPool8p62_pool62Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0249 : BasePool := (.node gPool8p62_pool62Part0245
    gPool8p62_pool62Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0250 : BasePool := (.node gPool8p62_pool62Part0242
    gPool8p62_pool62Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0251 : BasePool := (.node gPool8p62_pool62Part0235
    gPool8p62_pool62Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0252 : BasePool := (.node gPool8p62_pool62Part0220
    gPool8p62_pool62Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0253 : BasePool := (.node gPool8p62_pool62Part0189
    gPool8p62_pool62Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0254 : BasePool := (.node gPool8p62_pool62Part0126
    gPool8p62_pool62Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0255 : BasePool := (.leaf ⟨((-7545, 4194, -5058),
    (90, 7767, 6306), (6570, 4710, -5895)), 0, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0256 : BasePool := (.leaf ⟨((-2295, 4770, 8490), (-2790,
    -8679, 4122), (9330, -1422, 3321)), 0, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0257 : BasePool := (.node gPool8p62_pool62Part0255
    gPool8p62_pool62Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0258 : BasePool := (.leaf ⟨((755, -1060, 9920), (9860,
    1595, -580), (-1520, 9820, 1165)), 1, 0, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0259 : BasePool := (.leaf ⟨((-5075, -8620, 200), (-2900,
    1925,
    9380), (-8120, 4700, -3475)), 4, 0, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0260 : BasePool := (.node gPool8p62_pool62Part0258
    gPool8p62_pool62Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0261 : BasePool := (.node gPool8p62_pool62Part0257
    gPool8p62_pool62Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0262 : BasePool := (.leaf ⟨((-873, 1386, 9870),
    (1890, -9705, 1530), (9786, 1998, 585)), 0, 1, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0263 : BasePool := (.leaf ⟨((2871, 6978, 6570), (9222,
    -3879, 90), (2610, 6030, -7545)), 0, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0264 : BasePool := (.node gPool8p62_pool62Part0262
    gPool8p62_pool62Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0265 : BasePool := (.leaf ⟨((-2871, -9222, -2610),
    (-6978, 3879, -6030), (6570, 90, -7545)), 0, 4, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0266 : BasePool := (.leaf ⟨((629, 6560, -7528), (8128,
    4045, 4204), (5800, -6380, -5075)), 1, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0267 : BasePool := (.node gPool8p62_pool62Part0265
    gPool8p62_pool62Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0268 : BasePool := (.node gPool8p62_pool62Part0264
    gPool8p62_pool62Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0269 : BasePool := (.node gPool8p62_pool62Part0261
    gPool8p62_pool62Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0270 : BasePool := (.leaf ⟨((-4843,
    1760, 8576), (4640, -7795, 4220), (7424, 6020, 2957)), 1, 2, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0271 : BasePool := (.leaf ⟨((2885, -4180,
    -8620), (7676, 6395, -532), (5732, -6460, 5051)), 1, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0272 : BasePool := (.node gPool8p62_pool62Part0270
    gPool8p62_pool62Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0273 : BasePool := (.leaf ⟨((-2797,
    -1960, 9404), (7160, -6955, 680), (6404, 6920, 3347)), 1, 2, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0274 : BasePool := (.leaf ⟨((9611, 1880,
    2048), (-2152, 365, 9764), (1760, -9820, 755)), 1, 2, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0275 : BasePool := (.node gPool8p62_pool62Part0273
    gPool8p62_pool62Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0276 : BasePool := (.node gPool8p62_pool62Part0272
    gPool8p62_pool62Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0277 : BasePool := (.leaf ⟨((571,
    9820, 1828), (-2828, 1915, -9404), (-9580, 20, 2885)), 1, 2, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0278 : BasePool := (.leaf ⟨((-8051, -4700,
    -3632), (5468, -3475, -7624), (2320, -8120, 5365)), 1, 3, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0279 : BasePool := (.node gPool8p62_pool62Part0277
    gPool8p62_pool62Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0280 : BasePool := (.leaf ⟨((5645,
    -580, 8240), (-2236, -9715, 848), (7952, -2320, -5611)), 1, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0281 : BasePool := (.leaf ⟨((-5491, -8260,
    -1312), (5188, -4595, 7216), (-6560, 3280, 6805)), 1, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0282 : BasePool := (.node gPool8p62_pool62Part0280
    gPool8p62_pool62Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0283 : BasePool := (.node gPool8p62_pool62Part0279
    gPool8p62_pool62Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0284 : BasePool := (.node gPool8p62_pool62Part0276
    gPool8p62_pool62Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0285 : BasePool := (.node gPool8p62_pool62Part0269
    gPool8p62_pool62Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0286 : BasePool := (.leaf ⟨((4309, 8680, 2488), (6712,
    -1235, -7316), (-6040, 4820, -6355)), 1, 3, 13,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0287 : BasePool := (.leaf ⟨((-5387, -8240, -1784), (6800,
    -2995, -6700), (4984, -4820, 7213)), 1, 3, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0288 : BasePool := (.node gPool8p62_pool62Part0286
    gPool8p62_pool62Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0289 : BasePool := (.leaf ⟨((-5387, 4360, 7216), (-6920,
    2605, -6740), (-4816, -8620, 1613)), 1, 3,
    19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0290 : BasePool := (.leaf ⟨((3947, 1280, 9104), (6080,
    -7795, -1540), (6896, 6140, -3853)), 1, 3, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0291 : BasePool := (.node gPool8p62_pool62Part0289
    gPool8p62_pool62Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0292 : BasePool := (.node gPool8p62_pool62Part0288
    gPool8p62_pool62Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0293 : BasePool := (.leaf ⟨((-7493, 1420, -6476), (4700,
    -5755, -6700), (-4676, -8060,
    3643)), 1, 3, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0294 : BasePool := (.leaf ⟨((2059, -1712, 9640), (2320,
    -9485, -2180), (9512, 2684,
    -1555)), 1, 4, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0295 : BasePool := (.node gPool8p62_pool62Part0293
    gPool8p62_pool62Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0296 : BasePool := (.leaf ⟨((-1421, -5372, 8320), (-9860,
    1555, -680), (-928,
    -8296, -5515)), 1, 4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0297 : BasePool := (.leaf ⟨((-7885, 980, 6080), (-5972,
    -3629, -7160), (1504,
    -9272, 3445)), 1, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0298 : BasePool := (.node gPool8p62_pool62Part0296
    gPool8p62_pool62Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0299 : BasePool := (.node gPool8p62_pool62Part0295
    gPool8p62_pool62Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0300 : BasePool := (.node gPool8p62_pool62Part0292
    gPool8p62_pool62Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0301 : BasePool := (.leaf ⟨((4907, 824, -8680), (3176,
    9107,
    2660), (8120, -4060, 4205)), 1, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0302 : BasePool := (.leaf ⟨((5771, -928, 8120), (-8000,
    -2675, 5380),
    (1672, -9596, -2285)), 1, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0303 : BasePool := (.node gPool8p62_pool62Part0301
    gPool8p62_pool62Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0304 : BasePool := (.leaf ⟨((-5779, 2072, -7900), (-7960,
    -3595,
    4880), (-1828, 9104, 3725)), 1, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0305 : BasePool := (.leaf ⟨((1019, 8708, 4820), (-8980,
    -1285, 4220),
    (4292, -4756, 7685)), 1, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0306 : BasePool := (.node gPool8p62_pool62Part0304
    gPool8p62_pool62Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0307 : BasePool := (.node gPool8p62_pool62Part0303
    gPool8p62_pool62Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0308 : BasePool := (.leaf ⟨((-2285, 568, 9724), (8680,
    4651,
    1768), (-4420, 8840, -1555)), 1, 5, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0309 : BasePool := (.leaf ⟨((7795, -224, 6268), (-1280,
    -9845, 1240),
    (6140, -1768, -7699)), 1, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0310 : BasePool := (.node gPool8p62_pool62Part0308
    gPool8p62_pool62Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0311 : BasePool := (.leaf ⟨((-7675, -6412, 284), (3100,
    -4091,
    -8588), (5620, -6500, 5125)), 1, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0312 : BasePool := (.leaf ⟨((955, 9892, 1156), (-9940,
    1019,
    -508),
    (-620, -1100, 9925)), 1, 5, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0313 : BasePool := (.node gPool8p62_pool62Part0311
    gPool8p62_pool62Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0314 : BasePool := (.node gPool8p62_pool62Part0310
    gPool8p62_pool62Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0315 : BasePool := (.node gPool8p62_pool62Part0307
    gPool8p62_pool62Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0316 : BasePool := (.node gPool8p62_pool62Part0300
    gPool8p62_pool62Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0317 : BasePool := (.node gPool8p62_pool62Part0285
    gPool8p62_pool62Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0318 : BasePool := (.leaf ⟨((-5995,
    -4480, -6640), (-8000, 3763, 4684), (400, 8116, -5837)), 1, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0319 : BasePool := (.leaf ⟨((7315, -4004,
    -5528), (-6820, -3955, -6160), (280, 8272, -5621)), 1, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0320 : BasePool := (.node gPool8p62_pool62Part0318
    gPool8p62_pool62Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0321 : BasePool := (.leaf ⟨((7795, 4144,
    4708), (-4880, 8725, 400), (-3940, -2608, 8819)), 1, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0322 : BasePool := (.leaf ⟨((6125, 824, 7868),
    (-7880, -245, 6160), (700, -9968, 499)), 1, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0323 : BasePool := (.node gPool8p62_pool62Part0321
    gPool8p62_pool62Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0324 : BasePool := (.node gPool8p62_pool62Part0320
    gPool8p62_pool62Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0325 : BasePool := (.leaf ⟨((1165, 7108,
    -6944), (580, 6931, 7192), (9920, -1240, 395)), 1, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0326 : BasePool := (.leaf ⟨((965, -4684, -8788),
    (-5380, -7675, 3500), (-8380, 4388, -3259)), 1, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0327 : BasePool := (.node gPool8p62_pool62Part0325
    gPool8p62_pool62Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0328 : BasePool := (.leaf ⟨((205, 1120, 9940),
    (1120, 9877, -1136), (-9940, 1136, 77)), 1, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0329 : BasePool := (.leaf ⟨((1613, -7216, -6740), (4816,
    -5387, 6920), (-8620, -4360, 2605)), 2, 1, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0330 : BasePool := (.node gPool8p62_pool62Part0328
    gPool8p62_pool62Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0331 : BasePool := (.node gPool8p62_pool62Part0327
    gPool8p62_pool62Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0332 : BasePool := (.node gPool8p62_pool62Part0324
    gPool8p62_pool62Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0333 : BasePool := (.leaf ⟨((-7675,
    3620, -5300), (-6356, -5435, 5492), (-892, 7580, 6469)), 2, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0334 : BasePool := (.leaf ⟨((-1453, 9800,
    1396), (-7720, -2005, 6040), (6196, -200, 7853)), 2, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0335 : BasePool := (.node gPool8p62_pool62Part0333
    gPool8p62_pool62Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0336 : BasePool := (.leaf ⟨((-725, -1880,
    9800), (9976, -365, 668), (232, 9820, 1901)), 2, 2, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0337 : BasePool := (.leaf ⟨((2605, -6920, 6740),
    (-9496, -3115, 472), (1772, -6520, -7379)), 2, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0338 : BasePool := (.node gPool8p62_pool62Part0336
    gPool8p62_pool62Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0339 : BasePool := (.node gPool8p62_pool62Part0335
    gPool8p62_pool62Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0340 : BasePool := (.leaf ⟨((757,
    -8840, -4624), (-8840, 1555, -4420), (4624, 4420, -7693)), 2, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0341 : BasePool := (.leaf ⟨((-9523,
    1100, -2864), (2380, -3245, -9160), (-1936, -9400, 2827)), 2, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0342 : BasePool := (.node gPool8p62_pool62Part0340
    gPool8p62_pool62Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0343 : BasePool := (.leaf ⟨((4973, -6040, -6236), (-8680,
    -3595, -3440), (-164, 7120, -7027)), 2, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0344 : BasePool := (.leaf ⟨((-1235, -4820, -8680), (7316,
    -6355, 2488), (-6712, -6040, 4309)), 2, 2, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0345 : BasePool := (.node gPool8p62_pool62Part0343
    gPool8p62_pool62Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0346 : BasePool := (.node gPool8p62_pool62Part0342
    gPool8p62_pool62Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0347 : BasePool := (.node gPool8p62_pool62Part0339
    gPool8p62_pool62Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0348 : BasePool := (.node gPool8p62_pool62Part0332
    gPool8p62_pool62Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0349 : BasePool := (.leaf ⟨((4235, -4480, -7880), (-9056,
    -1715, -3892), (392, 8780,
    -4781)), 2, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0350 : BasePool := (.leaf ⟨((-563, -4880, -8716), (-2320,
    8555, -4640), (9716, 1760,
    -1613)), 2, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0351 : BasePool := (.node gPool8p62_pool62Part0349
    gPool8p62_pool62Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0352 : BasePool := (.leaf ⟨((8845, 580, 4640), (-196,
    9965,
    -872), (-4672, 680,
    8821)), 2, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0353 : BasePool := (.leaf ⟨((4717, -4040, 7844), (7160,
    -3445, -6080), (5156, 8480, 1267)),
    2, 3, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0354 : BasePool := (.node gPool8p62_pool62Part0352
    gPool8p62_pool62Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0355 : BasePool := (.node gPool8p62_pool62Part0351
    gPool8p62_pool62Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0356 : BasePool := (.leaf ⟨((245, -7480, 6640), (9656,
    -1555, -2108), (2608, 6460,
    7181)), 2, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0357 : BasePool := (.leaf ⟨((8627, 3500, 3664), (4180,
    -9005, -1240), (2864, 2600,
    -9227)), 2, 3, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0358 : BasePool := (.node gPool8p62_pool62Part0356
    gPool8p62_pool62Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0359 : BasePool := (.leaf ⟨((-3853, 6140, -6896), (1540,
    7795, 6080), (9104,
    1280, -3947)), 2, 3, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0360 : BasePool := (.leaf ⟨((-517, -7540, 6556), (9820,
    -1595, -1060), (1844, 6380,
    7483)), 2, 3, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0361 : BasePool := (.node gPool8p62_pool62Part0359
    gPool8p62_pool62Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0362 : BasePool := (.node gPool8p62_pool62Part0358
    gPool8p62_pool62Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0363 : BasePool := (.node gPool8p62_pool62Part0355
    gPool8p62_pool62Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0364 : BasePool := (.leaf ⟨((1709, 5300, -8312), (-3212,
    8275,
    4616), (9320, 1880, 3115)), 2, 3, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0365 : BasePool := (.leaf ⟨((7693, -1724, -6160), (6076,
    -1043, 7880),
    (-2000, -9800, 245)), 2, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0366 : BasePool := (.node gPool8p62_pool62Part0364
    gPool8p62_pool62Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0367 : BasePool := (.leaf ⟨((-1229, -428, 9920), (8620,
    4915, 1280),
    (-4928, 8704, -235)), 2, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0368 : BasePool := (.leaf ⟨((2387, 8984, 3700), (2216,
    -4213, 8800), (9460,
    -1280, -2995)), 2, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0369 : BasePool := (.node gPool8p62_pool62Part0367
    gPool8p62_pool62Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0370 : BasePool := (.node gPool8p62_pool62Part0366
    gPool8p62_pool62Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0371 : BasePool := (.leaf ⟨((8645, -4060, 2980), (-4468,
    -3451,
    8260), (-2324, -8468, -4795)), 2, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0372 : BasePool := (.leaf ⟨((4309, 8488, 3080), (6280,
    -365,
    -7780),
    (-6488, 5284, -5485)), 2, 4, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0373 : BasePool := (.node gPool8p62_pool62Part0371
    gPool8p62_pool62Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0374 : BasePool := (.leaf ⟨((1555, 8380, 5240), (-2180,
    -4883,
    8456), (9640, -2456, 1067)), 2, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0375 : BasePool := (.leaf ⟨((7795, 6268, 224), (6140,
    -7699,
    1768),
    (1280, -1240, -9845)), 2, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0376 : BasePool := (.node gPool8p62_pool62Part0374
    gPool8p62_pool62Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0377 : BasePool := (.node gPool8p62_pool62Part0373
    gPool8p62_pool62Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0378 : BasePool := (.node gPool8p62_pool62Part0370
    gPool8p62_pool62Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0379 : BasePool := (.node gPool8p62_pool62Part0363
    gPool8p62_pool62Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0380 : BasePool := (.node gPool8p62_pool62Part0348
    gPool8p62_pool62Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0381 : BasePool := (.node gPool8p62_pool62Part0317
    gPool8p62_pool62Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0382 : BasePool := (.leaf ⟨((-4595, 7396, 4928), (7580,
    365,
    6520), (4640, 6728, -5771)), 2, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0383 : BasePool := (.leaf ⟨((2005,
    -2552, 9464), (7960, 6061, -52), (-5720, 7540, 3245)), 2, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0384 : BasePool := (.node gPool8p62_pool62Part0382
    gPool8p62_pool62Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0385 : BasePool := (.leaf ⟨((965,
    3476, -9332), (-4220, 8635, 2780), (9020, 3668, 2299)), 2, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0386 : BasePool := (.leaf ⟨((-955, -4564,
    -8852), (7580, 5435, -3620), (6460, -7052, 2939)), 2, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0387 : BasePool := (.node gPool8p62_pool62Part0385
    gPool8p62_pool62Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0388 : BasePool := (.node gPool8p62_pool62Part0384
    gPool8p62_pool62Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0389 : BasePool := (.leaf ⟨((-4805, -3788, 7916), (8540,
    59,
    5212), (-2020, 9260, 3205)), 2, 5, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0390 : BasePool := (.leaf ⟨((-3725,
    1828, 9104), (7900, 5779, 2072), (-4880, 7960, -3595)), 2, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0391 : BasePool := (.node gPool8p62_pool62Part0389
    gPool8p62_pool62Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0392 : BasePool := (.leaf ⟨((-1555,
    680, -9860), (-7480, 6443, 1624), (6460, 7624, -493)), 2, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0393 : BasePool := (.leaf ⟨((4165, -1724,
    -8932), (-2380, 9275, -2900), (8780, 3332, 3451)), 2, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0394 : BasePool := (.node gPool8p62_pool62Part0392
    gPool8p62_pool62Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0395 : BasePool := (.node gPool8p62_pool62Part0391
    gPool8p62_pool62Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0396 : BasePool := (.node gPool8p62_pool62Part0388
    gPool8p62_pool62Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0397 : BasePool := (.leaf ⟨((-2005, -9352, -2936), (6040,
    -3539, 7148), (-7720, -340, 6355)), 2, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0398 : BasePool := (.leaf ⟨((-2605, -1240, 9580), (-4280,
    -8747, -2296), (8660, -4696, 1747)), 2, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0399 : BasePool := (.node gPool8p62_pool62Part0397
    gPool8p62_pool62Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0400 : BasePool := (.leaf ⟨((-9595, -2716, -812), (-2380,
    9275, -2900), (1540, -2588, -9541)), 2, 6, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0401 : BasePool := (.leaf ⟨((-2765, -1136, 9548), (3920,
    -9205, 40), (8780, 3752, 2989)), 2, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0402 : BasePool := (.node gPool8p62_pool62Part0400
    gPool8p62_pool62Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0403 : BasePool := (.node gPool8p62_pool62Part0399
    gPool8p62_pool62Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0404 : BasePool := (.leaf ⟨((-4205, 1624, -8932), (8680,
    -2165, -4480), (-2660, -9632, -499)), 2,
    6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0405 : BasePool := (.leaf ⟨((1525, -8144, -5608), (-4880,
    -5555, 6740), (-8600, 1708, -4819)), 2, 6,
    24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0406 : BasePool := (.node gPool8p62_pool62Part0404
    gPool8p62_pool62Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0407 : BasePool := (.leaf ⟨((3733, 6944, 6160), (-6944,
    -2317, 6820), (6160, -6820, 3955)), 3,
    1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0408 : BasePool := (.leaf ⟨((-1477, 4564, 8780), (9436,
    3323, -140), (-2980, 8260, -4795)), 3, 1, 4,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0409 : BasePool := (.node gPool8p62_pool62Part0407
    gPool8p62_pool62Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0410 : BasePool := (.node gPool8p62_pool62Part0406
    gPool8p62_pool62Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0411 : BasePool := (.node gPool8p62_pool62Part0403
    gPool8p62_pool62Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0412 : BasePool := (.node gPool8p62_pool62Part0396
    gPool8p62_pool62Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0413 : BasePool := (.leaf ⟨((4421, -5972, -6700), (-2660,
    -8005, 5380),
    (-8572, -596, -5125)), 3, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0414 : BasePool := (.leaf ⟨((1669, 8492, 5020), (9860,
    -1595, -580), (308,
    5044, -8635)), 3, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0415 : BasePool := (.node gPool8p62_pool62Part0413
    gPool8p62_pool62Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0416 : BasePool := (.leaf ⟨((5459, -3788, -7480), (-1100,
    8525, -5120),
    (8312, 3616, 4235)), 3, 1, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0417 : BasePool := (.leaf ⟨((-2677, -6560, 7064), (-4480,
    -5645, -6940),
    (8536, -5020, -1427)), 3, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0418 : BasePool := (.node gPool8p62_pool62Part0416
    gPool8p62_pool62Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0419 : BasePool := (.node gPool8p62_pool62Part0415
    gPool8p62_pool62Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0420 : BasePool := (.leaf ⟨((-6035, -7480, -2780),
    (-3016,
    5365, -7888), (7388, -3920, -5491)), 3, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0421 : BasePool := (.leaf ⟨((-5299, -560, 8468), (3568,
    -9205,
    1624), (7700, 3880, 5075)), 3, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0422 : BasePool := (.node gPool8p62_pool62Part0420
    gPool8p62_pool62Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0423 : BasePool := (.leaf ⟨((8693, 3760, 3224), (-2320,
    8845,
    -4060), (-4376, 2780, 8557)), 3, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0424 : BasePool := (.leaf ⟨((629, -6560, -7528), (-8128,
    4045,
    -4204), (5800, 6380, -5075)), 3, 2, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0425 : BasePool := (.node gPool8p62_pool62Part0423
    gPool8p62_pool62Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0426 : BasePool := (.node gPool8p62_pool62Part0422
    gPool8p62_pool62Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0427 : BasePool := (.node gPool8p62_pool62Part0419
    gPool8p62_pool62Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0428 : BasePool := (.leaf ⟨((1397, 4360,
    -8896), (-7480, 6355, 1940), (6496, 6380, 4147)), 3, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0429 : BasePool := (.leaf ⟨((-3667, 3160, 8756),
    (6520, -5845, 4840), (6644, 7480, 83)), 3, 3, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0430 : BasePool := (.node gPool8p62_pool62Part0428
    gPool8p62_pool62Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0431 : BasePool := (.leaf ⟨((-9395, 20, -3440),
    (-1516, -9005, 4088), (-3088, 4360, 8459)), 3, 3, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0432 : BasePool := (.leaf ⟨((1067, -2456, -9640),
    (-8456, 4883, -2180), (5240, 8380, -1555)), 3, 4, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0433 : BasePool := (.node gPool8p62_pool62Part0431
    gPool8p62_pool62Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0434 : BasePool := (.node gPool8p62_pool62Part0430
    gPool8p62_pool62Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0435 : BasePool := (.leaf ⟨((469, 3608,
    -9320), (-200, -9325, -3620), (-9992, 356, -365)), 3, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0436 : BasePool := (.leaf ⟨((-3853, 7504,
    -5380), (496, -5653, -8240), (-9220, -3440, 1805)), 3, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0437 : BasePool := (.node gPool8p62_pool62Part0435
    gPool8p62_pool62Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0438 : BasePool := (.leaf ⟨((83, -6644,
    -7480), (-8756, -3667, 3160), (-4840, 6520, -5845)), 3, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0439 : BasePool := (.leaf ⟨((6451, 4532,
    6160), (1100, -8525, 5120), (7568, -2624, -5995)), 3, 4, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0440 : BasePool := (.node gPool8p62_pool62Part0438
    gPool8p62_pool62Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0441 : BasePool := (.node gPool8p62_pool62Part0437
    gPool8p62_pool62Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0442 : BasePool := (.node gPool8p62_pool62Part0434
    gPool8p62_pool62Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0443 : BasePool := (.node gPool8p62_pool62Part0427
    gPool8p62_pool62Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0444 : BasePool := (.node gPool8p62_pool62Part0412
    gPool8p62_pool62Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0445 : BasePool := (.leaf ⟨((7085, 5620, 4280), (6388,
    -2509, -7280), (-3016, 7888, -5365)), 3, 4,
    23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0446 : BasePool := (.leaf ⟨((-3115, -9368, -1624), (5320,
    -301, -8468), (7880, -3500, 5075)), 3, 5, 2,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0447 : BasePool := (.node gPool8p62_pool62Part0445
    gPool8p62_pool62Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0448 : BasePool := (.leaf ⟨((-2765, -8848, -3764),
    (-3920,
    -2539, 8848), (-8780, 3920, -2765)), 3, 5,
    3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0449 : BasePool := (.leaf ⟨((-1555, 9220, 3560), (-9020,
    -2797, 3304), (4040, -2696, 8747)), 3, 5, 8,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0450 : BasePool := (.node gPool8p62_pool62Part0448
    gPool8p62_pool62Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0451 : BasePool := (.node gPool8p62_pool62Part0447
    gPool8p62_pool62Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0452 : BasePool := (.leaf ⟨((1165, -3676, 9232), (9380,
    3475, 200), (-3280, 8632, 3851)), 3,
    5, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0453 : BasePool := (.leaf ⟨((6125, -824, 7868), (7880,
    -245,
    -6160), (700, 9968, 499)), 3, 5, 21,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0454 : BasePool := (.node gPool8p62_pool62Part0452
    gPool8p62_pool62Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0455 : BasePool := (.leaf ⟨((2605, -2104, -9428), (-9320,
    -3115, -1880), (-2540, 9272, -2771)), 3,
    6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0456 : BasePool := (.leaf ⟨((4915, 6128, 6196), (4880,
    -7829, 3872), (7220, 1120, -6835)), 3, 6, 8,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0457 : BasePool := (.node gPool8p62_pool62Part0455
    gPool8p62_pool62Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0458 : BasePool := (.node gPool8p62_pool62Part0454
    gPool8p62_pool62Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0459 : BasePool := (.node gPool8p62_pool62Part0451
    gPool8p62_pool62Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0460 : BasePool := (.leaf ⟨((-1555, 6460, -7480), (9860,
    493, -1624), (-680, -7624,
    -6443)), 3, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0461 : BasePool := (.leaf ⟨((8525, 2764, 4448), (3380,
    -9395, -640), (4000, 2048, -8939)),
    3, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0462 : BasePool := (.node gPool8p62_pool62Part0460
    gPool8p62_pool62Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0463 : BasePool := (.leaf ⟨((-9485, -352, -3164), (1120,
    8939, -4352), (2980, -4480,
    -8435)), 3, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0464 : BasePool := (.leaf ⟨((-725, -3016, -9512), (-9880,
    1555, 260), (1400, 9412,
    -3091)), 3, 6, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0465 : BasePool := (.node gPool8p62_pool62Part0463
    gPool8p62_pool62Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0466 : BasePool := (.node gPool8p62_pool62Part0462
    gPool8p62_pool62Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0467 : BasePool := (.leaf ⟨((8075, 5800, 1120), (-5608,
    6931, 4540),
    (1856, -4292, 8845)), 4, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0468 : BasePool := (.leaf ⟨((4795, -6940, -5380), (-2572,
    -6971, 6700),
    (-8396, -1828, -5125)), 4, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0469 : BasePool := (.node gPool8p62_pool62Part0467
    gPool8p62_pool62Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0470 : BasePool := (.leaf ⟨((9677, 1036, 2320), (-2036,
    8627,
    4640), (-1520, -4960, 8555)), 4, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0471 : BasePool := (.leaf ⟨((5845, -4840, -6520), (5128,
    8429,
    -1660), (6296, -2372, 7405)), 4, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0472 : BasePool := (.node gPool8p62_pool62Part0470
    gPool8p62_pool62Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0473 : BasePool := (.node gPool8p62_pool62Part0469
    gPool8p62_pool62Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0474 : BasePool := (.node gPool8p62_pool62Part0466
    gPool8p62_pool62Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0475 : BasePool := (.node gPool8p62_pool62Part0459
    gPool8p62_pool62Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0476 : BasePool := (.leaf ⟨((-2957,
    7424, 6020), (-8576, -4843, 1760), (4220, -4640, 7795)), 4, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0477 : BasePool := (.leaf ⟨((-325, -6380,
    -7700), (-484, -7685, 6388), (-9988, 580, -59)), 4, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0478 : BasePool := (.node gPool8p62_pool62Part0476
    gPool8p62_pool62Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0479 : BasePool := (.leaf ⟨((9365, -80,
    3520), (-2864, 5645, 7748), (-2048, -8260, 5261)), 4, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0480 : BasePool := (.leaf ⟨((-7979, -5800,
    -1672), (-1928, 5075, -8404), (5720, -6380, -5165)), 4, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0481 : BasePool := (.node gPool8p62_pool62Part0479
    gPool8p62_pool62Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0482 : BasePool := (.node gPool8p62_pool62Part0478
    gPool8p62_pool62Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0483 : BasePool := (.leaf ⟨((5837, 7120, 3916), (-7120,
    6805, -1760), (-3916, -1760, 9037)), 4, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0484 : BasePool := (.leaf ⟨((-9005, -4180, -1240), (3476,
    -5165, -7832), (2632, -7480, 6101)), 4, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0485 : BasePool := (.node gPool8p62_pool62Part0483
    gPool8p62_pool62Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0486 : BasePool := (.leaf ⟨((8275, 1880, 5300), (4616,
    3115,
    -8312), (-3212, 9320, 1709)), 4, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0487 : BasePool := (.leaf ⟨((8389, 4220, 3452), (2548,
    -8635, 4364), (4820, -2780, -8315)), 4, 2, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0488 : BasePool := (.node gPool8p62_pool62Part0486
    gPool8p62_pool62Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0489 : BasePool := (.node gPool8p62_pool62Part0485
    gPool8p62_pool62Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0490 : BasePool := (.node gPool8p62_pool62Part0482
    gPool8p62_pool62Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0491 : BasePool := (.leaf ⟨((3115, -8680, -3880), (7096,
    -595, 7028), (-6328, -4940, 5971)), 4, 2,
    20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0492 : BasePool := (.leaf ⟨((8243, -1280, 5524), (-4480,
    -7445, 4960), (3476, -6560, -6707)), 4, 2, 20,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0493 : BasePool := (.node gPool8p62_pool62Part0491
    gPool8p62_pool62Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0494 : BasePool := (.leaf ⟨((1267, -4060, 9056), (-8540,
    4205, 3080), (-5056, -8120, -2933)), 4, 2,
    21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0495 : BasePool := (.leaf ⟨((8435, 2980, 4480), (-3164,
    9485, -352), (-4352, -1120, 8939)), 4, 2, 21,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0496 : BasePool := (.node gPool8p62_pool62Part0494
    gPool8p62_pool62Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0497 : BasePool := (.node gPool8p62_pool62Part0493
    gPool8p62_pool62Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0498 : BasePool := (.leaf ⟨((9541, -1540, 2588), (812,
    9595,
    2716), (-2900, -2380, 9275)),
    4, 2, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0499 : BasePool := (.leaf ⟨((-4883, -8680, 956), (-1240,
    -395, -9920), (8644, -4960, -883)), 4, 2,
    22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0500 : BasePool := (.node gPool8p62_pool62Part0498
    gPool8p62_pool62Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0501 : BasePool := (.leaf ⟨((3917, -8000, -4556), (-4960,
    -6005, 6280), (-7756, -200, -6317)), 4,
    3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0502 : BasePool := (.leaf ⟨((3725, 8380, 4000), (-8644,
    1555, 4792), (3392, -5240, 7819)), 4, 3, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0503 : BasePool := (.node gPool8p62_pool62Part0501
    gPool8p62_pool62Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0504 : BasePool := (.node gPool8p62_pool62Part0500
    gPool8p62_pool62Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0505 : BasePool := (.node gPool8p62_pool62Part0497
    gPool8p62_pool62Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0506 : BasePool := (.node gPool8p62_pool62Part0490
    gPool8p62_pool62Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0507 : BasePool := (.node gPool8p62_pool62Part0475
    gPool8p62_pool62Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0508 : BasePool := (.node gPool8p62_pool62Part0444
    gPool8p62_pool62Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0509 : BasePool := (.node gPool8p62_pool62Part0381
    gPool8p62_pool62Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p62_pool62Part0510 : BasePool := (.node gPool8p62_pool62Part0254
    gPool8p62_pool62Part0509)

/-- Generated certificate root. -/
noncomputable def pool62 : BasePool := gPool8p62_pool62Part0510

theorem pool62_ok : poolValid 23 29 dirs23 dirs29 pool62 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
