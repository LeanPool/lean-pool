/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p97 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool97` for the quad geo pool8p97 case. -/
noncomputable abbrev gPool8p97_pool97_part_0000 : BasePool := (.leaf ⟨((365, -1880, 9820), (2152,
    9611, 1760), (-9764, 2048, 755)), 4, 1, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0001 : BasePool := (.leaf ⟨((-8389, 2548, -4820), (4220,
    8635,
    -2780), (3452, -4364, -8315)), 4, 1, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0002 : BasePool := (.node gPool8p97_pool97_part_0000
    gPool8p97_pool97_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0003 : BasePool := (.leaf ⟨((-3115, -1880, -9320),
    (-4616,
    -8275, 3212), (-8312, 5300, 1709)), 4, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0004 : BasePool := (.leaf ⟨((-6395, -4180, -6460), (7676,
    -2885, -5732), (532, -8620, 5051)), 4, 2, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0005 : BasePool := (.node gPool8p97_pool97_part_0003
    gPool8p97_pool97_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0006 : BasePool := (.node gPool8p97_pool97_part_0002
    gPool8p97_pool97_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0007 : BasePool := (.leaf ⟨((-9491, 188,
    -3160), (580, -9715, -2320), (-3112, -2384, 9205)), 4, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0008 : BasePool := (.leaf ⟨((-6349, 7732,
    -80), (-7220, -5965, -3520), (-2768, -2176, 9365)), 4, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0009 : BasePool := (.node gPool8p97_pool97_part_0007
    gPool8p97_pool97_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0010 : BasePool := (.leaf ⟨((1723,
    836, -9820), (9836, -773, 1660), (-620, -9940, -955)), 4, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0011 : BasePool := (.leaf ⟨((5845, -6472,
    4904), (-3160, -7379, -5972), (7480, 1940, -6355)), 4, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0012 : BasePool := (.node gPool8p97_pool97_part_0010
    gPool8p97_pool97_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0013 : BasePool := (.node gPool8p97_pool97_part_0009
    gPool8p97_pool97_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0014 : BasePool := (.node gPool8p97_pool97_part_0006
    gPool8p97_pool97_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0015 : BasePool := (.leaf ⟨((-1595, 6740, 7220), (580,
    -7237, 6884), (9860, 1516, 763)), 4, 5, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0016 : BasePool := (.leaf ⟨((2005, -200, -9800), (5720,
    8147, 1004), (7960, -5804, 1747)), 1, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0017 : BasePool := (.node gPool8p97_pool97_part_0015
    gPool8p97_pool97_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0018 : BasePool := (.leaf ⟨((2699, -3520, 8968), (8032,
    5965, -76), (-5320, 7220, 4435)), 2, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0019 : BasePool := (.leaf ⟨((-5587,
    -8084, -1880), (8084, -4787, -3440), (1880, -3440, 9205)), 4, 4, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0020 : BasePool := (.node gPool8p97_pool97_part_0018
    gPool8p97_pool97_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0021 : BasePool := (.node gPool8p97_pool97_part_0017
    gPool8p97_pool97_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0022 : BasePool := (.leaf ⟨((-7181, 6940, 608), (4892,
    5645,
    -6656), (-4960, -4480, -7445)), 2, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0023 : BasePool := (.leaf ⟨((-903, -9954, -450), (-1530,
    585, -9870), (9846, -822, -1575)), 0, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0024 : BasePool := (.node gPool8p97_pool97_part_0022
    gPool8p97_pool97_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0025 : BasePool := (.leaf ⟨((-2677, 7064, 6560), (-8536,
    1427, -5020), (-4480, -6940, 5645)), 1, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0026 : BasePool := (.leaf ⟨((-9107, -3176, -2660), (-824,
    -4907, 8680), (-4060, 8120, 4205)), 1, 1, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0027 : BasePool := (.node gPool8p97_pool97_part_0025
    gPool8p97_pool97_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0028 : BasePool := (.node gPool8p97_pool97_part_0024
    gPool8p97_pool97_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0029 : BasePool := (.node gPool8p97_pool97_part_0021
    gPool8p97_pool97_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0030 : BasePool := (.node gPool8p97_pool97_part_0014
    gPool8p97_pool97_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0031 : BasePool := (.leaf ⟨((-6853, 7004, -2020), (1004,
    3653, 9260), (7220, 6140,
    -3205)), 1, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0032 : BasePool := (.leaf ⟨((-4805, -3788, -7916), (8540,
    59, -5212), (2020, -9260,
    3205)), 1, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0033 : BasePool := (.node gPool8p97_pool97_part_0031
    gPool8p97_pool97_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0034 : BasePool := (.leaf ⟨((8557, -2780, 4376), (-4060,
    -8845, 2320), (3224,
    -3760, -8693)), 2, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0035 : BasePool := (.leaf ⟨((7501, -5300, 3968), (-3532,
    -8275, -4376), (5600,
    1880, -8075)), 2, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0036 : BasePool := (.node gPool8p97_pool97_part_0034
    gPool8p97_pool97_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0037 : BasePool := (.node gPool8p97_pool97_part_0033
    gPool8p97_pool97_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0038 : BasePool := (.leaf ⟨((1805, -640, 9820), (-5312,
    8341, 1520),
    (-8284, -5488, 1165)), 2, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0039 : BasePool := (.leaf ⟨((-3973, -3164, -8620), (9164,
    -773, -3940), (580,
    -9460, 3205)), 3, 1, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0040 : BasePool := (.node gPool8p97_pool97_part_0038
    gPool8p97_pool97_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0041 : BasePool := (.leaf ⟨((245, -7880, -6160), (9800,
    -1043, 1724),
    (-2000, -6076, 7693)), 3, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0042 : BasePool := (.leaf ⟨((-685, -5720, -8180), (-7064,
    -5515, 4448),
    (-7052, 6080, -3661)), 4, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0043 : BasePool := (.node gPool8p97_pool97_part_0041
    gPool8p97_pool97_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0044 : BasePool := (.node gPool8p97_pool97_part_0040
    gPool8p97_pool97_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0045 : BasePool := (.node gPool8p97_pool97_part_0037
    gPool8p97_pool97_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0046 : BasePool := (.leaf ⟨((6643, -3280, -6724),
    (-3280, 6805, -6560), (6724, 6560, 3443)), 4, 3, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0047 : BasePool := (.leaf ⟨((-6635, -7088, -2416),
    (-4880, 6541, -5788), (5680, -2660, -7795)), 2, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0048 : BasePool := (.node gPool8p97_pool97_part_0046
    gPool8p97_pool97_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0049 : BasePool := (.leaf ⟨((4019, -2992,
    8660), (9040, -245, -4280), (1492, 9544, 2605)), 1, 4, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0050 : BasePool := (.leaf ⟨((7571, -1828, 6280),
    (-4060, -8845, 2320), (5128, -4304, -7435)), 2, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0051 : BasePool := (.node gPool8p97_pool97_part_0049
    gPool8p97_pool97_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0052 : BasePool := (.node gPool8p97_pool97_part_0048
    gPool8p97_pool97_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0053 : BasePool := (.leaf ⟨((-1805,
    3440, 9220), (8240, 5653, -496), (-5380, 7504, -3853)), 3, 5, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0054 : BasePool := (.leaf ⟨((3539, -7148,
    6040), (-340, 6355, 7720), (-9352, -2936, 2005)), 4, 1, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0055 : BasePool := (.node gPool8p97_pool97_part_0053
    gPool8p97_pool97_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0056 : BasePool := (.leaf ⟨((-5261,
    -7748, 3520), (8260, -5645, -80), (2048, 2864, 9365)), 1, 1, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0057 : BasePool := (.leaf ⟨((-1229, -4928,
    8620), (-9920, 235, -1280), (428, -8704, -4915)), 1, 4, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0058 : BasePool := (.node gPool8p97_pool97_part_0056
    gPool8p97_pool97_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0059 : BasePool := (.node gPool8p97_pool97_part_0055
    gPool8p97_pool97_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0060 : BasePool := (.node gPool8p97_pool97_part_0052
    gPool8p97_pool97_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0061 : BasePool := (.node gPool8p97_pool97_part_0045
    gPool8p97_pool97_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0062 : BasePool := (.node gPool8p97_pool97_part_0030
    gPool8p97_pool97_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0063 : BasePool := (.leaf ⟨((1555, -6460, 7480), (2108,
    -7181, -6640), (9656, 2608, 245)), 3, 1, 8,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0064 : BasePool := (.leaf ⟨((-6989, -3248, -6380), (7120,
    -4085, -5720), (-748, -8536, 5165)), 1, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0065 : BasePool := (.node gPool8p97_pool97_part_0063
    gPool8p97_pool97_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0066 : BasePool := (.leaf ⟨((585, 9954, 822), (1530,
    -903,
    9846), (9870, -450, -1575)), 0, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0067 : BasePool := (.leaf ⟨((-1527, 9486, 2790), (2790,
    -2295, 9330), (9486, 2202, -2295)), 0, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0068 : BasePool := (.node gPool8p97_pool97_part_0066
    gPool8p97_pool97_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0069 : BasePool := (.node gPool8p97_pool97_part_0065
    gPool8p97_pool97_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0070 : BasePool := (.leaf ⟨((-5573, 7036, 4420), (-8236,
    -3973, -4060), (-1100, -5900, 8005)), 1,
    1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0071 : BasePool := (.leaf ⟨((-1267, 8480, 5156), (-6080,
    3445, -7160), (-7844, -4040, 4717)), 1, 3,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0072 : BasePool := (.node gPool8p97_pool97_part_0070
    gPool8p97_pool97_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0073 : BasePool := (.leaf ⟨((-725, -8744, -4808), (8120,
    2285, -5380), (5800, -4292, 6931)), 1,
    6, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0074 : BasePool := (.leaf ⟨((1939, -548, 9800), (2980,
    -9485, -1120), (9352, 3136, -1675)), 2, 1, 21,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0075 : BasePool := (.node gPool8p97_pool97_part_0073
    gPool8p97_pool97_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0076 : BasePool := (.node gPool8p97_pool97_part_0072
    gPool8p97_pool97_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0077 : BasePool := (.node gPool8p97_pool97_part_0069
    gPool8p97_pool97_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0078 : BasePool := (.leaf ⟨((-1141, 9440, 3112), (1088,
    -2995, 9484), (9880, 1420,
    -685)), 2, 2, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0079 : BasePool := (.leaf ⟨((-3091, 1400, 9412), (9512,
    725,
    3016), (-260, 9880, -1555)),
    2, 2, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0080 : BasePool := (.node gPool8p97_pool97_part_0078
    gPool8p97_pool97_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0081 : BasePool := (.leaf ⟨((2989, 40, 9548), (-3752,
    9205,
    1136), (-8780, -3920, 2765)),
    2, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0082 : BasePool := (.leaf ⟨((-7685, 580, 6380), (-172,
    -9979, 700), (6404, 428, 7675)), 2, 4, 6,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0083 : BasePool := (.node gPool8p97_pool97_part_0081
    gPool8p97_pool97_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0084 : BasePool := (.node gPool8p97_pool97_part_0080
    gPool8p97_pool97_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0085 : BasePool := (.leaf ⟨((-6805, -4640, -5680),
    (-6752,
    6989, 2380), (2864, 5452,
    -7885)), 3, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0086 : BasePool := (.leaf ⟨((7301, 4468, 5180), (-6820,
    4165, 6020), (532, -7924, 6085)),
    3, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0087 : BasePool := (.node gPool8p97_pool97_part_0085
    gPool8p97_pool97_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0088 : BasePool := (.leaf ⟨((8627, 3136, 3980), (-4864,
    2923, 8240), (1420, -9040, 4045)),
    3, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0089 : BasePool := (.leaf ⟨((725, 5800, 8120), (-7048,
    6061,
    -3700), (-7064, -5452, 4525)), 3, 1,
    23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0090 : BasePool := (.node gPool8p97_pool97_part_0088
    gPool8p97_pool97_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0091 : BasePool := (.node gPool8p97_pool97_part_0087
    gPool8p97_pool97_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0092 : BasePool := (.node gPool8p97_pool97_part_0084
    gPool8p97_pool97_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0093 : BasePool := (.node gPool8p97_pool97_part_0077
    gPool8p97_pool97_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0094 : BasePool := (.leaf ⟨((8341, -640, 5488), (-5312,
    1805, 8284),
    (-1520, -9820, 1165)), 3, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0095 : BasePool := (.leaf ⟨((-4091, 6500, 6412), (-8588,
    -5125, -284),
    (3100, -5620, 7675)), 3, 2, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0096 : BasePool := (.node gPool8p97_pool97_part_0094
    gPool8p97_pool97_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0097 : BasePool := (.leaf ⟨((8845, 1340, 4480), (-4292,
    6131, 6640),
    (-1856, -7792, 5995)), 3, 4, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0098 : BasePool := (.leaf ⟨((-3245, -9100, -2600), (7540,
    -4147, 5104),
    (-5720, -304, 8203)), 3, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0099 : BasePool := (.node gPool8p97_pool97_part_0097
    gPool8p97_pool97_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0100 : BasePool := (.node gPool8p97_pool97_part_0096
    gPool8p97_pool97_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0101 : BasePool := (.leaf ⟨((3853, -1540, 9104), (-6140,
    -7795, 1280), (6896, -6080, -3947)), 4, 2, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0102 : BasePool := (.leaf ⟨((4973, -2660, -8264), (3940,
    -7795, 4880), (-7736, -5680, -2827)), 4, 3, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0103 : BasePool := (.node gPool8p97_pool97_part_0101
    gPool8p97_pool97_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0104 : BasePool := (.leaf ⟨((965, 5380, 8380),
    (-4684, 7675, -4388), (-8788, -3500, 3259)), 4, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0105 : BasePool := (.leaf ⟨((3245, 6520, -6860),
    (-7736, 6005, 2048), (5452, 4640, 6989)), 4, 3, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0106 : BasePool := (.node gPool8p97_pool97_part_0104
    gPool8p97_pool97_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0107 : BasePool := (.node gPool8p97_pool97_part_0103
    gPool8p97_pool97_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0108 : BasePool := (.node gPool8p97_pool97_part_0100
    gPool8p97_pool97_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0109 : BasePool := (.leaf ⟨((7163, -980, 6916), (4060,
    8645,
    -2980), (-5684, 4940, 6587)), 4, 3, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0110 : BasePool := (.leaf ⟨((-2677, -7064, -6560), (8536,
    1427, -5020), (4480, -6940, 5645)), 4, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0111 : BasePool := (.node gPool8p97_pool97_part_0109
    gPool8p97_pool97_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0112 : BasePool := (.leaf ⟨((4885, -3424, -8032), (2080,
    9395, -2740), (8480, -332, 5299)), 4, 5, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0113 : BasePool := (.leaf ⟨((5555, 1708, -8144), (6740,
    4819, 5608), (4880, -8600, 1525)), 4, 6, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0114 : BasePool := (.node gPool8p97_pool97_part_0112
    gPool8p97_pool97_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0115 : BasePool := (.node gPool8p97_pool97_part_0111
    gPool8p97_pool97_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0116 : BasePool := (.leaf ⟨((7085, -5288, 4684), (-4280,
    -8491, -3112), (5620, 200, -8275)), 4, 6, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0117 : BasePool := (.leaf ⟨((-3445, -9160, -2080), (4360,
    403, -8996), (8320, -4004, 3853)), 1, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0118 : BasePool := (.node gPool8p97_pool97_part_0116
    gPool8p97_pool97_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0119 : BasePool := (.leaf ⟨((1235, 4052, -9064), (-980,
    9139, 3952), (9880, 400, 1525)), 1, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0120 : BasePool := (.leaf ⟨((-4589, 7748, 4360), (8060,
    1555, 5720), (3752, 6136, -6955)), 3, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0121 : BasePool := (.node gPool8p97_pool97_part_0119
    gPool8p97_pool97_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0122 : BasePool := (.node gPool8p97_pool97_part_0118
    gPool8p97_pool97_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0123 : BasePool := (.node gPool8p97_pool97_part_0115
    gPool8p97_pool97_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0124 : BasePool := (.node gPool8p97_pool97_part_0108
    gPool8p97_pool97_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0125 : BasePool := (.node gPool8p97_pool97_part_0093
    gPool8p97_pool97_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0126 : BasePool := (.node gPool8p97_pool97_part_0062
    gPool8p97_pool97_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0127 : BasePool := (.leaf ⟨((-6853, -7004, -2020),
    (-1004,
    3653,
    -9260), (7220, -6140, -3205)), 3, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0128 : BasePool := (.leaf ⟨((-4907, 8120, -3176), (8680,
    4205,
    -2660), (-824, -4060, -9107)), 3, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0129 : BasePool := (.node gPool8p97_pool97_part_0127
    gPool8p97_pool97_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0130 : BasePool := (.leaf ⟨((3277, -2320, -9164), (-2320,
    9205, -3160), (9164, 3160, 2477)), 3, 2, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0131 : BasePool := (.leaf ⟨((571, -1828, 9820), (-9580,
    -2885,
    20), (2828, -9404, -1915)), 3, 4, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0132 : BasePool := (.node gPool8p97_pool97_part_0130
    gPool8p97_pool97_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0133 : BasePool := (.node gPool8p97_pool97_part_0129
    gPool8p97_pool97_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0134 : BasePool := (.leaf ⟨((-6005, 200, -8000),
    (-6520, 5677, 5036), (4640, 8236, -3277)), 3, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0135 : BasePool := (.leaf ⟨((307, 3776, 9260), (7424,
    -6293, 2320), (6700, 6800, -2995)), 4, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0136 : BasePool := (.node gPool8p97_pool97_part_0134
    gPool8p97_pool97_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0137 : BasePool := (.leaf ⟨((7501, 5300, 3968), (3532,
    -8275, 4376), (5600, -1880, -8075)), 4, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0138 : BasePool := (.leaf ⟨((-8659, 40, -5012), (4088,
    5845,
    -7016), (2900, -8120, -5075)), 4, 2, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0139 : BasePool := (.node gPool8p97_pool97_part_0137
    gPool8p97_pool97_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0140 : BasePool := (.node gPool8p97_pool97_part_0136
    gPool8p97_pool97_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0141 : BasePool := (.node gPool8p97_pool97_part_0133
    gPool8p97_pool97_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0142 : BasePool := (.leaf ⟨((-4781, 7880,
    -3892), (-392, 4235, 9056), (8780, 4480, -1715)), 4, 3, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0143 : BasePool := (.leaf ⟨((-5587, 8084,
    -1880), (-8084, -4787, 3440), (1880, 3440, 9205)), 2, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0144 : BasePool := (.node gPool8p97_pool97_part_0142
    gPool8p97_pool97_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0145 : BasePool := (.leaf ⟨((3539, 7148,
    6040), (340, 6355, -7720), (-9352, 2936, 2005)), 2, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0146 : BasePool := (.leaf ⟨((-5995, -5120, -6160),
    (8000, -3443, -4924), (400, -7876, 6157)), 3, 5, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0147 : BasePool := (.node gPool8p97_pool97_part_0145
    gPool8p97_pool97_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0148 : BasePool := (.node gPool8p97_pool97_part_0144
    gPool8p97_pool97_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0149 : BasePool := (.leaf ⟨((2885,
    1828, 9404), (9580, -571, -2828), (20, 9820, -1915)), 3, 5, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0150 : BasePool := (.leaf ⟨((5933, 7444,
    -3080), (8044, -5683, 1760), (-440, -3520, -9355)), 4, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0151 : BasePool := (.node gPool8p97_pool97_part_0149
    gPool8p97_pool97_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0152 : BasePool := (.leaf ⟨((-1019,
    -9892, -1100), (-9940, 955, 620), (-508, 1156, -9925)), 3, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0153 : BasePool := (.leaf ⟨((6149, 7132,
    -3380), (-620, -3835, -9220), (-7868, 5876, -1915)), 4, 1, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0154 : BasePool := (.node gPool8p97_pool97_part_0152
    gPool8p97_pool97_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0155 : BasePool := (.node gPool8p97_pool97_part_0151
    gPool8p97_pool97_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0156 : BasePool := (.node gPool8p97_pool97_part_0148
    gPool8p97_pool97_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0157 : BasePool := (.node gPool8p97_pool97_part_0141
    gPool8p97_pool97_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0158 : BasePool := (.leaf ⟨((-9491, -580, -3112), (188,
    9715, -2384), (3160, -2320, -9205)), 4, 3, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0159 : BasePool := (.leaf ⟨((-9965, 580, -680), (892,
    6931,
    -7160), (56, -7192, -6955)), 1, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0160 : BasePool := (.node gPool8p97_pool97_part_0158
    gPool8p97_pool97_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0161 : BasePool := (.leaf ⟨((3643, -4676, -8060), (-6476,
    -7493, 1420), (-6700, 4700, -5755)), 1, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0162 : BasePool := (.leaf ⟨((6707, -5524, -4960), (-3476,
    -8243, 4480), (-6560, -1280, -7445)), 1, 1, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0163 : BasePool := (.node gPool8p97_pool97_part_0161
    gPool8p97_pool97_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0164 : BasePool := (.node gPool8p97_pool97_part_0160
    gPool8p97_pool97_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0165 : BasePool := (.leaf ⟨((1165, -8480, -5180), (5536,
    4885, -6752), (8252, -2080, 5261)), 1, 2,
    19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0166 : BasePool := (.leaf ⟨((6451, 6160, -4532), (-7568,
    5995, -2624), (1100, 5120, 8525)), 1, 2, 23,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0167 : BasePool := (.node gPool8p97_pool97_part_0165
    gPool8p97_pool97_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0168 : BasePool := (.leaf ⟨((-7405, 1880, -6460), (2584,
    -8075, -5312), (-6212, -5600, 5491)), 1, 3,
    3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0169 : BasePool := (.leaf ⟨((-8389, 4820, -2548), (-3452,
    -8315, -4364), (-4220, -2780, 8635)), 1, 3, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0170 : BasePool := (.node gPool8p97_pool97_part_0168
    gPool8p97_pool97_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0171 : BasePool := (.node gPool8p97_pool97_part_0167
    gPool8p97_pool97_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0172 : BasePool := (.node gPool8p97_pool97_part_0164
    gPool8p97_pool97_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0173 : BasePool := (.leaf ⟨((3947, -2320, -8896), (-2960,
    8845, -3620), (8704, 4060,
    2803)), 1, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0174 : BasePool := (.leaf ⟨((-7685, 3364, 5452), (3980,
    -4165, 8180), (5020, 8452, 1861)),
    1, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0175 : BasePool := (.node gPool8p97_pool97_part_0173
    gPool8p97_pool97_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0176 : BasePool := (.leaf ⟨((-8315, 5524, -668), (-5380,
    -7675, 3500), (1420, 3268, 9349)),
    1, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0177 : BasePool := (.leaf ⟨((9205, 2320, 3160), (2320,
    3277,
    -9164), (-3160, 9164, 2477)), 1, 5,
    11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0178 : BasePool := (.node gPool8p97_pool97_part_0176
    gPool8p97_pool97_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0179 : BasePool := (.node gPool8p97_pool97_part_0175
    gPool8p97_pool97_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0180 : BasePool := (.leaf ⟨((-5645, 6244, -5408), (5020,
    7795, 3760), (6560, -592,
    -7531)), 1, 5, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0181 : BasePool := (.leaf ⟨((-9325, -2776, -2332),
    (-1880,
    9205, -3440), (3100, -2768,
    -9101)), 1, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0182 : BasePool := (.node gPool8p97_pool97_part_0180
    gPool8p97_pool97_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0183 : BasePool := (.leaf ⟨((8845, -1340, -4480), (4292,
    6131, 6640), (1856, -7792,
    5995)), 2, 1, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0184 : BasePool := (.leaf ⟨((6349, -2768, 7220), (-80,
    -9365, -3520), (7732, 2176,
    -5965)), 2, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0185 : BasePool := (.node gPool8p97_pool97_part_0183
    gPool8p97_pool97_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0186 : BasePool := (.node gPool8p97_pool97_part_0182
    gPool8p97_pool97_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0187 : BasePool := (.node gPool8p97_pool97_part_0179
    gPool8p97_pool97_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0188 : BasePool := (.node gPool8p97_pool97_part_0172
    gPool8p97_pool97_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0189 : BasePool := (.node gPool8p97_pool97_part_0157
    gPool8p97_pool97_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0190 : BasePool := (.leaf ⟨((1939, -9800, 548),
    (9352, 1675, -3136), (2980, 1120, 9485)), 2, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0191 : BasePool := (.leaf ⟨((5485, -3080, -7780), (3256,
    9355, -1408), (7708, -1760, 6131)), 2, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0192 : BasePool := (.node gPool8p97_pool97_part_0190
    gPool8p97_pool97_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0193 : BasePool := (.leaf ⟨((8891, 1340, -4388),
    (4588, -2555, 8516), (20, -9580, -2885)), 2, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0194 : BasePool := (.leaf ⟨((-7829, -4880, 3872), (-6128,
    4915, -6196), (1120, -7220, -6835)), 2, 3, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0195 : BasePool := (.node gPool8p97_pool97_part_0193
    gPool8p97_pool97_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0196 : BasePool := (.node gPool8p97_pool97_part_0192
    gPool8p97_pool97_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0197 : BasePool := (.leaf ⟨((6835, -3872,
    -6196), (-1120, 7829, -6128), (7220, 4880, 4915)), 2, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0198 : BasePool := (.leaf ⟨((9355, 2464, 2552),
    (3520, -5555, -7540), (-440, 7948, -6061)), 2, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0199 : BasePool := (.node gPool8p97_pool97_part_0197
    gPool8p97_pool97_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0200 : BasePool := (.leaf ⟨((-3955, 4004,
    8272), (-6820, -7315, 280), (6160, -5528, 5621)), 2, 5, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0201 : BasePool := (.leaf ⟨((3115, -8984,
    -3112), (6520, -365, 7580), (-6920, -4388, 5741)), 2, 5, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0202 : BasePool := (.node gPool8p97_pool97_part_0200
    gPool8p97_pool97_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0203 : BasePool := (.node gPool8p97_pool97_part_0199
    gPool8p97_pool97_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0204 : BasePool := (.node gPool8p97_pool97_part_0196
    gPool8p97_pool97_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0205 : BasePool := (.leaf ⟨((-6955, 7160, -680), (-1960,
    -2797, -9404), (-6920, -6404, 3347)), 2, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0206 : BasePool := (.leaf ⟨((3835, -5876, -7132), (9220,
    1915, 3380), (-620, -7868, 6149)), 2, 6, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0207 : BasePool := (.node gPool8p97_pool97_part_0205
    gPool8p97_pool97_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0208 : BasePool := (.leaf ⟨((1805, 640, -9820), (5312,
    8341,
    1520), (8284, -5488, 1165)), 3, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0209 : BasePool := (.leaf ⟨((6637, -6184, -4220), (3784,
    7637, -5240), (6460, 1880, 7405)), 3, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0210 : BasePool := (.node gPool8p97_pool97_part_0208
    gPool8p97_pool97_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0211 : BasePool := (.node gPool8p97_pool97_part_0207
    gPool8p97_pool97_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0212 : BasePool := (.leaf ⟨((9275, 3700, 620), (3748,
    -9211,
    -1100), (164, 1252, -9925)), 3, 1, 9,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0213 : BasePool := (.leaf ⟨((4883, -8456, 2180), (-2456,
    1067, 9640), (-8380, -5240, -1555)), 3, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0214 : BasePool := (.node gPool8p97_pool97_part_0212
    gPool8p97_pool97_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0215 : BasePool := (.leaf ⟨((-1141, 3112, 9440), (9880,
    -685, 1420), (1088, 9484, -2995)), 3, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0216 : BasePool := (.leaf ⟨((827, -9764, -2020), (-2764,
    1723, -9460), (9580, 1340, -2555)), 3, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0217 : BasePool := (.node gPool8p97_pool97_part_0215
    gPool8p97_pool97_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0218 : BasePool := (.node gPool8p97_pool97_part_0214
    gPool8p97_pool97_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0219 : BasePool := (.node gPool8p97_pool97_part_0211
    gPool8p97_pool97_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0220 : BasePool := (.node gPool8p97_pool97_part_0204
    gPool8p97_pool97_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0221 : BasePool := (.leaf ⟨((5069, 2320, -8308), (-7792,
    5365, -3256), (3700, 8120,
    4525)), 3, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0222 : BasePool := (.leaf ⟨((8891, -1340, 4388), (-4588,
    -2555, 8516), (-20, -9580, -2885)),
    3, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0223 : BasePool := (.node gPool8p97_pool97_part_0221
    gPool8p97_pool97_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0224 : BasePool := (.leaf ⟨((2363, -2780, -9316), (-340,
    -9605, 2780), (-9716, -340,
    -2363)), 3, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0225 : BasePool := (.leaf ⟨((-8683, -4880, 944), (3920,
    -5555, 7340), (-3056, 6740,
    6733)), 3, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0226 : BasePool := (.node gPool8p97_pool97_part_0224
    gPool8p97_pool97_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0227 : BasePool := (.node gPool8p97_pool97_part_0223
    gPool8p97_pool97_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0228 : BasePool := (.leaf ⟨((7501, 5300, -3968), (3532,
    -8275, -4376),
    (-5600, 1880, -8075)), 3, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0229 : BasePool := (.leaf ⟨((9467, -2660, 1844), (1100,
    8005, 5900), (-3044,
    -5380, 7867)), 3, 3, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0230 : BasePool := (.node gPool8p97_pool97_part_0228
    gPool8p97_pool97_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0231 : BasePool := (.leaf ⟨((5755, -6388, 5116), (8060,
    5509, -2188),
    (-1420, 5380, 8315)), 3, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0232 : BasePool := (.leaf ⟨((-9605, -2764, -452), (-2780,
    9605, 340), (340,
    452, -9989)), 3, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0233 : BasePool := (.node gPool8p97_pool97_part_0231
    gPool8p97_pool97_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0234 : BasePool := (.node gPool8p97_pool97_part_0230
    gPool8p97_pool97_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0235 : BasePool := (.node gPool8p97_pool97_part_0227
    gPool8p97_pool97_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0236 : BasePool := (.leaf ⟨((8845, -4060, 2320), (-2780,
    -8557, -4376), (3760, 3224, -8693)), 3, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0237 : BasePool := (.leaf ⟨((8555, 2320, 4640), (-1520,
    9677,
    -2036), (-4960, 1036, 8627)), 3, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0238 : BasePool := (.node gPool8p97_pool97_part_0236
    gPool8p97_pool97_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0239 : BasePool := (.leaf ⟨((-8645, -4540, -2180),
    (-4820,
    6203, 6196), (-1460, 6404, -7547)), 3, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0240 : BasePool := (.leaf ⟨((7675, 5852, -2636), (5300,
    -3461,
    7748), (3620, -7340, -5755)), 3, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0241 : BasePool := (.node gPool8p97_pool97_part_0239
    gPool8p97_pool97_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0242 : BasePool := (.node gPool8p97_pool97_part_0238
    gPool8p97_pool97_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0243 : BasePool := (.leaf ⟨((7885, -4432, 4276),
    (-5680, -2549, 7832), (-2380, -8600, -4525)), 3, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0244 : BasePool := (.leaf ⟨((-8435, 3164, -4352),
    (2980, 9485, 1120), (4480, -352, -8939)), 3, 6, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0245 : BasePool := (.node gPool8p97_pool97_part_0243
    gPool8p97_pool97_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0246 : BasePool := (.leaf ⟨((4309, -8488, 3080),
    (-6280, -365, 7780), (-6488, -5284, -5485)), 4, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0247 : BasePool := (.leaf ⟨((7163, -1316, -6860),
    (-5684, 4613, -6820), (4060, 8780, 2555)), 4, 1, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0248 : BasePool := (.node gPool8p97_pool97_part_0246
    gPool8p97_pool97_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0249 : BasePool := (.node gPool8p97_pool97_part_0245
    gPool8p97_pool97_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0250 : BasePool := (.node gPool8p97_pool97_part_0242
    gPool8p97_pool97_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0251 : BasePool := (.node gPool8p97_pool97_part_0235
    gPool8p97_pool97_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0252 : BasePool := (.node gPool8p97_pool97_part_0220
    gPool8p97_pool97_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0253 : BasePool := (.node gPool8p97_pool97_part_0189
    gPool8p97_pool97_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0254 : BasePool := (.node gPool8p97_pool97_part_0126
    gPool8p97_pool97_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0255 : BasePool := (.leaf ⟨((2605, -4360, -8620), (8408,
    5419, -200), (4756, -7192, 5075)),
    4, 1, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0256 : BasePool := (.leaf ⟨((9101, -3632, 2020), (1520,
    7435, 6520), (-3868, -5624, 7315)), 4, 1,
    24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0257 : BasePool := (.node gPool8p97_pool97_part_0255
    gPool8p97_pool97_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0258 : BasePool := (.leaf ⟨((-6349, -2900, 7168), (-5332,
    -5075, -6776), (5600, -8120, 1675)),
    4, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0259 : BasePool := (.leaf ⟨((-3259, -3500, 8788), (-4388,
    -7675, -4684), (8380, -5380, 965)), 4, 2,
    6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0260 : BasePool := (.node gPool8p97_pool97_part_0258
    gPool8p97_pool97_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0261 : BasePool := (.node gPool8p97_pool97_part_0257
    gPool8p97_pool97_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0262 : BasePool := (.leaf ⟨((-7283, -5380, 4256), (1660,
    -7405, -6520), (6656, -4040,
    6283)), 4, 2, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0263 : BasePool := (.leaf ⟨((2803, -4060, -8704), (-3620,
    -8845, 2960), (-8896, 2320,
    -3947)), 4, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0264 : BasePool := (.node gPool8p97_pool97_part_0262
    gPool8p97_pool97_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0265 : BasePool := (.leaf ⟨((-9197, -580, 3896), (1340,
    8845, 4480), (-3704, 4640,
    -8053)), 4, 3, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0266 : BasePool := (.leaf ⟨((-2797, 8380, 4696), (-8260,
    -4595, 3280), (4904, -2960,
    8203)), 4, 3, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0267 : BasePool := (.node gPool8p97_pool97_part_0265
    gPool8p97_pool97_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0268 : BasePool := (.node gPool8p97_pool97_part_0264
    gPool8p97_pool97_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0269 : BasePool := (.node gPool8p97_pool97_part_0261
    gPool8p97_pool97_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0270 : BasePool := (.leaf ⟨((1555, -9640, 2180), (5240,
    -1067,
    -8456), (8380, 2456, 4883)), 4, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0271 : BasePool := (.leaf ⟨((-1525, 9808, -1256), (-400,
    -1331,
    -9908), (-9880, -1460, 595)), 4, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0272 : BasePool := (.node gPool8p97_pool97_part_0270
    gPool8p97_pool97_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0273 : BasePool := (.leaf ⟨((5845, -4840, -6520), (7480,
    83,
    6644), (-3160, -8756, 3667)), 4, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0274 : BasePool := (.leaf ⟨((5165, -8492, 1144), (4180,
    1331,
    -8992), (7480, 5120, 4235)), 4, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0275 : BasePool := (.node gPool8p97_pool97_part_0273
    gPool8p97_pool97_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0276 : BasePool := (.node gPool8p97_pool97_part_0272
    gPool8p97_pool97_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0277 : BasePool := (.leaf ⟨((-685, 3112, 9484),
    (9880, -1141, 1088), (1420, 9440, -2995)), 4, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0278 : BasePool := (.leaf ⟨((-4205, 8120, -4060), (-8680,
    -4907, -824), (-2660, 3176, 9107)), 4, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0279 : BasePool := (.node gPool8p97_pool97_part_0277
    gPool8p97_pool97_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0280 : BasePool := (.leaf ⟨((8275, 1676, -5368),
    (-5620, 2125, -8000), (-200, 9632, 2699)), 4, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0281 : BasePool := (.leaf ⟨((-9275, 3644, -892), (620,
    3835, 9220), (3700, 8492, -3781)), 4, 6, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0282 : BasePool := (.node gPool8p97_pool97_part_0280
    gPool8p97_pool97_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0283 : BasePool := (.node gPool8p97_pool97_part_0279
    gPool8p97_pool97_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0284 : BasePool := (.node gPool8p97_pool97_part_0276
    gPool8p97_pool97_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0285 : BasePool := (.node gPool8p97_pool97_part_0269
    gPool8p97_pool97_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0286 : BasePool := (.leaf ⟨((6955, 6920, 1960), (5320,
    -3115, -7880), (-4840, 6520, -5845)), 3, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0287 : BasePool := (.leaf ⟨((-9225, 2442, 3006), (3630,
    2745, 8910), (1350, 9306, -3417)), 0, 5, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0288 : BasePool := (.node gPool8p97_pool97_part_0286
    gPool8p97_pool97_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0289 : BasePool := (.leaf ⟨((-5509, 8060, -2188), (-6388,
    -5755, -5116), (-5380, -1420, 8315)), 1, 3, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0290 : BasePool := (.leaf ⟨((-955, -9820, -1660), (-9716,
    1285, -2012), (2188, 1420, -9659)), 1, 3, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0291 : BasePool := (.node gPool8p97_pool97_part_0289
    gPool8p97_pool97_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0292 : BasePool := (.node gPool8p97_pool97_part_0288
    gPool8p97_pool97_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0293 : BasePool := (.leaf ⟨((-6101, 1240, -7832), (2632,
    -9005, -3476), (-7480, -4180, 5165)), 1, 3, 23,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0294 : BasePool := (.leaf ⟨((3595, -9320, -560), (-7960,
    -3373, 5036), (-4880, -1364, -8627)), 1, 5, 10,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0295 : BasePool := (.node gPool8p97_pool97_part_0293
    gPool8p97_pool97_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0296 : BasePool := (.leaf ⟨((4165, 8932, -1724), (-8780,
    3451, -3332), (-2380, 2900, 9275)), 1, 5,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0297 : BasePool := (.leaf ⟨((7445, -4480, -4960), (-1280,
    -8243, 5524), (-6560, -3476, -6707)), 1, 6, 10,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0298 : BasePool := (.node gPool8p97_pool97_part_0296
    gPool8p97_pool97_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0299 : BasePool := (.node gPool8p97_pool97_part_0295
    gPool8p97_pool97_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0300 : BasePool := (.node gPool8p97_pool97_part_0292
    gPool8p97_pool97_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0301 : BasePool := (.leaf ⟨((-1925, 5764, 7948), (-8620,
    2885, -4180), (-4700,
    -7652, 4411)), 1, 6, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0302 : BasePool := (.leaf ⟨((7795, -2204, 5872), (1180,
    9715, 2080), (-6160, -928,
    7829)), 1, 6, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0303 : BasePool := (.node gPool8p97_pool97_part_0301
    gPool8p97_pool97_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0304 : BasePool := (.leaf ⟨((-8525, 4000, 3380), (4448,
    8939, 640), (-2764, 2048,
    -9395)), 2, 1, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0305 : BasePool := (.leaf ⟨((7795, -1280, 6140), (-224,
    -9845, -1768), (6268, 1240,
    -7699)), 2, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0306 : BasePool := (.node gPool8p97_pool97_part_0304
    gPool8p97_pool97_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0307 : BasePool := (.node gPool8p97_pool97_part_0303
    gPool8p97_pool97_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0308 : BasePool := (.leaf ⟨((-9595, -196, -2828), (-980,
    9595, 2660),
    (2660, 2828, -9221)), 2, 5, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0309 : BasePool := (.leaf ⟨((5755, -4700, -6700), (-7340,
    -6587, -1684),
    (-3620, 5884, -7237)), 2, 6, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0310 : BasePool := (.node gPool8p97_pool97_part_0308
    gPool8p97_pool97_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0311 : BasePool := (.leaf ⟨((187, 9716, 2380), (-9884,
    -187,
    1540),
    (1540, -2380, 9595)), 3, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0312 : BasePool := (.leaf ⟨((3781, 9020, -2108), (-8908,
    4165, 1844), (2540,
    1180, 9605)), 3, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0313 : BasePool := (.node gPool8p97_pool97_part_0311
    gPool8p97_pool97_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0314 : BasePool := (.node gPool8p97_pool97_part_0310
    gPool8p97_pool97_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0315 : BasePool := (.node gPool8p97_pool97_part_0307
    gPool8p97_pool97_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0316 : BasePool := (.node gPool8p97_pool97_part_0300
    gPool8p97_pool97_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0317 : BasePool := (.node gPool8p97_pool97_part_0285
    gPool8p97_pool97_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0318 : BasePool := (.leaf ⟨((4147, -7540,
    5104), (140, -5555, -8320), (9104, 3520, -2197)), 3, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0319 : BasePool := (.leaf ⟨((-4787, 3440, -8084),
    (3440, 9205, 1880), (8084, -1880, -5587)), 3, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0320 : BasePool := (.node gPool8p97_pool97_part_0318
    gPool8p97_pool97_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0321 : BasePool := (.leaf ⟨((-3445, 1504, 9272),
    (6080, 7885, 980), (-7160, 5972, -3629)), 3, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0322 : BasePool := (.leaf ⟨((-9325, 2776, -2332), (1880,
    9205, 3440), (3100, 2768, -9101)), 3, 5, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0323 : BasePool := (.node gPool8p97_pool97_part_0321
    gPool8p97_pool97_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0324 : BasePool := (.node gPool8p97_pool97_part_0320
    gPool8p97_pool97_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0325 : BasePool := (.leaf ⟨((-4165, -9068,
    -724), (1180, 251, -9932), (9020, -4220, 965)), 3, 5, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0326 : BasePool := (.leaf ⟨((-9595, -2828, -196),
    (2660, -9221, 2828), (-980, 2660, 9595)), 3, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0327 : BasePool := (.node gPool8p97_pool97_part_0325
    gPool8p97_pool97_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0328 : BasePool := (.leaf ⟨((955, -9820, 1660),
    (620, 1723, 9836), (-9940, -836, 773)), 3, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0329 : BasePool := (.leaf ⟨((-6635, 1616, 7312), (2320,
    -8845, 4060), (7120, 4388, 5491)), 3, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0330 : BasePool := (.node gPool8p97_pool97_part_0328
    gPool8p97_pool97_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0331 : BasePool := (.node gPool8p97_pool97_part_0327
    gPool8p97_pool97_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0332 : BasePool := (.node gPool8p97_pool97_part_0324
    gPool8p97_pool97_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0333 : BasePool := (.leaf ⟨((9211,
    -1252, -3700), (1100, 9925, -620), (3748, 164, 9275)), 4, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0334 : BasePool := (.leaf ⟨((7685, -4820,
    -4220), (-4292, 1019, -8980), (4756, 8708, -1285)), 4, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0335 : BasePool := (.node gPool8p97_pool97_part_0333
    gPool8p97_pool97_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0336 : BasePool := (.leaf ⟨((-9715,
    -1280, 2020), (1856, -9365, 2992), (1508, 3280, 9331)), 4, 3, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0337 : BasePool := (.leaf ⟨((-7829, 4880,
    3872), (6128, 4915, 6196), (1120, 7220, -6835)), 4, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0338 : BasePool := (.node gPool8p97_pool97_part_0336
    gPool8p97_pool97_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0339 : BasePool := (.node gPool8p97_pool97_part_0335
    gPool8p97_pool97_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0340 : BasePool := (.leaf ⟨((2771,
    -1880, -9428), (-9272, -3115, -2104), (-2540, 9320, -2605)), 4, 3, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0341 : BasePool := (.leaf ⟨((-4205,
    3080, 8540), (-1624, -9515, 2632), (8932, -280, 4499)), 4, 3, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0342 : BasePool := (.node gPool8p97_pool97_part_0340
    gPool8p97_pool97_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0343 : BasePool := (.leaf ⟨((-9461,
    200, 3248), (1352, 9325, 3364), (-2960, 3620, -8845)), 4, 3, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0344 : BasePool := (.leaf ⟨((1555, -4792,
    -8644), (5240, 7819, -3392), (8380, -4000, 3725)), 4, 6, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0345 : BasePool := (.node gPool8p97_pool97_part_0343
    gPool8p97_pool97_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0346 : BasePool := (.node gPool8p97_pool97_part_0342
    gPool8p97_pool97_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0347 : BasePool := (.node gPool8p97_pool97_part_0339
    gPool8p97_pool97_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0348 : BasePool := (.node gPool8p97_pool97_part_0332
    gPool8p97_pool97_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0349 : BasePool := (.leaf ⟨((5751, 6390, -5118), (2430,
    -7305, -6390), (-7818, 2430, -5751)), 0, 3, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0350 : BasePool := (.leaf ⟨((1235, 980, -9880), (-9836,
    -1235, -1352), (-1352, 9880, 811)), 1, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0351 : BasePool := (.node gPool8p97_pool97_part_0349
    gPool8p97_pool97_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0352 : BasePool := (.leaf ⟨((2629, 700, 9628), (6028,
    7675,
    -2204), (-7540, 6380, 1595)), 1, 3, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0353 : BasePool := (.leaf ⟨((-5845, -5128, 6296), (-4840,
    8429, 2372), (-6520, -1660, -7405)), 1, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0354 : BasePool := (.node gPool8p97_pool97_part_0352
    gPool8p97_pool97_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0355 : BasePool := (.node gPool8p97_pool97_part_0351
    gPool8p97_pool97_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0356 : BasePool := (.leaf ⟨((6355, 340, 7720), (4820,
    -7987,
    -3616), (6040, 6016, -5237)), 1, 5,
    10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0357 : BasePool := (.leaf ⟨((1555, -3016, 9412), (9880,
    725,
    -1400), (-260, 9512, 3091)), 3, 5, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0358 : BasePool := (.node gPool8p97_pool97_part_0356
    gPool8p97_pool97_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0359 : BasePool := (.leaf ⟨((493, 5624, -8260), (-9976,
    757,
    -80), (580, 8240, 5645)), 4, 1, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0360 : BasePool := (.leaf ⟨((9995, 400, -200), (80, 2803,
    9604), (440, -9596, 2797)), 4, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0361 : BasePool := (.node gPool8p97_pool97_part_0359
    gPool8p97_pool97_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0362 : BasePool := (.node gPool8p97_pool97_part_0358
    gPool8p97_pool97_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0363 : BasePool := (.node gPool8p97_pool97_part_0355
    gPool8p97_pool97_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0364 : BasePool := (.leaf ⟨((2171, -1940, 9572), (-2428,
    -9605, -1396), (9460, -2020, -2555)), 3,
    3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0365 : BasePool := (.leaf ⟨((365, -9764, -2152), (9820,
    755,
    -1760), (1880, -2048, 9611)), 3, 5, 13,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0366 : BasePool := (.node gPool8p97_pool97_part_0364
    gPool8p97_pool97_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0367 : BasePool := (.leaf ⟨((7099, -2068, 6740), (-3100,
    7675, 5620), (-6332, -6076, 4805)), 4, 1,
    21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0368 : BasePool := (.leaf ⟨((-7955, -6040, 580), (-760,
    43,
    -9976), (6020, -7976, -493)), 3, 5, 24,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0369 : BasePool := (.node gPool8p97_pool97_part_0367
    gPool8p97_pool97_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0370 : BasePool := (.node gPool8p97_pool97_part_0366
    gPool8p97_pool97_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0371 : BasePool := (.leaf ⟨((1555, 9640, -2180), (-5240,
    -1067, -8456), (-8380, 2456, 4883)),
    1, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0372 : BasePool := (.leaf ⟨((9715, -2320, -580), (-1856,
    -8845, 4292), (-1508, -4060, -9019)), 4,
    2, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0373 : BasePool := (.node gPool8p97_pool97_part_0371
    gPool8p97_pool97_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0374 : BasePool := (.leaf ⟨((-4165, -9020, -1180),
    (-6820,
    3955, -6160), (6020, -1760,
    -7795)), 3, 0, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0375 : BasePool := (.leaf ⟨((-7085, 6920, 1420), (4280,
    2605, 8660), (5620, 6740,
    -4805)), 3, 0, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0376 : BasePool := (.node gPool8p97_pool97_part_0374
    gPool8p97_pool97_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0377 : BasePool := (.node gPool8p97_pool97_part_0373
    gPool8p97_pool97_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0378 : BasePool := (.node gPool8p97_pool97_part_0370
    gPool8p97_pool97_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0379 : BasePool := (.node gPool8p97_pool97_part_0363
    gPool8p97_pool97_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0380 : BasePool := (.node gPool8p97_pool97_part_0348
    gPool8p97_pool97_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0381 : BasePool := (.node gPool8p97_pool97_part_0317
    gPool8p97_pool97_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0382 : BasePool := (.leaf ⟨((-5683, -8044,
    1760), (-7444, 5933, 3080), (-3520, 440, -9355)), 1, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0383 : BasePool := (.leaf ⟨((2995, -4820, -8240),
    (8404, -2765, 4672), (-4528, -8320, 3221)), 1, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0384 : BasePool := (.node gPool8p97_pool97_part_0382
    gPool8p97_pool97_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0385 : BasePool := (.leaf ⟨((1901, 9800, 668),
    (232, -725, 9976), (9820, -1880, -365)), 1, 2, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0386 : BasePool := (.leaf ⟨((-5645, 6940, 4480), (5020,
    -1427, 8536), (6560, 7064, -2677)), 1, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0387 : BasePool := (.node gPool8p97_pool97_part_0385
    gPool8p97_pool97_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0388 : BasePool := (.node gPool8p97_pool97_part_0384
    gPool8p97_pool97_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0389 : BasePool := (.leaf ⟨((5365, -8120,
    -2320), (3256, 4525, -8308), (7792, 3700, 5069)), 2, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0390 : BasePool := (.leaf ⟨((1805, -8284,
    -5312), (9820, 1165, 1520), (-640, -5488, 8341)), 2, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0391 : BasePool := (.node gPool8p97_pool97_part_0389
    gPool8p97_pool97_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0392 : BasePool := (.leaf ⟨((5755, 3700,
    -7300), (-7780, 5243, -3476), (2540, 7676, 5893)), 2, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0393 : BasePool := (.leaf ⟨((-9395, 1516,
    -3088), (-20, -9005, -4360), (-3440, -4088, 8459)), 2, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0394 : BasePool := (.node gPool8p97_pool97_part_0392
    gPool8p97_pool97_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0395 : BasePool := (.node gPool8p97_pool97_part_0391
    gPool8p97_pool97_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0396 : BasePool := (.node gPool8p97_pool97_part_0388
    gPool8p97_pool97_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0397 : BasePool := (.leaf ⟨((-2125, -8000, -5620),
    (-9632,
    2699, -200), (1676, 5368, -8275)), 3, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0398 : BasePool := (.leaf ⟨((2675, 7120, 6500), (-9104,
    4085, -728), (-3172, -5720, 7571)), 3, 3, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0399 : BasePool := (.node gPool8p97_pool97_part_0397
    gPool8p97_pool97_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0400 : BasePool := (.leaf ⟨((3851, -8240, -4168), (-1168,
    4045, -9076), (9160, 3980, 595)), 3, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0401 : BasePool := (.leaf ⟨((2771, -2540, -9272), (-9428,
    -2605, -2104), (-1880, 9320, -3115)), 4, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0402 : BasePool := (.node gPool8p97_pool97_part_0400
    gPool8p97_pool97_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0403 : BasePool := (.node gPool8p97_pool97_part_0399
    gPool8p97_pool97_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0404 : BasePool := (.leaf ⟨((-3205, -7220, -6140), (8324,
    955, -5468), (4532, -6860, 5701)), 4, 2, 21,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0405 : BasePool := (.leaf ⟨((1291, 4360, -8912), (-4088,
    -7955, -4484), (-9040, 4220, 755)), 1, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0406 : BasePool := (.node gPool8p97_pool97_part_0404
    gPool8p97_pool97_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0407 : BasePool := (.leaf ⟨((1747, -8660, 4696), (-9580,
    -2605, -1240), (2296, -4280, -8747)), 1, 2, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0408 : BasePool := (.leaf ⟨((9605, -2540, 1180), (-2740,
    -9395, 2080), (580, -2320, -9715)), 4, 0, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0409 : BasePool := (.node gPool8p97_pool97_part_0407
    gPool8p97_pool97_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0410 : BasePool := (.node gPool8p97_pool97_part_0406
    gPool8p97_pool97_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0411 : BasePool := (.node gPool8p97_pool97_part_0403
    gPool8p97_pool97_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0412 : BasePool := (.node gPool8p97_pool97_part_0396
    gPool8p97_pool97_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0413 : BasePool := (.leaf ⟨((-5895, 6954, -4122), (7710,
    3303, -5454),
    (-2430, -6390, -7305)), 0, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0414 : BasePool := (.leaf ⟨((-5645, -6560, 5020), (5408,
    -7531, -3760),
    (6244, 592, 7795)), 1, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0415 : BasePool := (.node gPool8p97_pool97_part_0413
    gPool8p97_pool97_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0416 : BasePool := (.leaf ⟨((4595, -3280, -8260), (-7216,
    -6805,
    -1312), (-5188, 6560, -5491)), 1, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0417 : BasePool := (.leaf ⟨((5261, 2048, 8260), (-3520,
    9365, -80),
    (-7748, -2864, 5645)), 2, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0418 : BasePool := (.node gPool8p97_pool97_part_0416
    gPool8p97_pool97_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0419 : BasePool := (.node gPool8p97_pool97_part_0415
    gPool8p97_pool97_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0420 : BasePool := (.leaf ⟨((-395, -9920, -1240), (6944,
    -1165, 7108), (-7192, -580, 6931)), 2, 3, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0421 : BasePool := (.leaf ⟨((2797, -3304, -9020), (-2696,
    8747, -4040), (9220, 3560, 1555)), 3, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0422 : BasePool := (.node gPool8p97_pool97_part_0420
    gPool8p97_pool97_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0423 : BasePool := (.leaf ⟨((2995, 1088, 9484), (9440,
    1141, -3112), (-1420, 9880, -685)), 3, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0424 : BasePool := (.leaf ⟨((6395, -7676, -532), (4180,
    2885,
    8620), (-6460, -5732, 5051)), 3, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0425 : BasePool := (.node gPool8p97_pool97_part_0423
    gPool8p97_pool97_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0426 : BasePool := (.node gPool8p97_pool97_part_0422
    gPool8p97_pool97_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0427 : BasePool := (.node gPool8p97_pool97_part_0419
    gPool8p97_pool97_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0428 : BasePool := (.leaf ⟨((595, 1460,
    -9880), (3980, 9043, 1576), (9160, -4024, -43)), 4, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0429 : BasePool := (.leaf ⟨((2797, -9020, 3304),
    (9220, 1555, -3560), (2696, 4040, 8747)), 1, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0430 : BasePool := (.node gPool8p97_pool97_part_0428
    gPool8p97_pool97_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0431 : BasePool := (.leaf ⟨((3115, 8984, 3112),
    (-6520, -365, 7580), (6920, -4388, 5741)), 3, 5, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0432 : BasePool := (.leaf ⟨((-6635, 7088, 2416), (4880,
    6541, -5788), (-5680, -2660, -7795)), 3, 6, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0433 : BasePool := (.node gPool8p97_pool97_part_0431
    gPool8p97_pool97_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0434 : BasePool := (.node gPool8p97_pool97_part_0430
    gPool8p97_pool97_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0435 : BasePool := (.leaf ⟨((-3461, 5300,
    7748), (5852, 7675, -2636), (-7340, 3620, -5755)), 4, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0436 : BasePool := (.leaf ⟨((-6101, -1240,
    -7832), (-2632, -9005, 3476), (-7480, 4180, 5165)), 3, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0437 : BasePool := (.node gPool8p97_pool97_part_0435
    gPool8p97_pool97_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0438 : BasePool := (.leaf ⟨((9275,
    -2380, -2900), (3700, 4525, 8120), (-620, -8600, 5075)), 2, 0, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0439 : BasePool := (.leaf ⟨((4205, 8680,
    2660), (-8120, 2285, 5380), (4060, -4420, 8005)), 3, 0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0440 : BasePool := (.node gPool8p97_pool97_part_0438
    gPool8p97_pool97_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0441 : BasePool := (.node gPool8p97_pool97_part_0437
    gPool8p97_pool97_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0442 : BasePool := (.node gPool8p97_pool97_part_0434
    gPool8p97_pool97_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0443 : BasePool := (.node gPool8p97_pool97_part_0427
    gPool8p97_pool97_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0444 : BasePool := (.node gPool8p97_pool97_part_0412
    gPool8p97_pool97_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0445 : BasePool := (.leaf ⟨((3725, 7900, -4880), (-8380,
    5125, 1900), (4000, 3380, 8525)), 4, 0,
    12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0446 : BasePool := (.leaf ⟨((-855, 3510, -9330), (-4446,
    8247, 3510), (8922, 4446, 855)), 0, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0447 : BasePool := (.node gPool8p97_pool97_part_0445
    gPool8p97_pool97_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0448 : BasePool := (.leaf ⟨((8837, -2884, -3700), (-4684,
    -4987, -7300), (260, 8180, -5755)), 1, 1, 14,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0449 : BasePool := (.leaf ⟨((4973, 8264, 2660), (-7736,
    2827, 5680), (3940, -4880, 7795)), 1, 1, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0450 : BasePool := (.node gPool8p97_pool97_part_0448
    gPool8p97_pool97_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0451 : BasePool := (.node gPool8p97_pool97_part_0447
    gPool8p97_pool97_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0452 : BasePool := (.leaf ⟨((-6779, -4220, 6028), (-7028,
    1285, -7004), (2180, -8980, -3835)), 1,
    2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0453 : BasePool := (.leaf ⟨((-9197, 580, -3896), (-1340,
    8845, 4480), (3704, 4640, -8053)), 1, 2, 21,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0454 : BasePool := (.node gPool8p97_pool97_part_0452
    gPool8p97_pool97_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0455 : BasePool := (.leaf ⟨((-3661, 6080, 7052), (-4448,
    5515, -7064), (-8180, -5720, 685)), 1, 2,
    22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0456 : BasePool := (.leaf ⟨((7099, -6740, 2068), (6332,
    4805, -6076), (3100, 5620, 7675)), 1, 3, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0457 : BasePool := (.node gPool8p97_pool97_part_0455
    gPool8p97_pool97_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0458 : BasePool := (.node gPool8p97_pool97_part_0454
    gPool8p97_pool97_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0459 : BasePool := (.node gPool8p97_pool97_part_0451
    gPool8p97_pool97_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0460 : BasePool := (.leaf ⟨((2603, 2600, -9304), (8840,
    3245, 3380), (3896, -9100,
    -1453)), 1, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0461 : BasePool := (.leaf ⟨((5075, 7880, 3500), (8584,
    -4235, -2912), (-812, 4480,
    -8909)), 1, 3, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0462 : BasePool := (.node gPool8p97_pool97_part_0460
    gPool8p97_pool97_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0463 : BasePool := (.leaf ⟨((-7283, 5380, -4256), (-1660,
    -7405, -6520), (-6656,
    -4040, 6283)), 1, 3, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0464 : BasePool := (.leaf ⟨((-6395, 6460, 4180), (-532,
    5051, -8620), (-7676,
    -5732, -2885)), 1, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0465 : BasePool := (.node gPool8p97_pool97_part_0463
    gPool8p97_pool97_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0466 : BasePool := (.node gPool8p97_pool97_part_0462
    gPool8p97_pool97_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0467 : BasePool := (.leaf ⟨((-1861, -5452, 8180), (5020,
    -7685,
    -3980), (8452, 3364, 4165)), 1, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0468 : BasePool := (.leaf ⟨((-7885, 5972, -1504), (980,
    3629, 9272),
    (6080, 7160, -3445)), 1, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0469 : BasePool := (.node gPool8p97_pool97_part_0467
    gPool8p97_pool97_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0470 : BasePool := (.leaf ⟨((7795, 5020, 3760), (1180,
    4717,
    -8744),
    (-6160, 7256, 3083)), 1, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0471 : BasePool := (.leaf ⟨((9355, -1760, -3080), (3520,
    5683, 7444), (440,
    -8044, 5933)), 1, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0472 : BasePool := (.node gPool8p97_pool97_part_0470
    gPool8p97_pool97_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0473 : BasePool := (.node gPool8p97_pool97_part_0469
    gPool8p97_pool97_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0474 : BasePool := (.node gPool8p97_pool97_part_0466
    gPool8p97_pool97_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0475 : BasePool := (.node gPool8p97_pool97_part_0459
    gPool8p97_pool97_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0476 : BasePool := (.leaf ⟨((-9515, 2296, -2072),
    (-280, -7315, -6820), (-3080, -6428, 7021)), 1, 5, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0477 : BasePool := (.leaf ⟨((5555, -3520, -7540),
    (8320, 2197, 5104), (-140, -9104, 4147)), 1, 6, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0478 : BasePool := (.node gPool8p97_pool97_part_0476
    gPool8p97_pool97_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0479 : BasePool := (.leaf ⟨((6931, -4292, -5800),
    (4540, 8845, -1120), (5608, -1856, 8075)), 2, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0480 : BasePool := (.leaf ⟨((7675, 3100, -5620), (2068,
    7099, 6740), (6076, -6332, 4805)), 2, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0481 : BasePool := (.node gPool8p97_pool97_part_0479
    gPool8p97_pool97_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0482 : BasePool := (.node gPool8p97_pool97_part_0478
    gPool8p97_pool97_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0483 : BasePool := (.leaf ⟨((-8891, -20,
    -4588), (-4388, -2885, 8516), (-1340, 9580, 2555)), 2, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0484 : BasePool := (.leaf ⟨((7027, -3440, 6236),
    (7120, 3595, -6040), (-164, 8680, 4973)), 2, 2, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0485 : BasePool := (.node gPool8p97_pool97_part_0483
    gPool8p97_pool97_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0486 : BasePool := (.leaf ⟨((-5611, -2320,
    -7952), (-848, 9715, -2236), (8240, -580, -5645)), 2, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0487 : BasePool := (.leaf ⟨((4309, 6040, -6712),
    (2488, 6355, 7316), (8680, -4820, 1235)), 2, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0488 : BasePool := (.node gPool8p97_pool97_part_0486
    gPool8p97_pool97_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0489 : BasePool := (.node gPool8p97_pool97_part_0485
    gPool8p97_pool97_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0490 : BasePool := (.node gPool8p97_pool97_part_0482
    gPool8p97_pool97_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0491 : BasePool := (.leaf ⟨((-5741, -7580, -3112),
    (-4388,
    -365, 8984), (-6920, 6520, -3115)), 2, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0492 : BasePool := (.leaf ⟨((7301, 4940, 4732), (-4732,
    8645, -1724), (-4940, -980, 8645)), 2, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0493 : BasePool := (.node gPool8p97_pool97_part_0491
    gPool8p97_pool97_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0494 : BasePool := (.leaf ⟨((2803, 4060, -8704), (3620,
    -8845, -2960), (-8896, -2320, -3947)), 2, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0495 : BasePool := (.leaf ⟨((-7237, -1684, 6700), (-5884,
    6587, -4700), (-3620, -7340, -5755)), 2, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0496 : BasePool := (.node gPool8p97_pool97_part_0494
    gPool8p97_pool97_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0497 : BasePool := (.node gPool8p97_pool97_part_0493
    gPool8p97_pool97_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0498 : BasePool := (.leaf ⟨((-9005, 1240, -4180), (-2632,
    6101, 7480), (3476, 7832, -5165)), 2, 4,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0499 : BasePool := (.leaf ⟨((7301, -4468, -5180), (6820,
    4165, 6020), (-532, -7924, 6085)), 2, 4, 11,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0500 : BasePool := (.node gPool8p97_pool97_part_0498
    gPool8p97_pool97_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0501 : BasePool := (.leaf ⟨((3955, 6160, -6820), (8272,
    -5621, -280), (-4004, -5528, -7315)), 2, 4,
    13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0502 : BasePool := (.leaf ⟨((2995, -1088, -9484), (-9440,
    1141, -3112), (1420, 9880, -685)), 2, 5, 3,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0503 : BasePool := (.node gPool8p97_pool97_part_0501
    gPool8p97_pool97_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0504 : BasePool := (.node gPool8p97_pool97_part_0500
    gPool8p97_pool97_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0505 : BasePool := (.node gPool8p97_pool97_part_0497
    gPool8p97_pool97_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0506 : BasePool := (.node gPool8p97_pool97_part_0490
    gPool8p97_pool97_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0507 : BasePool := (.node gPool8p97_pool97_part_0475
    gPool8p97_pool97_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0508 : BasePool := (.node gPool8p97_pool97_part_0444
    gPool8p97_pool97_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0509 : BasePool := (.node gPool8p97_pool97_part_0381
    gPool8p97_pool97_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p97_pool97_part_0510 : BasePool := (.node gPool8p97_pool97_part_0254
    gPool8p97_pool97_part_0509)

/-- Generated certificate root. -/
noncomputable def pool97 : BasePool := gPool8p97_pool97_part_0510

theorem pool97_ok : poolValid 23 29 dirs23 dirs29 pool97 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
