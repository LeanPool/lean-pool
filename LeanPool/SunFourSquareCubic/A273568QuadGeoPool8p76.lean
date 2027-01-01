/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p76 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool76` for the quad geo pool8p76 case. -/
noncomputable abbrev gPool8p76_pool76_part_0000 : BasePool := (.leaf ⟨((3973, 7036, -5900), (8236,
    -5573, -1100), (-4060, -4420, -8005)), 1, 4, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0001 : BasePool := (.leaf ⟨((5677, 6520, 5036), (-200,
    -6005, 8000), (8236, -4640, -3277)), 2, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0002 : BasePool := (.node gPool8p76_pool76_part_0000
    gPool8p76_pool76_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0003 : BasePool := (.leaf ⟨((-1067, 280, 9944),
    (-9400, 3245, -1100), (-3256, -9460, -83)), 2, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0004 : BasePool := (.leaf ⟨((-5621, -3440, -7528),
    (7472, 1805, -6404), (3560, -9220, 1555)), 2, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0005 : BasePool := (.node gPool8p76_pool76_part_0003
    gPool8p76_pool76_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0006 : BasePool := (.node gPool8p76_pool76_part_0002
    gPool8p76_pool76_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0007 : BasePool := (.leaf ⟨((-4597,
    -8680, -1904), (-4760, 595, 8780), (-7504, 4940, -4403)), 2, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0008 : BasePool := (.leaf ⟨((-5621,
    -7528, -3440), (3560, 1555, -9220), (7472, -6404, 1805)), 3, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0009 : BasePool := (.node gPool8p76_pool76_part_0007
    gPool8p76_pool76_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0010 : BasePool := (.leaf ⟨((-1067, 9944, 280), (-3256,
    -83,
    -9460), (-9400, -1100, 3245)), 3, 1, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0011 : BasePool := (.leaf ⟨((-2059, -5800, -7888),
    (-9512,
    -725, 3016), (-2320, 8120, -5365)), 1, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0012 : BasePool := (.node gPool8p76_pool76_part_0010
    gPool8p76_pool76_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0013 : BasePool := (.node gPool8p76_pool76_part_0009
    gPool8p76_pool76_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0014 : BasePool := (.node gPool8p76_pool76_part_0006
    gPool8p76_pool76_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0015 : BasePool := (.leaf ⟨((-2059, -7888, -5800),
    (-2320,
    -5365, 8120), (-9512, 3016, -725)), 1,
    4, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0016 : BasePool := (.leaf ⟨((-2005, 9800, 200), (-200,
    -245,
    10000), (9800, 2000, 245)), 1, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0017 : BasePool := (.node gPool8p76_pool76_part_0015
    gPool8p76_pool76_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0018 : BasePool := (.leaf ⟨((-8649, 4050, 2982), (4410,
    3255, 8370), (2418, 8550, -4599)), 0, 3, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0019 : BasePool := (.leaf ⟨((77, -8236, -5680), (-8236,
    -3277, 4640), (-5680, 4640, -6805)), 1, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0020 : BasePool := (.node gPool8p76_pool76_part_0018
    gPool8p76_pool76_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0021 : BasePool := (.node gPool8p76_pool76_part_0017
    gPool8p76_pool76_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0022 : BasePool := (.leaf ⟨((5125, -8380, 1900), (7900,
    3725, -4880), (3380, 4000, 8525)), 3, 0, 5,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0023 : BasePool := (.leaf ⟨((3955, -6820, 6160), (-9020,
    -4165, 1180), (1760, -6020, -7795)), 3, 0, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0024 : BasePool := (.node gPool8p76_pool76_part_0022
    gPool8p76_pool76_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0025 : BasePool := (.leaf ⟨((6805, 3280, 6560), (-7216,
    4595, 5188), (-1312, -8260, 5491)), 2, 3, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0026 : BasePool := (.leaf ⟨((5125, 1900, -8380), (3380,
    8525, 4000), (7900, -4880, 3725)), 2, 0, 23,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0027 : BasePool := (.node gPool8p76_pool76_part_0025
    gPool8p76_pool76_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0028 : BasePool := (.node gPool8p76_pool76_part_0024
    gPool8p76_pool76_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0029 : BasePool := (.node gPool8p76_pool76_part_0021
    gPool8p76_pool76_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0030 : BasePool := (.node gPool8p76_pool76_part_0014
    gPool8p76_pool76_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0031 : BasePool := (.leaf ⟨((6805, 6560, 3280), (1312,
    -5491, 8260), (7216,
    -5188, -4595)), 3, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0032 : BasePool := (.leaf ⟨((7015, 2530, -6670), (4462,
    -8855, 1334), (-5566,
    -3910, -7337)), 2, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0033 : BasePool := (.node gPool8p76_pool76_part_0031
    gPool8p76_pool76_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0034 : BasePool := (.leaf ⟨((7047, 6930, -1554), (-3654,
    5415, 7578), (6090,
    -4770, 6345)), 0, 2, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0035 : BasePool := (.leaf ⟨((7977, 3186, -5130), (1350,
    -9225, -3630), (-5886, 2202,
    -7785)), 0, 1, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0036 : BasePool := (.node gPool8p76_pool76_part_0034
    gPool8p76_pool76_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0037 : BasePool := (.node gPool8p76_pool76_part_0033
    gPool8p76_pool76_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0038 : BasePool := (.leaf ⟨((2871, -6570, 6978), (-2610,
    -7545, -6030),
    (9222, -90, -3879)), 0, 2, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0039 : BasePool := (.leaf ⟨((7785, -6030, 1770), (-6282,
    -7545, 1926), (174,
    -2610, -9657)), 0, 3, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0040 : BasePool := (.node gPool8p76_pool76_part_0038
    gPool8p76_pool76_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0041 : BasePool := (.leaf ⟨((4089, -8802, -2430), (-4698,
    -4311, 7710),
    (-7830, -2010, -5895)), 0, 4, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0042 : BasePool := (.leaf ⟨((-5655, 8082, 1674), (7830,
    5895, -2010),
    (-2610, 174, -9657)), 0, 6, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0043 : BasePool := (.node gPool8p76_pool76_part_0041
    gPool8p76_pool76_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0044 : BasePool := (.node gPool8p76_pool76_part_0040
    gPool8p76_pool76_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0045 : BasePool := (.node gPool8p76_pool76_part_0037
    gPool8p76_pool76_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0046 : BasePool := (.leaf ⟨((-7545, -3258, -5706),
    (3870, -9225, 150), (-5310, -2094, 8217)), 0, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0047 : BasePool := (.leaf ⟨((-9019, -1900, -3892),
    (-4292, 5125, 7444), (580, 8380, -5435)), 1, 2, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0048 : BasePool := (.node gPool8p76_pool76_part_0046
    gPool8p76_pool76_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0049 : BasePool := (.leaf ⟨((629, -5800, -8128),
    (7528, -5075, 4204), (-6560, -6380, 4045)), 1, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0050 : BasePool := (.leaf ⟨((-8077, 1760, 5636), (-1280,
    -9845, 1240), (5764, 280, 8173)), 1, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0051 : BasePool := (.node gPool8p76_pool76_part_0049
    gPool8p76_pool76_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0052 : BasePool := (.node gPool8p76_pool76_part_0048
    gPool8p76_pool76_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0053 : BasePool := (.leaf ⟨((5555, 6740, 4880),
    (-7340, 6733, -944), (-3920, -3056, 8683)), 1, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0054 : BasePool := (.leaf ⟨((-8435, -1796, -5072),
    (5380, -2675, -8000), (80, -9472, 3221)), 1, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0055 : BasePool := (.node gPool8p76_pool76_part_0053
    gPool8p76_pool76_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0056 : BasePool := (.leaf ⟨((3245, -280, -9460),
    (9400, -1067, 3256), (-1100, -9944, -83)), 1, 6, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0057 : BasePool := (.leaf ⟨((5779, 7960, -1828), (2072,
    -3595, -9104), (-7900, 4880, -3725)), 2, 2, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0058 : BasePool := (.node gPool8p76_pool76_part_0056
    gPool8p76_pool76_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0059 : BasePool := (.node gPool8p76_pool76_part_0055
    gPool8p76_pool76_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0060 : BasePool := (.node gPool8p76_pool76_part_0052
    gPool8p76_pool76_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0061 : BasePool := (.node gPool8p76_pool76_part_0045
    gPool8p76_pool76_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0062 : BasePool := (.node gPool8p76_pool76_part_0030
    gPool8p76_pool76_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0063 : BasePool := (.leaf ⟨((-883, -4960, 8644), (9920,
    395,
    1240), (-956, 8680, 4883)), 2, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0064 : BasePool := (.leaf ⟨((-4469, 4000, -8008), (-1408,
    8525, 5044), (8840, 3380, -3245)), 2, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0065 : BasePool := (.node gPool8p76_pool76_part_0063
    gPool8p76_pool76_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0066 : BasePool := (.leaf ⟨((-7795, 6020, -1760), (-4220,
    -2957, 8576), (4640, 7424, 4843)), 2, 6, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0067 : BasePool := (.leaf ⟨((-4595, 8260, -3280), (-8380,
    -2797, 4696), (2960, 4904, 8203)), 2, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0068 : BasePool := (.node gPool8p76_pool76_part_0066
    gPool8p76_pool76_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0069 : BasePool := (.node gPool8p76_pool76_part_0065
    gPool8p76_pool76_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0070 : BasePool := (.leaf ⟨((-2989, -3752, 8780), (40,
    -9205, -3920), (9548, -1136, 2765)), 3, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0071 : BasePool := (.leaf ⟨((-7531, -5408, -3760), (6560,
    -5645, -5020), (592, -6244, 7795)), 3, 1, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0072 : BasePool := (.node gPool8p76_pool76_part_0070
    gPool8p76_pool76_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0073 : BasePool := (.leaf ⟨((1861, -9820, -452), (-4652,
    -1285, 8764), (-8660, -1420, -4805)), 3, 2, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0074 : BasePool := (.leaf ⟨((-197, -7204, 6940), (6796,
    4997, 5380), (-7340, 4820, 4795)), 3, 4, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0075 : BasePool := (.node gPool8p76_pool76_part_0073
    gPool8p76_pool76_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0076 : BasePool := (.node gPool8p76_pool76_part_0072
    gPool8p76_pool76_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0077 : BasePool := (.node gPool8p76_pool76_part_0069
    gPool8p76_pool76_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0078 : BasePool := (.leaf ⟨((-9293, 224, 3700), (-3424,
    3307, -8800), (-1420, -9440,
    -2995)), 3, 4, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0079 : BasePool := (.leaf ⟨((-9995, 80, -440), (400,
    -2803,
    -9596), (-200, -9604, 2797)),
    3, 6, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0080 : BasePool := (.node gPool8p76_pool76_part_0078
    gPool8p76_pool76_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0081 : BasePool := (.leaf ⟨((1595, -7540, 6380), (9628,
    2629, 700), (-2204, 6028, 7675)),
    1, 1, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0082 : BasePool := (.leaf ⟨((2125, -9716, 1088), (5620,
    2125, 8000), (-8000, -1088, 5909)), 2, 6,
    11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0083 : BasePool := (.node gPool8p76_pool76_part_0081
    gPool8p76_pool76_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0084 : BasePool := (.node gPool8p76_pool76_part_0080
    gPool8p76_pool76_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0085 : BasePool := (.leaf ⟨((6899, 7132, 1280), (1060,
    755,
    -9920), (-7168, 6976,
    -235)), 3, 1, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0086 : BasePool := (.leaf ⟨((-3323, 8260, -4564), (140,
    -4795, -8780), (-9436, -2980,
    1477)), 2, 2, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0087 : BasePool := (.node gPool8p76_pool76_part_0085
    gPool8p76_pool76_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0088 : BasePool := (.leaf ⟨((-5771, 8000, 1672), (-928,
    -2675, 9596), (8120, 5380,
    2285)), 3, 2, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0089 : BasePool := (.leaf ⟨((9995, 200, 400), (200, 6005,
    -8000), (-400, 8000, 5995)), 2,
    0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0090 : BasePool := (.node gPool8p76_pool76_part_0088
    gPool8p76_pool76_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0091 : BasePool := (.node gPool8p76_pool76_part_0087
    gPool8p76_pool76_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0092 : BasePool := (.node gPool8p76_pool76_part_0084
    gPool8p76_pool76_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0093 : BasePool := (.node gPool8p76_pool76_part_0077
    gPool8p76_pool76_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0094 : BasePool := (.leaf ⟨((1747, -9800, -1004), (7960,
    2005, -5720),
    (5804, 200, 8147)), 1, 2, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0095 : BasePool := (.leaf ⟨((-4205, 8120, 4060), (4984,
    -1675, 8512), (7588,
    5600, -3341)), 3, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0096 : BasePool := (.node gPool8p76_pool76_part_0094
    gPool8p76_pool76_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0097 : BasePool := (.leaf ⟨((2995, 4820, -8240), (-8404,
    -2765, -4672),
    (-4528, 8320, 3221)), 3, 2, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0098 : BasePool := (.leaf ⟨((7337, 5566, -3910), (-6670,
    7015, -2530), (1334,
    4462, 8855)), 3, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0099 : BasePool := (.node gPool8p76_pool76_part_0097
    gPool8p76_pool76_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0100 : BasePool := (.node gPool8p76_pool76_part_0096
    gPool8p76_pool76_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0101 : BasePool := (.leaf ⟨((-9715, 928, 2204), (-2320,
    -1421,
    -9628), (-580, -9860, 1595)), 3, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0102 : BasePool := (.leaf ⟨((-2059, -9512, -2320), (5800,
    725, -8120),
    (7888, -3016, 5365)), 3, 1, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0103 : BasePool := (.node gPool8p76_pool76_part_0101
    gPool8p76_pool76_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0104 : BasePool := (.leaf ⟨((5655, -7470, -3510), (-7830,
    -6201,
    582), (-2610, 2418, -9351)), 0, 5, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0105 : BasePool := (.leaf ⟨((9205, 3440, -1880), (560,
    3595,
    9320),
    (3880, -8680, 3115)), 3, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0106 : BasePool := (.node gPool8p76_pool76_part_0104
    gPool8p76_pool76_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0107 : BasePool := (.node gPool8p76_pool76_part_0103
    gPool8p76_pool76_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0108 : BasePool := (.node gPool8p76_pool76_part_0100
    gPool8p76_pool76_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0109 : BasePool := (.leaf ⟨((9657, -2610, 174),
    (-1674, -5655, 8082), (-2010, -7830, -5895)), 0, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0110 : BasePool := (.leaf ⟨((-2199, 6282, 7470),
    (7218, 6201, -3090), (-6570, 4710, -5895)), 0, 4, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0111 : BasePool := (.node gPool8p76_pool76_part_0109
    gPool8p76_pool76_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0112 : BasePool := (.leaf ⟨((-2745, -3630,
    8910), (-8250, -3879, -4122), (4950, -8478, -1929)), 0, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0113 : BasePool := (.leaf ⟨((3851, -9232,
    200), (-3280, -1165, 9380), (-8632, -3676, -3475)), 1, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0114 : BasePool := (.node gPool8p76_pool76_part_0112
    gPool8p76_pool76_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0115 : BasePool := (.node gPool8p76_pool76_part_0111
    gPool8p76_pool76_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0116 : BasePool := (.leaf ⟨((-9019, -3892, -1900), (-580,
    5435, -8380), (4292, -7444, -5125)), 1, 1, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0117 : BasePool := (.leaf ⟨((6707, 20, 7424), (2540,
    9395,
    -2320), (-6976, 3440, 6293)), 1, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0118 : BasePool := (.node gPool8p76_pool76_part_0116
    gPool8p76_pool76_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0119 : BasePool := (.leaf ⟨((-1675, 8120, 5600), (4984,
    -4205, 7588), (8512, 4060, -3341)), 1, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0120 : BasePool := (.leaf ⟨((-9101, 3868, -1520), (2020,
    7315, 6520), (3632, 5624, -7435)), 1, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0121 : BasePool := (.node gPool8p76_pool76_part_0119
    gPool8p76_pool76_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0122 : BasePool := (.node gPool8p76_pool76_part_0118
    gPool8p76_pool76_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0123 : BasePool := (.node gPool8p76_pool76_part_0115
    gPool8p76_pool76_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0124 : BasePool := (.node gPool8p76_pool76_part_0108
    gPool8p76_pool76_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0125 : BasePool := (.node gPool8p76_pool76_part_0093
    gPool8p76_pool76_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0126 : BasePool := (.node gPool8p76_pool76_part_0062
    gPool8p76_pool76_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0127 : BasePool := (.leaf ⟨((-133, -4156, -9100), (5644,
    7483, -3500), (8260,
    -5180, 2245)), 1, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0128 : BasePool := (.leaf ⟨((-8077, 5636, 1760), (5764,
    8173, 280), (-1280, 1240,
    -9845)), 1, 4, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0129 : BasePool := (.node gPool8p76_pool76_part_0127
    gPool8p76_pool76_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0130 : BasePool := (.leaf ⟨((-6035, -6248, -4964), (7480,
    -2261, -6248), (2780,
    -7480, 6035)), 1, 5, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0131 : BasePool := (.leaf ⟨((5555, 4880, 6740), (-3920,
    8683, -3056), (-7340, -944,
    6733)), 1, 5, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0132 : BasePool := (.node gPool8p76_pool76_part_0130
    gPool8p76_pool76_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0133 : BasePool := (.node gPool8p76_pool76_part_0129
    gPool8p76_pool76_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0134 : BasePool := (.leaf ⟨((5165, 7832, 3476), (-7480,
    6101, -2632),
    (-4180, -1240, 9005)), 1, 5, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0135 : BasePool := (.leaf ⟨((-7675, 3500, 5380), (-3268,
    -9349, 1420),
    (5524, -668, 8315)), 2, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0136 : BasePool := (.node gPool8p76_pool76_part_0134
    gPool8p76_pool76_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0137 : BasePool := (.leaf ⟨((8555, 4640, 2320), (-2848,
    461,
    9580),
    (4336, -8852, 1715)), 2, 1, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0138 : BasePool := (.leaf ⟨((3539, 1352, -9260), (8120,
    -5365, 2320), (-4652,
    -8336, -2995)), 2, 1, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0139 : BasePool := (.node gPool8p76_pool76_part_0137
    gPool8p76_pool76_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0140 : BasePool := (.node gPool8p76_pool76_part_0136
    gPool8p76_pool76_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0141 : BasePool := (.node gPool8p76_pool76_part_0133
    gPool8p76_pool76_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0142 : BasePool := (.leaf ⟨((-7531, -3760, -5408), (592,
    7795, -6244), (6560, -5020, -5645)), 2, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0143 : BasePool := (.leaf ⟨((1595, -9820, 1060), (-8236,
    -1915, -5348), (5452, -20, -8389)), 2, 2, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0144 : BasePool := (.node gPool8p76_pool76_part_0142
    gPool8p76_pool76_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0145 : BasePool := (.leaf ⟨((-2989, 8780, -3752),
    (9548, 2765, -1136), (40, -3920, -9205)), 2, 2, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0146 : BasePool := (.leaf ⟨((9205, 3880, 560), (-1624,
    5075, -8468), (-3568, 7700, 5299)), 2, 3, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0147 : BasePool := (.node gPool8p76_pool76_part_0145
    gPool8p76_pool76_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0148 : BasePool := (.node gPool8p76_pool76_part_0144
    gPool8p76_pool76_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0149 : BasePool := (.leaf ⟨((-9995, -440, 80),
    (-200, 2797, -9604), (400, -9596, -2803)), 2, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0150 : BasePool := (.leaf ⟨((-8845, -580, -4640), (-4540,
    3443, 8224), (1120, 9376, -3307)), 2, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0151 : BasePool := (.node gPool8p76_pool76_part_0149
    gPool8p76_pool76_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0152 : BasePool := (.leaf ⟨((8005, -5356, -2708), (4420,
    8315, -3380), (4060, 1508, 9019)), 3, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0153 : BasePool := (.leaf ⟨((2555, -9572, -1396), (-9460,
    -2171,
    -2428), (2020, 1940, -9605)), 3, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0154 : BasePool := (.node gPool8p76_pool76_part_0152
    gPool8p76_pool76_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0155 : BasePool := (.node gPool8p76_pool76_part_0151
    gPool8p76_pool76_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0156 : BasePool := (.node gPool8p76_pool76_part_0148
    gPool8p76_pool76_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0157 : BasePool := (.node gPool8p76_pool76_part_0141
    gPool8p76_pool76_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0158 : BasePool := (.leaf ⟨((-4595,
    -3280, 8260), (2960, 8203, 4904), (-8380, 4696, -2797)), 3, 5, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0159 : BasePool := (.leaf ⟨((-7795, -1760,
    6020), (4640, 4843, 7424), (-4220, 8576, -2957)), 3, 5, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0160 : BasePool := (.node gPool8p76_pool76_part_0158
    gPool8p76_pool76_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0161 : BasePool := (.leaf ⟨((-8645, -52,
    -5036), (4540, -4411, -7748), (-2180, -8980, 3835)), 3, 5, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0162 : BasePool := (.leaf ⟨((5075, 7700,
    -3880), (6380, -325, 7700), (5800, -6380, -5075)), 1, 0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0163 : BasePool := (.node gPool8p76_pool76_part_0161
    gPool8p76_pool76_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0164 : BasePool := (.node gPool8p76_pool76_part_0160
    gPool8p76_pool76_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0165 : BasePool := (.leaf ⟨((1305, 9810, -1470), (7830,
    -1929, -5922), (-6090, -378, -7929)), 0, 5, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0166 : BasePool := (.leaf ⟨((2125, 1088, -9716), (-8000,
    5909, -1088), (5620, 8000, 2125)), 3, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0167 : BasePool := (.node gPool8p76_pool76_part_0165
    gPool8p76_pool76_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0168 : BasePool := (.leaf ⟨((-5075, 2900, -8120), (-7252,
    3661, 5840), (4664, 8848, 245)), 3, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0169 : BasePool := (.leaf ⟨((7641, -2010, 6138), (-5790,
    -6345, 5130), (2862, -7470, -6009)), 0, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0170 : BasePool := (.node gPool8p76_pool76_part_0168
    gPool8p76_pool76_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0171 : BasePool := (.node gPool8p76_pool76_part_0167
    gPool8p76_pool76_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0172 : BasePool := (.node gPool8p76_pool76_part_0164
    gPool8p76_pool76_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0173 : BasePool := (.leaf ⟨((1747, -1004, -9800), (-5804,
    -8147, -200), (-7960, 5720, -2005)), 1,
    1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0174 : BasePool := (.leaf ⟨((2995, -8240, 4820), (4528,
    -3221, -8320), (8404, 4672, 2765)), 2, 1, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0175 : BasePool := (.node gPool8p76_pool76_part_0173
    gPool8p76_pool76_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0176 : BasePool := (.leaf ⟨((7047, 6846, -1890), (6090,
    -4455, 6570), (3654, -5778, -7305)), 0, 1,
    21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0177 : BasePool := (.leaf ⟨((-2985, -9306, 2142), (-6930,
    567, -7194), (6570, -3630, -6615)), 0, 5, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0178 : BasePool := (.node gPool8p76_pool76_part_0176
    gPool8p76_pool76_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0179 : BasePool := (.node gPool8p76_pool76_part_0175
    gPool8p76_pool76_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0180 : BasePool := (.leaf ⟨((-5771, 1672, 8000), (-8120,
    -2285, -5380), (928, -9596, 2675)),
    2, 1, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0181 : BasePool := (.leaf ⟨((9867, -1656, 0), (1656,
    9867,
    0), (0, 0, 10005)), 0, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0182 : BasePool := (.node gPool8p76_pool76_part_0180
    gPool8p76_pool76_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0183 : BasePool := (.leaf ⟨((-8845, 3364, 3248), (580,
    7685,
    -6380), (-4640, -5452, -6989)), 3, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0184 : BasePool := (.leaf ⟨((7015, 6026, -3818), (230,
    -5543, -8326), (-7130, 5750, -4025)), 3, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0185 : BasePool := (.node gPool8p76_pool76_part_0183
    gPool8p76_pool76_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0186 : BasePool := (.node gPool8p76_pool76_part_0182
    gPool8p76_pool76_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0187 : BasePool := (.node gPool8p76_pool76_part_0179
    gPool8p76_pool76_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0188 : BasePool := (.node gPool8p76_pool76_part_0172
    gPool8p76_pool76_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0189 : BasePool := (.node gPool8p76_pool76_part_0157
    gPool8p76_pool76_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0190 : BasePool := (.leaf ⟨((-9545, 2530, 1610), (-1058,
    2185, -9706), (-2806, -9430,
    -1817)), 2, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0191 : BasePool := (.leaf ⟨((8845, -1120, -4540), (2320,
    9485, 2180), (4060, -2980,
    8645)), 4, 0, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0192 : BasePool := (.node gPool8p76_pool76_part_0190
    gPool8p76_pool76_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0193 : BasePool := (.leaf ⟨((-8645, -2180, 4540), (2980,
    -9485, 1120), (4060, 2320,
    8845)), 1, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0194 : BasePool := (.leaf ⟨((9605, 2020, -1940), (2780,
    -6035, 7480), (340, -7720, -6355)),
    4, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0195 : BasePool := (.node gPool8p76_pool76_part_0193
    gPool8p76_pool76_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0196 : BasePool := (.node gPool8p76_pool76_part_0192
    gPool8p76_pool76_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0197 : BasePool := (.leaf ⟨((725, -8120, 5800), (9800,
    1675,
    1120), (-1880, 5600,
    8075)), 4, 0, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0198 : BasePool := (.leaf ⟨((-8649, -2418, -4410),
    (-2982,
    -4599, 8370), (-4050, 8550,
    3255)), 0, 4, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0199 : BasePool := (.node gPool8p76_pool76_part_0197
    gPool8p76_pool76_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0200 : BasePool := (.leaf ⟨((1305, -7062, 6966), (9570,
    2745, 990), (-2610, 6534,
    7113)), 0, 6, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0201 : BasePool := (.leaf ⟨((5755, -8060, -1420), (-260,
    1555, -9880), (8180, 5720, 685)),
    2, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0202 : BasePool := (.node gPool8p76_pool76_part_0200
    gPool8p76_pool76_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0203 : BasePool := (.node gPool8p76_pool76_part_0199
    gPool8p76_pool76_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0204 : BasePool := (.node gPool8p76_pool76_part_0196
    gPool8p76_pool76_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0205 : BasePool := (.leaf ⟨((3225, -9450, 630), (5166,
    2313,
    8250), (-7938,
    -2334, 5625)), 0, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0206 : BasePool := (.leaf ⟨((5817, -7506, -3150), (-6570,
    -6615, 3630), (-4806,
    -42, -8775)), 0, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0207 : BasePool := (.node gPool8p76_pool76_part_0205
    gPool8p76_pool76_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0208 : BasePool := (.leaf ⟨((-5481, -5742, -6090), (7542,
    -231, -6570),
    (3630, -8190, 4455)), 0, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0209 : BasePool := (.leaf ⟨((2745, -8910, 3630), (-9306,
    -3417, -1350),
    (2442, -3006, -9225)), 0, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0210 : BasePool := (.node gPool8p76_pool76_part_0208
    gPool8p76_pool76_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0211 : BasePool := (.node gPool8p76_pool76_part_0207
    gPool8p76_pool76_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0212 : BasePool := (.leaf ⟨((2631, -9558, -1350), (-9342,
    -2169, -2850), (2430, 2010, -9495)), 0, 4, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0213 : BasePool := (.leaf ⟨((5415, 2682, 7974), (-7470,
    5895,
    3090), (-3870, -7626, 5193)), 0, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0214 : BasePool := (.node gPool8p76_pool76_part_0212
    gPool8p76_pool76_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0215 : BasePool := (.leaf ⟨((725, -9800, 1880), (-8120,
    -1675, -5600), (5800, -1120, -8075)), 3, 0, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0216 : BasePool := (.leaf ⟨((-8649, -4410, -2418),
    (-4050,
    3255, 8550), (-2982, 8370, -4599)), 0, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0217 : BasePool := (.node gPool8p76_pool76_part_0215
    gPool8p76_pool76_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0218 : BasePool := (.node gPool8p76_pool76_part_0214
    gPool8p76_pool76_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0219 : BasePool := (.node gPool8p76_pool76_part_0211
    gPool8p76_pool76_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0220 : BasePool := (.node gPool8p76_pool76_part_0204
    gPool8p76_pool76_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0221 : BasePool := (.leaf ⟨((3609, -9330, -162), (1770,
    855,
    -9810), (9162, 3510, 1959)), 0, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0222 : BasePool := (.leaf ⟨((9657,
    2610, 174), (-1926, 7545, -6282), (-1770, 6030, 7785)), 0, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0223 : BasePool := (.node gPool8p76_pool76_part_0221
    gPool8p76_pool76_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0224 : BasePool := (.leaf ⟨((3303,
    -6954, 6390), (-7710, -5895, -2430), (5454, -4122, -7305)), 0, 4, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0225 : BasePool := (.leaf ⟨((-7545,
    -3870, 5310), (-6390, 2439, -7302), (1530, -8898, -4311)), 0, 6, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0226 : BasePool := (.node gPool8p76_pool76_part_0224
    gPool8p76_pool76_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0227 : BasePool := (.node gPool8p76_pool76_part_0223
    gPool8p76_pool76_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0228 : BasePool := (.leaf ⟨((2605, -4360, 8620), (-1240,
    -9005, -4180), (9580, 20, -2885)), 3, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0229 : BasePool := (.leaf ⟨((-3725, 7900, -4880), (1828,
    5779, 7960), (9104, 2072, -3595)), 1, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0230 : BasePool := (.node gPool8p76_pool76_part_0228
    gPool8p76_pool76_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0231 : BasePool := (.leaf ⟨((1861, -452, 9820), (8660,
    4805,
    -1420), (-4652, 8764, 1285)), 1, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0232 : BasePool := (.leaf ⟨((7661, 6248, -1540), (5720,
    -5515, 6080), (2948, -5536, -7795)), 1, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0233 : BasePool := (.node gPool8p76_pool76_part_0231
    gPool8p76_pool76_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0234 : BasePool := (.node gPool8p76_pool76_part_0230
    gPool8p76_pool76_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0235 : BasePool := (.node gPool8p76_pool76_part_0227
    gPool8p76_pool76_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0236 : BasePool := (.leaf ⟨((7315, 6520, 2020), (-5624,
    7435, -3632), (-3868, 1520, 9101)), 1, 2,
    9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0237 : BasePool := (.leaf ⟨((-7685, 580, -6380), (1324,
    -9605, -2468), (-6268, -2740, 7301)), 1, 2, 20,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0238 : BasePool := (.node gPool8p76_pool76_part_0236
    gPool8p76_pool76_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0239 : BasePool := (.leaf ⟨((-3115, 6920, -6520), (-9496,
    -2605, 1772), (-472, 6740, 7379)), 1, 2,
    22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0240 : BasePool := (.leaf ⟨((-8051, 4960, 3268), (-3968,
    -395, -9176), (-4420, -8680, 2285)), 1, 3, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0241 : BasePool := (.node gPool8p76_pool76_part_0239
    gPool8p76_pool76_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0242 : BasePool := (.node gPool8p76_pool76_part_0238
    gPool8p76_pool76_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0243 : BasePool := (.leaf ⟨((-7381, 5720, -3592), (4792,
    685, -8756), (-4760, -8180, -3245)),
    1, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0244 : BasePool := (.leaf ⟨((-7829, 1120, -6128), (3872,
    -6835, -6196), (-4880, -7220, 4915)), 1, 3,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0245 : BasePool := (.node gPool8p76_pool76_part_0243
    gPool8p76_pool76_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0246 : BasePool := (.leaf ⟨((-9349, -1420, -3268), (668,
    8315, -5524), (3500, -5380, -7675)), 1,
    3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0247 : BasePool := (.leaf ⟨((2171, -9460, -2428), (-9572,
    -2555, 1396), (-1940, 2020, -9605)), 1, 3,
    14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0248 : BasePool := (.node gPool8p76_pool76_part_0246
    gPool8p76_pool76_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0249 : BasePool := (.node gPool8p76_pool76_part_0245
    gPool8p76_pool76_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0250 : BasePool := (.node gPool8p76_pool76_part_0242
    gPool8p76_pool76_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0251 : BasePool := (.node gPool8p76_pool76_part_0235
    gPool8p76_pool76_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0252 : BasePool := (.node gPool8p76_pool76_part_0220
    gPool8p76_pool76_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0253 : BasePool := (.node gPool8p76_pool76_part_0189
    gPool8p76_pool76_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0254 : BasePool := (.node gPool8p76_pool76_part_0126
    gPool8p76_pool76_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0255 : BasePool := (.leaf ⟨((-8851, -3832,
    2660), (-4040, 3445, -8480), (2332, -8576, -4595)), 1, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0256 : BasePool := (.leaf ⟨((-3973, 3164,
    -8620), (-9164, -773, 3940), (580, 9460, 3205)), 1, 4, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0257 : BasePool := (.node gPool8p76_pool76_part_0255
    gPool8p76_pool76_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0258 : BasePool := (.leaf ⟨((-3443, 6724,
    -6560), (6724, 6643, 3280), (6560, -3280, -6805)), 1, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0259 : BasePool := (.leaf ⟨((-3605, 9040, 2320),
    (9328, 3571, 580), (-304, 2372, -9715)), 1, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0260 : BasePool := (.node gPool8p76_pool76_part_0258
    gPool8p76_pool76_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0261 : BasePool := (.node gPool8p76_pool76_part_0257
    gPool8p76_pool76_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0262 : BasePool := (.leaf ⟨((1669, -8492,
    5020), (-9860, -1595, 580), (308, -5044, -8635)), 1, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0263 : BasePool := (.leaf ⟨((-8051, 3268, 4960),
    (-4420, 2285, -8680), (-3968, -9176, -395)), 1, 4, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0264 : BasePool := (.node gPool8p76_pool76_part_0262
    gPool8p76_pool76_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0265 : BasePool := (.leaf ⟨((-3205, -2092,
    -9244), (3940, 8581, -3308), (8620, -4700, -1925)), 1, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0266 : BasePool := (.leaf ⟨((-7405, 4220, 5240),
    (6460, 6637, 3784), (-1880, 6184, -7637)), 1, 6, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0267 : BasePool := (.node gPool8p76_pool76_part_0265
    gPool8p76_pool76_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0268 : BasePool := (.node gPool8p76_pool76_part_0264
    gPool8p76_pool76_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0269 : BasePool := (.node gPool8p76_pool76_part_0261
    gPool8p76_pool76_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0270 : BasePool := (.leaf ⟨((-8005, 1100, 5900), (-2660,
    -9467, -1844), (5380, -3044, 7867)), 1, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0271 : BasePool := (.leaf ⟨((-3725, 1828, -9104), (7900,
    5779, -2072), (4880, -7960, -3595)), 1, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0272 : BasePool := (.node gPool8p76_pool76_part_0270
    gPool8p76_pool76_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0273 : BasePool := (.leaf ⟨((2245, -9716, -812), (-9380,
    -1925, -2900), (2660, 1412, -9541)), 1, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0274 : BasePool := (.leaf ⟨((-7675, -2068, -6076), (3100,
    7099, -6332), (5620, -6740, -4805)), 1, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0275 : BasePool := (.node gPool8p76_pool76_part_0273
    gPool8p76_pool76_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0276 : BasePool := (.node gPool8p76_pool76_part_0272
    gPool8p76_pool76_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0277 : BasePool := (.leaf ⟨((-4205, 8932, 1624), (-2660,
    499, -9632), (-8680, -4480, 2165)), 1, 6,
    19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0278 : BasePool := (.leaf ⟨((-8917, -4360, -1256),
    (-3160,
    7955, -5180), (3256, -4220, -8467)), 2, 2, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0279 : BasePool := (.node gPool8p76_pool76_part_0277
    gPool8p76_pool76_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0280 : BasePool := (.leaf ⟨((9211, 3700, -1252), (-3748,
    9275, -164), (1100, 620, 9925)), 2, 2, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0281 : BasePool := (.leaf ⟨((9227, 2600, -2864), (-1240,
    9005, 4180), (3664, -3500, 8627)), 2, 2, 6,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0282 : BasePool := (.node gPool8p76_pool76_part_0280
    gPool8p76_pool76_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0283 : BasePool := (.node gPool8p76_pool76_part_0279
    gPool8p76_pool76_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0284 : BasePool := (.node gPool8p76_pool76_part_0276
    gPool8p76_pool76_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0285 : BasePool := (.node gPool8p76_pool76_part_0269
    gPool8p76_pool76_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0286 : BasePool := (.leaf ⟨((3277, -8000, 5036), (4640,
    6005, 6520), (-8236,
    200, 5677)), 2, 2, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0287 : BasePool := (.leaf ⟨((-5611, 7280, 3952), (-6448,
    -6835, 3436), (5200, -620,
    8525)), 2, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0288 : BasePool := (.node gPool8p76_pool76_part_0286
    gPool8p76_pool76_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0289 : BasePool := (.leaf ⟨((-2885, -20, -9580), (9404,
    -1915, -2828), (-1828,
    -9820, 571)), 2, 2, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0290 : BasePool := (.leaf ⟨((4915, -7220, 4880), (6196,
    6835, 3872), (-6128, 1120,
    7829)), 2, 3, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0291 : BasePool := (.node gPool8p76_pool76_part_0289
    gPool8p76_pool76_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0292 : BasePool := (.node gPool8p76_pool76_part_0288
    gPool8p76_pool76_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0293 : BasePool := (.leaf ⟨((-8149, -5800, 232), (3832,
    -5075, 7724),
    (-4360, 6380, 6355)), 2, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0294 : BasePool := (.leaf ⟨((6157, -7580, -2176), (2660,
    4595, -8480), (7424,
    4640, 4843)), 2, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0295 : BasePool := (.node gPool8p76_pool76_part_0293
    gPool8p76_pool76_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0296 : BasePool := (.leaf ⟨((2285, -8680, 4420), (9176,
    395,
    -3968), (3268,
    4960, 8051)), 2, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0297 : BasePool := (.leaf ⟨((-5419, 200, -8408), (7192,
    -5075, -4756), (-4360,
    -8620, 2605)), 2, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0298 : BasePool := (.node gPool8p76_pool76_part_0296
    gPool8p76_pool76_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0299 : BasePool := (.node gPool8p76_pool76_part_0295
    gPool8p76_pool76_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0300 : BasePool := (.node gPool8p76_pool76_part_0292
    gPool8p76_pool76_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0301 : BasePool := (.leaf ⟨((-2797, 7160, -6404), (1960,
    6955, 6920), (9404, 680, -3347)), 2, 3, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0302 : BasePool := (.leaf ⟨((8149, 4360, -3832), (-232,
    -6355,
    -7724), (-5800, 6380, -5075)), 2, 3, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0303 : BasePool := (.node gPool8p76_pool76_part_0301
    gPool8p76_pool76_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0304 : BasePool := (.leaf ⟨((7795, 3940, 4880), (4708,
    -8819, -400), (4144, 2608, -8725)), 2, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0305 : BasePool := (.leaf ⟨((-6349, -3568, -6860),
    (-5840,
    -3605, 7280), (-5068, 8624, 205)), 2, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0306 : BasePool := (.node gPool8p76_pool76_part_0304
    gPool8p76_pool76_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0307 : BasePool := (.node gPool8p76_pool76_part_0303
    gPool8p76_pool76_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0308 : BasePool := (.leaf ⟨((-8725, -400,
    -4880), (-2608, 8819, 3940), (4144, 4708, -7795)), 2, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0309 : BasePool := (.leaf ⟨((8555, 1760,
    -4880), (-928, 9779, 1900), (5104, -1172, 8525)), 2, 4, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0310 : BasePool := (.node gPool8p76_pool76_part_0308
    gPool8p76_pool76_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0311 : BasePool := (.leaf ⟨((-9349,
    -3268, 1420), (3500, -7675, 5380), (-668, 5524, 8315)), 2, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0312 : BasePool := (.leaf ⟨((-9989, -548,
    140), (-140, 4795, 8780), (-548, 8764, -4795)), 2, 4, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0313 : BasePool := (.node gPool8p76_pool76_part_0311
    gPool8p76_pool76_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0314 : BasePool := (.node gPool8p76_pool76_part_0310
    gPool8p76_pool76_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0315 : BasePool := (.node gPool8p76_pool76_part_0307
    gPool8p76_pool76_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0316 : BasePool := (.node gPool8p76_pool76_part_0300
    gPool8p76_pool76_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0317 : BasePool := (.node gPool8p76_pool76_part_0285
    gPool8p76_pool76_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0318 : BasePool := (.leaf ⟨((8525, -4756, -2192), (-620,
    -5075, 8600), (-5200, -7192, -4619)), 2,
    6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0319 : BasePool := (.leaf ⟨((-4045, 3980, -8240), (1420,
    -8627, -4864), (-9040, -3136, 2923)), 2, 6, 1,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0320 : BasePool := (.node gPool8p76_pool76_part_0318
    gPool8p76_pool76_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0321 : BasePool := (.leaf ⟨((1555, -2684, 9512), (-2180,
    -9485, -2320), (9640, -1712, -2059)), 2, 6,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0322 : BasePool := (.leaf ⟨((-9275, -164, -3748), (-620,
    9925, 1100), (3700, 1252, -9211)), 2, 6, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0323 : BasePool := (.node gPool8p76_pool76_part_0321
    gPool8p76_pool76_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0324 : BasePool := (.node gPool8p76_pool76_part_0320
    gPool8p76_pool76_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0325 : BasePool := (.leaf ⟨((-3445, 7160, -6080), (-4040,
    4717, 7844), (8480, 5156, 1267)),
    2, 6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0326 : BasePool := (.leaf ⟨((2059, -7888, 5800), (-4880,
    -5965, -6380), (8488, -1516, -5075)), 3,
    1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0327 : BasePool := (.node gPool8p76_pool76_part_0325
    gPool8p76_pool76_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0328 : BasePool := (.leaf ⟨((7675, 3500, 5380), (-4388,
    -3259, 8380), (4684, -8788, -965)), 3,
    1, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0329 : BasePool := (.leaf ⟨((1925, -2900, 9380), (-1412,
    -9541, -2660), (9716, -812, -2245)), 3, 1, 7,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0330 : BasePool := (.node gPool8p76_pool76_part_0328
    gPool8p76_pool76_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0331 : BasePool := (.node gPool8p76_pool76_part_0327
    gPool8p76_pool76_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0332 : BasePool := (.node gPool8p76_pool76_part_0324
    gPool8p76_pool76_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0333 : BasePool := (.leaf ⟨((5075, 5800, 6380), (-3832,
    8149, -4360), (-7724, -232,
    6355)), 3, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0334 : BasePool := (.leaf ⟨((7445, 4960, -4480), (608,
    -7181, -6940), (-6656, 4892, -5645)),
    3, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0335 : BasePool := (.node gPool8p76_pool76_part_0333
    gPool8p76_pool76_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0336 : BasePool := (.leaf ⟨((-5125, 6700, -5380), (-8572,
    -4421, 2660), (-596, 5972,
    8005)), 3, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0337 : BasePool := (.leaf ⟨((-9485, -2980, 1120), (548,
    1939, 9800), (-3136, 9352,
    -1675)), 3, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0338 : BasePool := (.node gPool8p76_pool76_part_0336
    gPool8p76_pool76_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0339 : BasePool := (.node gPool8p76_pool76_part_0335
    gPool8p76_pool76_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0340 : BasePool := (.leaf ⟨((3307, -3424, 8800), (224,
    -9293, -3700),
    (9440, 1420, -2995)), 3, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0341 : BasePool := (.leaf ⟨((-6637, 3784, -6460), (-6184,
    -7637, 1880),
    (-4220, 5240, 7405)), 3, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0342 : BasePool := (.node gPool8p76_pool76_part_0340
    gPool8p76_pool76_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0343 : BasePool := (.leaf ⟨((3443, 4924, 8000), (-7876,
    6157, -400),
    (-5120, -6160, 5995)), 3, 1, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0344 : BasePool := (.leaf ⟨((7685, 5020, 3980), (-4756,
    8635, -1708),
    (-4292, -580, 9019)), 3, 2, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0345 : BasePool := (.node gPool8p76_pool76_part_0343
    gPool8p76_pool76_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0346 : BasePool := (.node gPool8p76_pool76_part_0342
    gPool8p76_pool76_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0347 : BasePool := (.node gPool8p76_pool76_part_0339
    gPool8p76_pool76_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0348 : BasePool := (.node gPool8p76_pool76_part_0332
    gPool8p76_pool76_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0349 : BasePool := (.leaf ⟨((-5995, -5120,
    -6160), (2624, -8525, 4532), (-7568, 1100, 6451)), 3, 2, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0350 : BasePool := (.leaf ⟨((-7987, 340,
    -6016), (4820, 6355, -6040), (3616, -7720, -5237)), 3, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0351 : BasePool := (.node gPool8p76_pool76_part_0349
    gPool8p76_pool76_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0352 : BasePool := (.leaf ⟨((1477,
    -2980, 9436), (8780, 4795, 140), (-4564, 8260, 3323)), 3, 2, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0353 : BasePool := (.leaf ⟨((469, 9320,
    -3608), (-9992, 365, -356), (-200, 3620, 9325)), 3, 2, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0354 : BasePool := (.node gPool8p76_pool76_part_0352
    gPool8p76_pool76_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0355 : BasePool := (.node gPool8p76_pool76_part_0351
    gPool8p76_pool76_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0356 : BasePool := (.leaf ⟨((8837,
    4684, 260), (-2884, 4987, 8180), (3700, -7300, 5755)), 3, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0357 : BasePool := (.leaf ⟨((365, -3620,
    9320), (9692, 2419, 560), (-2456, 9008, 3595)), 3, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0358 : BasePool := (.node gPool8p76_pool76_part_0356
    gPool8p76_pool76_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0359 : BasePool := (.leaf ⟨((-5075, 8600,
    -620), (7192, 4619, 5200), (4756, 2192, -8525)), 3, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0360 : BasePool := (.leaf ⟨((-7085, 4280, 5620),
    (5288, 8491, 200), (-4684, 3112, -8275)), 3, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0361 : BasePool := (.node gPool8p76_pool76_part_0359
    gPool8p76_pool76_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0362 : BasePool := (.node gPool8p76_pool76_part_0358
    gPool8p76_pool76_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0363 : BasePool := (.node gPool8p76_pool76_part_0355
    gPool8p76_pool76_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0364 : BasePool := (.leaf ⟨((-4997, 4796, -7220), (4204,
    -5947, -6860), (-7580, -6460, 955)), 3, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0365 : BasePool := (.leaf ⟨((10003, -4, -200), (-4, 9997,
    -400), (200, 400, 9995)), 3, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0366 : BasePool := (.node gPool8p76_pool76_part_0364
    gPool8p76_pool76_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0367 : BasePool := (.leaf ⟨((1301, -8768, 4640), (-9920,
    -1165, 580), (32, -4676, -8845)), 3, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0368 : BasePool := (.leaf ⟨((-5645, 7748, -2864), (8260,
    5261, -2048), (-80, -3520, -9365)), 3, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0369 : BasePool := (.node gPool8p76_pool76_part_0367
    gPool8p76_pool76_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0370 : BasePool := (.node gPool8p76_pool76_part_0366
    gPool8p76_pool76_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0371 : BasePool := (.leaf ⟨((-1595, 6740, -7220), (580,
    -7237, -6884), (-9860, -1516, 763)), 3, 6, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0372 : BasePool := (.leaf ⟨((8315, -5156, -2092), (4820,
    4795, 7340), (-2780, -7108, 6469)), 3, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0373 : BasePool := (.node gPool8p76_pool76_part_0371
    gPool8p76_pool76_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0374 : BasePool := (.leaf ⟨((7405, -6520, 1660), (4040,
    6283, 6656), (-5380, -4256, 7283)), 3, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0375 : BasePool := (.leaf ⟨((-8435, 4256, 3292), (-4480,
    -2165, -8680), (-2980, -8792, 3731)), 3, 6, 13,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0376 : BasePool := (.node gPool8p76_pool76_part_0374
    gPool8p76_pool76_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0377 : BasePool := (.node gPool8p76_pool76_part_0373
    gPool8p76_pool76_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0378 : BasePool := (.node gPool8p76_pool76_part_0370
    gPool8p76_pool76_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0379 : BasePool := (.node gPool8p76_pool76_part_0363
    gPool8p76_pool76_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0380 : BasePool := (.node gPool8p76_pool76_part_0348
    gPool8p76_pool76_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0381 : BasePool := (.node gPool8p76_pool76_part_0317
    gPool8p76_pool76_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0382 : BasePool := (.leaf ⟨((9355, -3520, -440), (-1760,
    -5683, 8044), (-3080, -7444, -5933)), 3, 6, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0383 : BasePool := (.leaf ⟨((5755, 2540, 7780), (-7300,
    5893, 3476), (-3700, -7676, 5243)), 3, 6, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0384 : BasePool := (.node gPool8p76_pool76_part_0382
    gPool8p76_pool76_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0385 : BasePool := (.leaf ⟨((-7685, -3364, 5452),
    (-3980, -4165, -8180), (5020, -8452, 1861)), 3, 6, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0386 : BasePool := (.leaf ⟨((-8315, -1420, -5380),
    (668, 9349, -3500), (5524, -3268, -7675)), 4, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0387 : BasePool := (.node gPool8p76_pool76_part_0385
    gPool8p76_pool76_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0388 : BasePool := (.node gPool8p76_pool76_part_0384
    gPool8p76_pool76_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0389 : BasePool := (.leaf ⟨((-9083,
    -3244, 2660), (-356, 6917, 7220), (-4180, 6460, -6395)), 4, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0390 : BasePool := (.leaf ⟨((2677, -2464,
    9320), (-64, -9677, -2540), (9640, 620, -2605)), 4, 1, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0391 : BasePool := (.node gPool8p76_pool76_part_0389
    gPool8p76_pool76_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0392 : BasePool := (.leaf ⟨((7157, -1520,
    -6824), (6800, -755, 7300), (-1624, -9860, 493)), 4, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0393 : BasePool := (.leaf ⟨((-6469, -2780, 7108),
    (-2092, -8315, -5156), (7340, -4820, 4795)), 4, 2, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0394 : BasePool := (.node gPool8p76_pool76_part_0392
    gPool8p76_pool76_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0395 : BasePool := (.node gPool8p76_pool76_part_0391
    gPool8p76_pool76_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0396 : BasePool := (.node gPool8p76_pool76_part_0388
    gPool8p76_pool76_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0397 : BasePool := (.leaf ⟨((9677, 2320, 1036), (-1520,
    8555, -4960), (-2036, 4640, 8627)), 4, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0398 : BasePool := (.leaf ⟨((-8725, -4880, 400), (4144,
    -7795, -4708), (2608, -3940, 8819)), 4, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0399 : BasePool := (.node gPool8p76_pool76_part_0397
    gPool8p76_pool76_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0400 : BasePool := (.leaf ⟨((-6061, 5800, 5452), (7048,
    725,
    7064), (3700, 8120, -4525)), 4, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0401 : BasePool := (.leaf ⟨((5555, 3520, 7540), (2464,
    -9355, 2552), (7948, 440, -6061)), 4, 2, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0402 : BasePool := (.node gPool8p76_pool76_part_0400
    gPool8p76_pool76_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0403 : BasePool := (.node gPool8p76_pool76_part_0399
    gPool8p76_pool76_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0404 : BasePool := (.leaf ⟨((-8723, -4840, 764), (4360,
    -6955, 5720), (-2236, 5320, 8173)), 4, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0405 : BasePool := (.leaf ⟨((-4091, 6500, -6412), (-8588,
    -5125, 284), (-3100, 5620, 7675)), 4, 3, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0406 : BasePool := (.node gPool8p76_pool76_part_0404
    gPool8p76_pool76_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0407 : BasePool := (.leaf ⟨((2699, -8000, 5368), (9632,
    2125, -1676), (200, 5620, 8275)), 4, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0408 : BasePool := (.leaf ⟨((-1613, 4640, -8716), (-1760,
    8555, 4880), (9716, 2320, -563)), 4, 3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0409 : BasePool := (.node gPool8p76_pool76_part_0407
    gPool8p76_pool76_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0410 : BasePool := (.node gPool8p76_pool76_part_0406
    gPool8p76_pool76_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0411 : BasePool := (.node gPool8p76_pool76_part_0403
    gPool8p76_pool76_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0412 : BasePool := (.node gPool8p76_pool76_part_0396
    gPool8p76_pool76_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0413 : BasePool := (.leaf ⟨((-7987, -4820, 3616), (-340,
    6355, 7720), (-6016, 6040, -5237)),
    4, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0414 : BasePool := (.leaf ⟨((-9005, 20, -4360), (-1516,
    -9395, 3088), (-4088, 3440, 8459)), 4, 3,
    20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0415 : BasePool := (.node gPool8p76_pool76_part_0413
    gPool8p76_pool76_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0416 : BasePool := (.leaf ⟨((5515, 6080, 5720), (-4448,
    -3661, 8180), (7064, -7052, 685)), 4, 4,
    2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0417 : BasePool := (.leaf ⟨((2803, -9604, 80), (-9596,
    -2797, 440), (-400, -200, -9995)), 4, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0418 : BasePool := (.node gPool8p76_pool76_part_0416
    gPool8p76_pool76_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0419 : BasePool := (.node gPool8p76_pool76_part_0415
    gPool8p76_pool76_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0420 : BasePool := (.leaf ⟨((-4805, 6740, -5620), (-6332,
    -7099, -3100), (-6076, 2068, 7675)), 4,
    4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0421 : BasePool := (.leaf ⟨((-1925, 4700, -8620), (-3308,
    -8581, -3940), (-9244, 2092, 3205)), 4, 4,
    15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0422 : BasePool := (.node gPool8p76_pool76_part_0420
    gPool8p76_pool76_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0423 : BasePool := (.leaf ⟨((-9797, 596, 1940), (196,
    9797,
    -2020), (-2020, -1940, -9605)), 4,
    4, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0424 : BasePool := (.leaf ⟨((8149, -3832, -4360), (5800,
    5075, 6380), (-232, -7724, 6355)), 4, 4, 22,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0425 : BasePool := (.node gPool8p76_pool76_part_0423
    gPool8p76_pool76_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0426 : BasePool := (.node gPool8p76_pool76_part_0422
    gPool8p76_pool76_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0427 : BasePool := (.node gPool8p76_pool76_part_0419
    gPool8p76_pool76_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0428 : BasePool := (.leaf ⟨((-3835, 6028, -7004), (2180,
    -6779, -7028), (-8980,
    -4220, 1285)), 4, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0429 : BasePool := (.leaf ⟨((5555, -1268, 8224), (140,
    9901,
    1432), (-8320, -680,
    5515)), 4, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0430 : BasePool := (.node gPool8p76_pool76_part_0428
    gPool8p76_pool76_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0431 : BasePool := (.leaf ⟨((-755, 4700, -8800), (-1060,
    -8813, -4616), (-9920, 584,
    1163)), 4, 6, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0432 : BasePool := (.leaf ⟨((4805, -8540, 2020), (-8660,
    -4987, -484), (1420, -1516,
    -9787)), 4, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0433 : BasePool := (.node gPool8p76_pool76_part_0431
    gPool8p76_pool76_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0434 : BasePool := (.node gPool8p76_pool76_part_0430
    gPool8p76_pool76_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0435 : BasePool := (.leaf ⟨((-8635, 1708, 4756), (-580,
    9019, -4292),
    (-5020, -3980, -7685)), 4, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0436 : BasePool := (.leaf ⟨((-725, 9512, -3016), (-9800,
    -109, 2012),
    (1880, 3100, 9325)), 4, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0437 : BasePool := (.node gPool8p76_pool76_part_0435
    gPool8p76_pool76_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0438 : BasePool := (.leaf ⟨((2605, -8236, 5048), (-620,
    5075, 8600),
    (-9640, -2552, 811)), 4, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0439 : BasePool := (.leaf ⟨((-9595, -980, -2660), (2660,
    133, -9644), (980,
    -9956, 133)), 4, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0440 : BasePool := (.node gPool8p76_pool76_part_0438
    gPool8p76_pool76_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0441 : BasePool := (.node gPool8p76_pool76_part_0437
    gPool8p76_pool76_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0442 : BasePool := (.node gPool8p76_pool76_part_0434
    gPool8p76_pool76_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0443 : BasePool := (.node gPool8p76_pool76_part_0427
    gPool8p76_pool76_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0444 : BasePool := (.node gPool8p76_pool76_part_0412
    gPool8p76_pool76_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0445 : BasePool := (.leaf ⟨((6835, 3872,
    -6196), (1120, 7829, 6128), (7220, -4880, 4915)), 4, 6, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0446 : BasePool := (.leaf ⟨((8555, 2320, -4640),
    (-2320, 9715, 580), (4640, 580, 8845)), 4, 0, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0447 : BasePool := (.node gPool8p76_pool76_part_0445
    gPool8p76_pool76_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0448 : BasePool := (.leaf ⟨((-725, -8120, 5800),
    (9976, -725, 232), (232, 5800, 8149)), 1, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0449 : BasePool := (.leaf ⟨((2185, -9430, 2530), (9706,
    1817, -1610), (1058, 2806, 9545)), 3, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0450 : BasePool := (.node gPool8p76_pool76_part_0448
    gPool8p76_pool76_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0451 : BasePool := (.node gPool8p76_pool76_part_0447
    gPool8p76_pool76_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0452 : BasePool := (.leaf ⟨((6005, -6280,
    -4960), (-6520, -7435, 1520), (-4640, 2320, -8555)), 1, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0453 : BasePool := (.leaf ⟨((955, 9820,
    1660), (-7580, -365, 6520), (6460, -1880, 7405)), 1, 0, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0454 : BasePool := (.node gPool8p76_pool76_part_0452
    gPool8p76_pool76_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0455 : BasePool := (.leaf ⟨((-4085,
    7120, 5720), (4880, -3595, 7960), (7720, 6040, -2005)), 2, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0456 : BasePool := (.leaf ⟨((-2165, -8680,
    4480), (-8680, -395, -4960), (4480, -4960, -7445)), 3, 0, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0457 : BasePool := (.node gPool8p76_pool76_part_0455
    gPool8p76_pool76_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0458 : BasePool := (.node gPool8p76_pool76_part_0454
    gPool8p76_pool76_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0459 : BasePool := (.node gPool8p76_pool76_part_0451
    gPool8p76_pool76_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0460 : BasePool := (.leaf ⟨((-245, -10000, 200), (-2000,
    245, 9800), (-9800, 200, -2005)), 4, 0, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0461 : BasePool := (.leaf ⟨((2295, 8490, -4770), (-66,
    -4887, -8730), (-9738, 2034, -1065)), 0, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0462 : BasePool := (.node gPool8p76_pool76_part_0460
    gPool8p76_pool76_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0463 : BasePool := (.leaf ⟨((2439, -2202, -9450), (7602,
    6489, 450), (6030, -7290, 3255)), 0, 4, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0464 : BasePool := (.leaf ⟨((-6345, 5790, 5130), (2010,
    7641, -6138), (-7470, -2862, -6009)), 0, 6, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0465 : BasePool := (.node gPool8p76_pool76_part_0463
    gPool8p76_pool76_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0466 : BasePool := (.node gPool8p76_pool76_part_0462
    gPool8p76_pool76_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0467 : BasePool := (.leaf ⟨((6201, -4710, -6282), (-3090,
    5895, -7470), (7218, 6570, 2199)), 0, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0468 : BasePool := (.leaf ⟨((2169, 9558, -2010), (-9342,
    2631, 2430), (2850, 1350, 9495)), 0, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0469 : BasePool := (.node gPool8p76_pool76_part_0467
    gPool8p76_pool76_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0470 : BasePool := (.leaf ⟨((567, 7194, -6930), (3630,
    -6615, -6570), (-9306, -2142, -2985)), 0, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0471 : BasePool := (.leaf ⟨((-7545, 6390, 1530), (3870,
    2439, 8898), (5310, 7302, -4311)), 0, 6, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0472 : BasePool := (.node gPool8p76_pool76_part_0470
    gPool8p76_pool76_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0473 : BasePool := (.node gPool8p76_pool76_part_0469
    gPool8p76_pool76_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0474 : BasePool := (.node gPool8p76_pool76_part_0466
    gPool8p76_pool76_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0475 : BasePool := (.node gPool8p76_pool76_part_0459
    gPool8p76_pool76_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0476 : BasePool := (.leaf ⟨((-307, -9040, -4276), (10000,
    -245, -200), (76, -4280,
    9043)), 1, 2, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0477 : BasePool := (.leaf ⟨((685, -8180, -5720), (8756,
    3245, -3592), (4792, -4760,
    7381)), 1, 2, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0478 : BasePool := (.node gPool8p76_pool76_part_0476
    gPool8p76_pool76_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0479 : BasePool := (.leaf ⟨((-955, 7580, -6460), (4564,
    -5435, -7052), (-8852,
    -3620, -2939)), 1, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0480 : BasePool := (.leaf ⟨((-2923, -9040, -3136),
    (-8240,
    4045, -3980), (4864,
    1420, -8627)), 1, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0481 : BasePool := (.node gPool8p76_pool76_part_0479
    gPool8p76_pool76_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0482 : BasePool := (.node gPool8p76_pool76_part_0478
    gPool8p76_pool76_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0483 : BasePool := (.leaf ⟨((7237, -3620, 5884), (-6700,
    -5755,
    4700), (1684, -7340, -6587)), 1, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0484 : BasePool := (.leaf ⟨((-5299, 8480, 332), (-8032,
    -4885,
    -3424), (-2740, -2080, 9395)), 1, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0485 : BasePool := (.node gPool8p76_pool76_part_0483
    gPool8p76_pool76_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0486 : BasePool := (.leaf ⟨((461, -9580, -2848), (8852,
    1715, -4336), (4640, -2320, 8555)), 1, 3, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0487 : BasePool := (.leaf ⟨((1709, -4840, 8588), (6712,
    6955,
    2584), (-7220, 5320, 4435)), 1, 3, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0488 : BasePool := (.node gPool8p76_pool76_part_0486
    gPool8p76_pool76_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0489 : BasePool := (.node gPool8p76_pool76_part_0485
    gPool8p76_pool76_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0490 : BasePool := (.node gPool8p76_pool76_part_0482
    gPool8p76_pool76_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0491 : BasePool := (.leaf ⟨((-8819, 4192,
    -2180), (4640, 8555, -2320), (892, -3056, -9485)), 1, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0492 : BasePool := (.leaf ⟨((2005, 7960,
    -5720), (2552, -6061, -7540), (-9464, 52, -3245)), 1, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0493 : BasePool := (.node gPool8p76_pool76_part_0491
    gPool8p76_pool76_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0494 : BasePool := (.leaf ⟨((-8147,
    -1004, -5720), (-5804, 1747, 7960), (200, 9800, -2005)), 1, 4, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0495 : BasePool := (.leaf ⟨((-5125, 2132,
    8324), (-6500, -7301, -2132), (5620, -6500, 5125)), 1, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0496 : BasePool := (.node gPool8p76_pool76_part_0494
    gPool8p76_pool76_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0497 : BasePool := (.node gPool8p76_pool76_part_0493
    gPool8p76_pool76_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0498 : BasePool := (.leaf ⟨((-7405, -5380, -4040),
    (-6724,
    6125, 4168), (232, 5800, -8149)), 2, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0499 : BasePool := (.leaf ⟨((9365, 1280, 3280), (-1856,
    9715, 1508), (-2992, -2020, 9331)), 2, 3, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0500 : BasePool := (.node gPool8p76_pool76_part_0498
    gPool8p76_pool76_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0501 : BasePool := (.leaf ⟨((7315, 280, -6820), (5528,
    5621,
    6160), (4004, -8272, 3955)), 2, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0502 : BasePool := (.leaf ⟨((-83,
    -8756, -4840), (6644, -3667, 6520), (-7480, -3160, 5845)), 2, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0503 : BasePool := (.node gPool8p76_pool76_part_0501
    gPool8p76_pool76_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0504 : BasePool := (.node gPool8p76_pool76_part_0500
    gPool8p76_pool76_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0505 : BasePool := (.node gPool8p76_pool76_part_0497
    gPool8p76_pool76_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0506 : BasePool := (.node gPool8p76_pool76_part_0490
    gPool8p76_pool76_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0507 : BasePool := (.node gPool8p76_pool76_part_0475
    gPool8p76_pool76_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0508 : BasePool := (.node gPool8p76_pool76_part_0444
    gPool8p76_pool76_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0509 : BasePool := (.node gPool8p76_pool76_part_0381
    gPool8p76_pool76_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p76_pool76_part_0510 : BasePool := (.node gPool8p76_pool76_part_0254
    gPool8p76_pool76_part_0509)

/-- Generated certificate root. -/
noncomputable def pool76 : BasePool := gPool8p76_pool76_part_0510

theorem pool76_ok : poolValid 23 29 dirs23 dirs29 pool76 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
