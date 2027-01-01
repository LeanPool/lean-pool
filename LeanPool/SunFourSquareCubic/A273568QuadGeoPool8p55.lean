/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p55 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool55` for the quad geo pool8p55 case. -/
noncomputable abbrev gPool8p55_pool55_part_0000 : BasePool := (.leaf ⟨((493, 5624, 8260), (-9976,
    757,
    80), (-580, -8240, 5645)), 3, 1, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0001 : BasePool := (.leaf ⟨((4525, 8600, 2380), (7832,
    -2549, -5680),
    (-4276, 4432, -7885)), 3, 1, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0002 : BasePool := (.node gPool8p55_pool55_part_0000
    gPool8p55_pool55_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0003 : BasePool := (.leaf ⟨((-755, 1760, 9820), (-2048,
    9611,
    -1880), (-9764, -2152, -365)), 3, 1, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0004 : BasePool := (.leaf ⟨((2165, -4256, 8792), (4480,
    8435,
    2980), (-8680, 3292, 3731)), 3, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0005 : BasePool := (.node gPool8p55_pool55_part_0003
    gPool8p55_pool55_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0006 : BasePool := (.node gPool8p55_pool55_part_0002
    gPool8p55_pool55_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0007 : BasePool := (.leaf ⟨((-4805, 6332, 6076),
    (-6740, -7099, 2068), (5620, -3100, 7675)), 3, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0008 : BasePool := (.leaf ⟨((-5075, -4756, 7192),
    (8620, -2605, 4360), (-200, 8408, 5419)), 3, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0009 : BasePool := (.node gPool8p55_pool55_part_0007
    gPool8p55_pool55_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0010 : BasePool := (.leaf ⟨((-9005, -1240, 4180),
    (2600, -9227, 2864), (3500, 3664, 8627)), 3, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0011 : BasePool := (.leaf ⟨((-2765, -4672, 8404), (8320,
    3221, 4528), (-4820, 8240, 2995)), 3, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0012 : BasePool := (.node gPool8p55_pool55_part_0010
    gPool8p55_pool55_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0013 : BasePool := (.node gPool8p55_pool55_part_0009
    gPool8p55_pool55_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0014 : BasePool := (.node gPool8p55_pool55_part_0006
    gPool8p55_pool55_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0015 : BasePool := (.leaf ⟨((-2605,
    -1772, -9496), (-6740, 7379, 472), (6920, 6520, -3115)), 3, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0016 : BasePool := (.leaf ⟨((4885, 6752,
    5536), (2080, 5261, -8252), (-8480, 5180, 1165)), 3, 5, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0017 : BasePool := (.node gPool8p55_pool55_part_0015
    gPool8p55_pool55_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0018 : BasePool := (.leaf ⟨((-8555,
    -2848, 4336), (-4640, 461, -8852), (2320, -9580, -1715)), 3, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0019 : BasePool := (.leaf ⟨((6355, 5972,
    -4904), (1940, -7379, -6472), (-7480, 3160, -5845)), 3, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0020 : BasePool := (.node gPool8p55_pool55_part_0018
    gPool8p55_pool55_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0021 : BasePool := (.node gPool8p55_pool55_part_0017
    gPool8p55_pool55_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0022 : BasePool := (.leaf ⟨((-725, 4376, 8968), (8120,
    5485,
    -2020), (-5800, 7132, -3949)), 3, 5, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0023 : BasePool := (.leaf ⟨((3475, -3676, 8632), (9380,
    1165, -3280), (200, 9232, 3851)), 3, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0024 : BasePool := (.node gPool8p55_pool55_part_0022
    gPool8p55_pool55_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0025 : BasePool := (.leaf ⟨((-1555, -8840, -4420),
    (-8840,
    -757, 4624), (-4420, 4624, -7693)), 3, 5, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0026 : BasePool := (.leaf ⟨((-3245, -7540, -5720), (9100,
    -4147, 304), (-2600, -5104, 8203)), 3, 5, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0027 : BasePool := (.node gPool8p55_pool55_part_0025
    gPool8p55_pool55_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0028 : BasePool := (.node gPool8p55_pool55_part_0024
    gPool8p55_pool55_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0029 : BasePool := (.node gPool8p55_pool55_part_0021
    gPool8p55_pool55_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0030 : BasePool := (.node gPool8p55_pool55_part_0014
    gPool8p55_pool55_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0031 : BasePool := (.leaf ⟨((7675, 2636, -5852), (-3620,
    -5755, -7340), (-5300, 7748,
    -3461)), 3, 5, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0032 : BasePool := (.leaf ⟨((8525, 1408, -5044), (-4000,
    -4469, -8008), (-3380, 8840,
    -3245)), 3, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0033 : BasePool := (.node gPool8p55_pool55_part_0031
    gPool8p55_pool55_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0034 : BasePool := (.leaf ⟨((-7315, -4316, 5288), (-2020,
    -6035, -7720), (6520,
    -6712, 3541)), 3, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0035 : BasePool := (.leaf ⟨((-245, -2608, -9656), (-6640,
    -7181, 2108), (-7480,
    6460, -1555)), 3, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0036 : BasePool := (.node gPool8p55_pool55_part_0034
    gPool8p55_pool55_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0037 : BasePool := (.node gPool8p55_pool55_part_0033
    gPool8p55_pool55_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0038 : BasePool := (.leaf ⟨((6355, 4904, -5972), (7480,
    -5845,
    3160), (-1940, -6472, -7379)), 3, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0039 : BasePool := (.leaf ⟨((-5075, -3832, -7724), (5800,
    -8149,
    232), (-6380, -4360, 6355)), 3, 6, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0040 : BasePool := (.node gPool8p55_pool55_part_0038
    gPool8p55_pool55_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0041 : BasePool := (.leaf ⟨((-9515, -1624, 2632), (3080,
    -4205, 8540), (-280, 8932, 4499)), 3, 6, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0042 : BasePool := (.leaf ⟨((-685, 1420, 9880), (-332,
    -9901,
    1400), (9976, -232, 725)), 4, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0043 : BasePool := (.node gPool8p55_pool55_part_0041
    gPool8p55_pool55_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0044 : BasePool := (.node gPool8p55_pool55_part_0040
    gPool8p55_pool55_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0045 : BasePool := (.node gPool8p55_pool55_part_0037
    gPool8p55_pool55_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0046 : BasePool := (.leaf ⟨((-3475, -200,
    -9380), (8632, 3851, -3280), (3676, -9232, -1165)), 4, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0047 : BasePool := (.leaf ⟨((-8459, 4088,
    3440), (-4360, -9005, -20), (3088, -1516, 9395)), 4, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0048 : BasePool := (.node gPool8p55_pool55_part_0046
    gPool8p55_pool55_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0049 : BasePool := (.leaf ⟨((3443, 4924,
    -8000), (-7876, 6157, 400), (5120, 6160, 5995)), 4, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0050 : BasePool := (.leaf ⟨((1555, 5240, -8380),
    (-4792, 7819, 4000), (8644, 3392, 3725)), 4, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0051 : BasePool := (.node gPool8p55_pool55_part_0049
    gPool8p55_pool55_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0052 : BasePool := (.node gPool8p55_pool55_part_0048
    gPool8p55_pool55_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0053 : BasePool := (.leaf ⟨((235, 1280,
    9920), (-7168, -6899, 1060), (6976, -7132, 755)), 4, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0054 : BasePool := (.leaf ⟨((-2885, -4180,
    -8620), (7652, 4411, -4700), (5764, -7948, 1925)), 4, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0055 : BasePool := (.node gPool8p55_pool55_part_0053
    gPool8p55_pool55_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0056 : BasePool := (.leaf ⟨((7547,
    -6404, -1460), (6196, 6203, 4820), (-2180, -4540, 8645)), 4, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0057 : BasePool := (.leaf ⟨((8555,
    -1760, -4880), (928, 9779, -1900), (5104, 1172, 8525)), 4, 1, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0058 : BasePool := (.node gPool8p55_pool55_part_0056
    gPool8p55_pool55_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0059 : BasePool := (.node gPool8p55_pool55_part_0055
    gPool8p55_pool55_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0060 : BasePool := (.node gPool8p55_pool55_part_0052
    gPool8p55_pool55_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0061 : BasePool := (.node gPool8p55_pool55_part_0045
    gPool8p55_pool55_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0062 : BasePool := (.node gPool8p55_pool55_part_0030
    gPool8p55_pool55_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0063 : BasePool := (.leaf ⟨((5237, 3616, 7720), (6016,
    -7987, -340), (6040, 4820, -6355)),
    4, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0064 : BasePool := (.leaf ⟨((1069, 392, -9940), (9800,
    1675,
    1120), (1708, -9856, -205)), 4, 1, 22,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0065 : BasePool := (.node gPool8p55_pool55_part_0063
    gPool8p55_pool55_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0066 : BasePool := (.leaf ⟨((-3781, 892, 9220), (3700,
    9275,
    620), (-8492, 3644, -3835)), 4, 1, 22,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0067 : BasePool := (.leaf ⟨((595, 4760, 8780), (2312,
    8491,
    -4760), (-9716, 2312, -595)), 4, 1, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0068 : BasePool := (.node gPool8p55_pool55_part_0066
    gPool8p55_pool55_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0069 : BasePool := (.node gPool8p55_pool55_part_0065
    gPool8p55_pool55_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0070 : BasePool := (.leaf ⟨((-5125, -6500, 5620), (8588,
    -4091, 3100), (284, 6412, 7675)), 4, 1,
    23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0071 : BasePool := (.leaf ⟨((-6989, 6860, 2048), (5452,
    3245, 7736), (4640, 6520, -6005)), 4, 2, 5,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0072 : BasePool := (.node gPool8p55_pool55_part_0070
    gPool8p55_pool55_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0073 : BasePool := (.leaf ⟨((-1235, 4820, -8680), (-7316,
    -6355, -2488), (-6712, 6040, 4309)), 4, 2,
    8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0074 : BasePool := (.leaf ⟨((-3091, -1400, 9412), (-9512,
    725, -3016), (-260, -9880, -1555)), 4, 2, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0075 : BasePool := (.node gPool8p55_pool55_part_0073
    gPool8p55_pool55_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0076 : BasePool := (.node gPool8p55_pool55_part_0072
    gPool8p55_pool55_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0077 : BasePool := (.node gPool8p55_pool55_part_0069
    gPool8p55_pool55_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0078 : BasePool := (.leaf ⟨((-5125, 5380, 6700), (596,
    8005,
    -5972), (-8572, -2660,
    -4421)), 4, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0079 : BasePool := (.leaf ⟨((-6443, 680, -7624), (7480,
    -1555, -6460), (-1624, -9860,
    493)), 4, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0080 : BasePool := (.node gPool8p55_pool55_part_0078
    gPool8p55_pool55_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0081 : BasePool := (.leaf ⟨((-2885, -8620, -4180), (5764,
    1925, -7948), (7652,
    -4700, 4411)), 4, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0082 : BasePool := (.leaf ⟨((13, -10000, -316), (6640,
    245,
    -7480), (7484, -200,
    6637)), 4, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0083 : BasePool := (.node gPool8p55_pool55_part_0081
    gPool8p55_pool55_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0084 : BasePool := (.node gPool8p55_pool55_part_0080
    gPool8p55_pool55_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0085 : BasePool := (.leaf ⟨((1669, -5020, 8492), (-308,
    -8635, -5044),
    (9860, 580, -1595)), 4, 2, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0086 : BasePool := (.leaf ⟨((-1421, -2320, -9628), (6128,
    7435, -2696),
    (7780, -6280, 365)), 4, 2, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0087 : BasePool := (.node gPool8p55_pool55_part_0085
    gPool8p55_pool55_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0088 : BasePool := (.leaf ⟨((4147, -7540, -5104), (140,
    -5555, 8320),
    (-9104, -3520, -2197)), 4, 2, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0089 : BasePool := (.leaf ⟨((5237, 6040, 6016), (7720,
    -6355, -340),
    (3616, 4820, -7987)), 4, 2, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0090 : BasePool := (.node gPool8p55_pool55_part_0088
    gPool8p55_pool55_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0091 : BasePool := (.node gPool8p55_pool55_part_0087
    gPool8p55_pool55_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0092 : BasePool := (.node gPool8p55_pool55_part_0084
    gPool8p55_pool55_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0093 : BasePool := (.node gPool8p55_pool55_part_0077
    gPool8p55_pool55_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0094 : BasePool := (.leaf ⟨((-6989, 6380,
    3248), (-748, -5165, 8536), (7120, 5720, 4085)), 4, 2, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0095 : BasePool := (.leaf ⟨((8821, 680, -4672),
    (-872, 9965, -196), (4640, 580, 8845)), 4, 2, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0096 : BasePool := (.node gPool8p55_pool55_part_0094
    gPool8p55_pool55_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0097 : BasePool := (.leaf ⟨((365, -9692, -2456),
    (3620, 2419, -9008), (9320, -560, 3595)), 4, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0098 : BasePool := (.leaf ⟨((-1595, -5452, -8236),
    (-1060,
    8389, -5348), (9820, 20, -1915)), 4, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0099 : BasePool := (.node gPool8p55_pool55_part_0097
    gPool8p55_pool55_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0100 : BasePool := (.node gPool8p55_pool55_part_0096
    gPool8p55_pool55_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0101 : BasePool := (.leaf ⟨((-1595, -7540, 6380),
    (580, -6523, -7564), (9860, -836, 1477)), 4, 5, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0102 : BasePool := (.leaf ⟨((-3475, 5788, 7384), (4700,
    -5741, 6712), (8120, 5800, -725)), 4, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0103 : BasePool := (.node gPool8p55_pool55_part_0101
    gPool8p55_pool55_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0104 : BasePool := (.leaf ⟨((6955, -4840, -5320), (4360,
    8723, -2236), (5720, -764, 8173)), 4, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0105 : BasePool := (.leaf ⟨((4795, -5380, -6940), (4820,
    -4997,
    7204), (-7340, -6796, 197)), 4, 5, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0106 : BasePool := (.node gPool8p55_pool55_part_0104
    gPool8p55_pool55_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0107 : BasePool := (.node gPool8p55_pool55_part_0103
    gPool8p55_pool55_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0108 : BasePool := (.node gPool8p55_pool55_part_0100
    gPool8p55_pool55_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0109 : BasePool := (.leaf ⟨((4915, -8236,
    -2848), (8620, 5075, 200), (1280, -2552, 9589)), 4, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0110 : BasePool := (.leaf ⟨((6835, -3436, -6448),
    (-620, 8525, -5200), (7280, 3952, 5611)), 4, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0111 : BasePool := (.node gPool8p55_pool55_part_0109
    gPool8p55_pool55_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0112 : BasePool := (.leaf ⟨((2605, -2104, 9428),
    (-9320, -3115, 1880), (2540, -9272, -2771)), 4, 5, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0113 : BasePool := (.leaf ⟨((-6005, 8000, 200),
    (-4640, -3277, -8236), (-6520, -5036, 5677)), 4, 5, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0114 : BasePool := (.node gPool8p55_pool55_part_0112
    gPool8p55_pool55_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0115 : BasePool := (.node gPool8p55_pool55_part_0111
    gPool8p55_pool55_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0116 : BasePool := (.leaf ⟨((-3205,
    9244, 2092), (-8620, -1925, -4700), (-3940, -3308, 8581)), 4, 5, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0117 : BasePool := (.leaf ⟨((2125,
    -3028, 9296), (6700, 7379, 872), (-7120, 6040, 3595)), 4, 5, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0118 : BasePool := (.node gPool8p55_pool55_part_0116
    gPool8p55_pool55_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0119 : BasePool := (.leaf ⟨((955,
    -2188, 9716), (1660, 9659, 2012), (-9820, 1420, 1285)), 4, 5, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0120 : BasePool := (.leaf ⟨((-3115, 7096,
    6328), (8680, -595, 4940), (3880, 7028, -5971)), 4, 5, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0121 : BasePool := (.node gPool8p55_pool55_part_0119
    gPool8p55_pool55_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0122 : BasePool := (.node gPool8p55_pool55_part_0118
    gPool8p55_pool55_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0123 : BasePool := (.node gPool8p55_pool55_part_0115
    gPool8p55_pool55_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0124 : BasePool := (.node gPool8p55_pool55_part_0108
    gPool8p55_pool55_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0125 : BasePool := (.node gPool8p55_pool55_part_0093
    gPool8p55_pool55_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0126 : BasePool := (.node gPool8p55_pool55_part_0062
    gPool8p55_pool55_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0127 : BasePool := (.leaf ⟨((-1525, 9064, 3952), (-9880,
    -1235, -980), (-400, -4052, 9139)),
    4, 5, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0128 : BasePool := (.leaf ⟨((8555, 2320, -4640), (4880,
    -563, 8716), (1760, -9716, -1613)), 4, 5,
    24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0129 : BasePool := (.node gPool8p55_pool55_part_0127
    gPool8p55_pool55_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0130 : BasePool := (.leaf ⟨((-2995, -4820, -8240),
    (-6700,
    7213, -1784), (6800, 4984, -5387)),
    4, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0131 : BasePool := (.leaf ⟨((8315, 2092, -5156), (2780,
    6469, 7108), (4820, -7340, 4795)), 4, 6, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0132 : BasePool := (.node gPool8p55_pool55_part_0130
    gPool8p55_pool55_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0133 : BasePool := (.node gPool8p55_pool55_part_0129
    gPool8p55_pool55_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0134 : BasePool := (.leaf ⟨((7405, -232, -6724), (4040,
    8149, 4168), (5380, -5800, 6125)),
    4, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0135 : BasePool := (.leaf ⟨((965, -2036, 9748), (8380,
    -5125, -1900), (5380, 8348, 1211)), 4, 6, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0136 : BasePool := (.node gPool8p55_pool55_part_0134
    gPool8p55_pool55_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0137 : BasePool := (.leaf ⟨((365, -356, -9992), (3620,
    9325,
    -200), (9320, -3608, 469)), 4, 6, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0138 : BasePool := (.leaf ⟨((2885, 5764, -7652), (8620,
    1925, 4700), (4180, -7948, -4411)), 4, 6, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0139 : BasePool := (.node gPool8p55_pool55_part_0137
    gPool8p55_pool55_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0140 : BasePool := (.node gPool8p55_pool55_part_0136
    gPool8p55_pool55_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0141 : BasePool := (.node gPool8p55_pool55_part_0133
    gPool8p55_pool55_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0142 : BasePool := (.leaf ⟨((-6635, -2416, 7088), (5680,
    -7795, 2660), (4880, 5788,
    6541)), 4, 6, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0143 : BasePool := (.leaf ⟨((1305, -9570, -2610), (9918,
    1305, 174), (174, -2610, 9657)),
    0, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0144 : BasePool := (.node gPool8p55_pool55_part_0142
    gPool8p55_pool55_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0145 : BasePool := (.leaf ⟨((1363, 5684, 8120), (5684,
    -7163, 4060), (8120, 4060, -4205)),
    4, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0146 : BasePool := (.leaf ⟨((1495, -5750, 8050), (230,
    -8119, -5842), (9890, 1058, -1081)), 1, 5,
    0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0147 : BasePool := (.node gPool8p55_pool55_part_0145
    gPool8p55_pool55_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0148 : BasePool := (.node gPool8p55_pool55_part_0144
    gPool8p55_pool55_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0149 : BasePool := (.leaf ⟨((7337, -6670, -1334), (-5566,
    -7015, 4462), (-3910, -2530,
    -8855)), 2, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0150 : BasePool := (.leaf ⟨((-7545, 1530, 6390), (-5310,
    4311, -7302), (-3870, -8898,
    -2439)), 0, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0151 : BasePool := (.node gPool8p55_pool55_part_0149
    gPool8p55_pool55_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0152 : BasePool := (.leaf ⟨((1305, 990, 9870), (7830,
    6009,
    -1638), (-6090, 7938,
    9)), 0, 5, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0153 : BasePool := (.leaf ⟨((2295, 5790, 7830), (4770,
    6345,
    -6090), (-8490, 5130, -1305)),
    0, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0154 : BasePool := (.node gPool8p55_pool55_part_0152
    gPool8p55_pool55_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0155 : BasePool := (.node gPool8p55_pool55_part_0151
    gPool8p55_pool55_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0156 : BasePool := (.node gPool8p55_pool55_part_0148
    gPool8p55_pool55_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0157 : BasePool := (.node gPool8p55_pool55_part_0141
    gPool8p55_pool55_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0158 : BasePool := (.leaf ⟨((-8555, 4960, 1520), (4640,
    6005,
    6520), (2320, 6280, -7435)), 2, 0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0159 : BasePool := (.leaf ⟨((2555, 2020, 9460), (-6820,
    7315, 280),
    (-6860, -6520, 3245)), 4, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0160 : BasePool := (.node gPool8p55_pool55_part_0158
    gPool8p55_pool55_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0161 : BasePool := (.leaf ⟨((6327, 4386, 6390), (6630,
    -7335,
    -1530), (4014, 5202, -7545)), 0, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0162 : BasePool := (.leaf ⟨((-8169, -5742, 630), (3258,
    -5481,
    -7710), (4770, -6090, 6345)), 0, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0163 : BasePool := (.node gPool8p55_pool55_part_0161
    gPool8p55_pool55_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0164 : BasePool := (.node gPool8p55_pool55_part_0160
    gPool8p55_pool55_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0165 : BasePool := (.leaf ⟨((855, -4470, -8910),
    (5358, -7335, 4194), (-8406, -5130, 1767)), 0, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0166 : BasePool := (.leaf ⟨((-2439, 3090, 9198), (-150,
    -9495, 3150), (9702, 630, 2361)), 0, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0167 : BasePool := (.node gPool8p55_pool55_part_0165
    gPool8p55_pool55_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0168 : BasePool := (.leaf ⟨((4743, -4410, -7626), (-7074,
    3255, -6282), (5250, 8370, -1575)), 0, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0169 : BasePool := (.leaf ⟨((-3255, 8370, 4410), (-6282,
    1575,
    -7626), (-7074, -5250, 4743)), 0, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0170 : BasePool := (.node gPool8p55_pool55_part_0168
    gPool8p55_pool55_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0171 : BasePool := (.node gPool8p55_pool55_part_0167
    gPool8p55_pool55_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0172 : BasePool := (.node gPool8p55_pool55_part_0164
    gPool8p55_pool55_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0173 : BasePool := (.leaf ⟨((-2295, -2202,
    -9486), (9330, 2295, -2790), (2790, -9486, 1527)), 0, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0174 : BasePool := (.leaf ⟨((3255, -9450, 450),
    (6030, 2439, 7602), (-7290, -2202, 6489)), 0, 5, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0175 : BasePool := (.node gPool8p55_pool55_part_0173
    gPool8p55_pool55_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0176 : BasePool := (.leaf ⟨((-825, -9918,
    -1026), (5130, -1305, 8490), (-8550, 174, 5193)), 0, 6, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0177 : BasePool := (.leaf ⟨((5995, 400, -8000),
    (-400, 9995, 200), (8000, 200, 6005)), 1, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0178 : BasePool := (.node gPool8p55_pool55_part_0176
    gPool8p55_pool55_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0179 : BasePool := (.node gPool8p55_pool55_part_0175
    gPool8p55_pool55_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0180 : BasePool := (.leaf ⟨((5675, 1400,
    -8120), (8120, 725, 5800), (1400, -9880, -725)), 2, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0181 : BasePool := (.leaf ⟨((5435, -7580, 3620),
    (-8380, -4595, 2960), (-580, -4640, -8845)), 3, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0182 : BasePool := (.node gPool8p55_pool55_part_0180
    gPool8p55_pool55_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0183 : BasePool := (.leaf ⟨((-5365, -8120,
    -2320), (7480, -5845, 3160), (-3920, -40, 9205)), 3, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0184 : BasePool := (.leaf ⟨((3205, -8620, 3940),
    (-7220, -4915, -4880), (6140, -1280, -7795)), 3, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0185 : BasePool := (.node gPool8p55_pool55_part_0183
    gPool8p55_pool55_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0186 : BasePool := (.node gPool8p55_pool55_part_0182
    gPool8p55_pool55_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0187 : BasePool := (.node gPool8p55_pool55_part_0179
    gPool8p55_pool55_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0188 : BasePool := (.node gPool8p55_pool55_part_0172
    gPool8p55_pool55_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0189 : BasePool := (.node gPool8p55_pool55_part_0157
    gPool8p55_pool55_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0190 : BasePool := (.leaf ⟨((-1805, 3440, 9220), (640,
    9395,
    -3380), (-9820, -20, -1915)), 3, 0, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0191 : BasePool := (.leaf ⟨((-965, 4220, 9020), (-5380,
    7405, -4040), (-8380, -5240, 1555)), 4, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0192 : BasePool := (.node gPool8p55_pool55_part_0190
    gPool8p55_pool55_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0193 : BasePool := (.leaf ⟨((-8075, 5600, 1880), (1120,
    -1675, 9800), (5800, 8120, 725)), 4, 0, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0194 : BasePool := (.leaf ⟨((1065, 7470, 6570), (9846,
    153,
    -1770), (-1422, 6654, -7335)), 0, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0195 : BasePool := (.node gPool8p55_pool55_part_0193
    gPool8p55_pool55_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0196 : BasePool := (.node gPool8p55_pool55_part_0192
    gPool8p55_pool55_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0197 : BasePool := (.leaf ⟨((-5625, 8250, -630), (-8274,
    -5607, 450), (18, 774, 9975)), 0, 1, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0198 : BasePool := (.leaf ⟨((-7623, -3714, -5310), (6090,
    -1305, -7830), (2214, -9198, 3255)), 0, 1, 23,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0199 : BasePool := (.node gPool8p55_pool55_part_0197
    gPool8p55_pool55_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0200 : BasePool := (.leaf ⟨((-8679, -2790, -4122), (4770,
    -2295, -8490), (1422, -9330, 3321)), 0, 2,
    4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0201 : BasePool := (.leaf ⟨((1257, -8910, -4374), (4374,
    4455, -7818), (8910, -930, 4455)), 0, 2, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0202 : BasePool := (.node gPool8p55_pool55_part_0200
    gPool8p55_pool55_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0203 : BasePool := (.node gPool8p55_pool55_part_0199
    gPool8p55_pool55_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0204 : BasePool := (.node gPool8p55_pool55_part_0196
    gPool8p55_pool55_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0205 : BasePool := (.leaf ⟨((7785, -1926, 5982), (6030,
    -393, -7974), (1770, 9810,
    855)), 0, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0206 : BasePool := (.leaf ⟨((-1305, 174, -9918), (-8490,
    -5193, 1026), (-5130, 8550, 825)),
    0, 5, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0207 : BasePool := (.node gPool8p55_pool55_part_0205
    gPool8p55_pool55_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0208 : BasePool := (.leaf ⟨((245, -7480, -6640), (9656,
    -1555, 2108), (-2608, -6460,
    7181)), 1, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0209 : BasePool := (.leaf ⟨((-2411, -2960, -9248), (8848,
    -4595, -836), (-4000, -8380,
    3725)), 1, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0210 : BasePool := (.node gPool8p55_pool55_part_0208
    gPool8p55_pool55_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0211 : BasePool := (.node gPool8p55_pool55_part_0207
    gPool8p55_pool55_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0212 : BasePool := (.leaf ⟨((-5555, -3920, -7340), (5104,
    5365, -6728),
    (6572, -7480, -979)), 1, 2, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0213 : BasePool := (.leaf ⟨((4235, -4480, 7880), (-9056,
    -1715, 3892),
    (-392, -8780, -4781)), 1, 2, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0214 : BasePool := (.node gPool8p55_pool55_part_0212
    gPool8p55_pool55_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0215 : BasePool := (.leaf ⟨((-8173, -1240, 5636), (280,
    -9845,
    -1760), (5764, -1280, 8077)), 1, 2, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0216 : BasePool := (.leaf ⟨((-2765, -1136, -9548), (3920,
    -9205,
    -40), (-8780, -3752, 2989)), 1, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0217 : BasePool := (.node gPool8p55_pool55_part_0215
    gPool8p55_pool55_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0218 : BasePool := (.node gPool8p55_pool55_part_0214
    gPool8p55_pool55_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0219 : BasePool := (.node gPool8p55_pool55_part_0211
    gPool8p55_pool55_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0220 : BasePool := (.node gPool8p55_pool55_part_0204
    gPool8p55_pool55_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0221 : BasePool := (.leaf ⟨((2995,
    4528, 8404), (8240, 3221, -4672), (-4820, 8320, -2765)), 1, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0222 : BasePool := (.leaf ⟨((8005, -1100,
    -5900), (-4420, 5573, -7036), (4060, 8236, 3973)), 1, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0223 : BasePool := (.node gPool8p55_pool55_part_0221
    gPool8p55_pool55_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0224 : BasePool := (.leaf ⟨((-725,
    6712, 7384), (-5800, 5741, -5788), (-8120, -4700, 3475)), 1, 6, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0225 : BasePool := (.leaf ⟨((-2005,
    -9352, 2936), (6040, -3539, -7148), (7720, 340, 6355)), 1, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0226 : BasePool := (.node gPool8p55_pool55_part_0224
    gPool8p55_pool55_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0227 : BasePool := (.node gPool8p55_pool55_part_0223
    gPool8p55_pool55_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0228 : BasePool := (.leaf ⟨((-1595, 8236, 5452), (-580,
    5435, -8380), (-9860, -1652, -389)), 1, 6, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0229 : BasePool := (.leaf ⟨((7163, 5684, 4060), (-6916,
    6587, 2980), (-980, -4940, 8645)), 2, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0230 : BasePool := (.node gPool8p55_pool55_part_0228
    gPool8p55_pool55_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0231 : BasePool := (.leaf ⟨((-7685, 5020, 3980), (-5452,
    -1861, -8180), (-3364, -8452, 4165)), 2, 1, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0232 : BasePool := (.leaf ⟨((-3373, 5036, 7960), (1364,
    8627, -4880), (-9320, -560, -3595)), 2, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0233 : BasePool := (.node gPool8p55_pool55_part_0231
    gPool8p55_pool55_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0234 : BasePool := (.node gPool8p55_pool55_part_0230
    gPool8p55_pool55_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0235 : BasePool := (.node gPool8p55_pool55_part_0227
    gPool8p55_pool55_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0236 : BasePool := (.leaf ⟨((-2605, 3560, 8980), (5288,
    8309, -1760), (-8084, 4288, -4045)), 2, 1,
    17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0237 : BasePool := (.leaf ⟨((2995, 9460, 1280), (7412,
    -1459, -6560), (-6016, 2912, -7445)), 2, 1, 20,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0238 : BasePool := (.node gPool8p55_pool55_part_0236
    gPool8p55_pool55_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0239 : BasePool := (.leaf ⟨((8555, 4640, 2320), (4192,
    -8819, 2180), (3056, -892, -9485)), 2, 1, 20,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0240 : BasePool := (.leaf ⟨((-7675, 5300, -3620), (5852,
    3461, -7340), (-2636, -7748, -5755)), 2, 1, 23,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0241 : BasePool := (.node gPool8p55_pool55_part_0239
    gPool8p55_pool55_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0242 : BasePool := (.node gPool8p55_pool55_part_0238
    gPool8p55_pool55_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0243 : BasePool := (.leaf ⟨((-1453, -9304, -3380),
    (-3896,
    -2603, 8840), (-9100, 2600,
    -3245)), 2, 1, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0244 : BasePool := (.leaf ⟨((7163, -6916, -980), (-5684,
    -6587, 4940), (-4060, -2980,
    -8645)), 2, 1, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0245 : BasePool := (.node gPool8p55_pool55_part_0243
    gPool8p55_pool55_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0246 : BasePool := (.leaf ⟨((-5683, 8180, -944), (-5900,
    -3245, 7400), (5744,
    4760, 6667)), 2, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0247 : BasePool := (.leaf ⟨((6707, 20, -7424), (2540,
    9395,
    2320), (6976, -3440,
    6293)), 2, 2, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0248 : BasePool := (.node gPool8p55_pool55_part_0246
    gPool8p55_pool55_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0249 : BasePool := (.node gPool8p55_pool55_part_0245
    gPool8p55_pool55_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0250 : BasePool := (.node gPool8p55_pool55_part_0242
    gPool8p55_pool55_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0251 : BasePool := (.node gPool8p55_pool55_part_0235
    gPool8p55_pool55_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0252 : BasePool := (.node gPool8p55_pool55_part_0220
    gPool8p55_pool55_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0253 : BasePool := (.node gPool8p55_pool55_part_0189
    gPool8p55_pool55_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0254 : BasePool := (.node gPool8p55_pool55_part_0126
    gPool8p55_pool55_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0255 : BasePool := (.leaf ⟨((8939,
    -4480, 352), (4352, 8435, -3164), (1120, 2980, 9485)), 2, 2, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0256 : BasePool := (.leaf ⟨((5165, -1144,
    -8492), (-7480, 4235, -5120), (4180, 8992, 1331)), 2, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0257 : BasePool := (.node gPool8p55_pool55_part_0255
    gPool8p55_pool55_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0258 : BasePool := (.leaf ⟨((3475,
    -1112, -9316), (200, 9941, -1112), (9380, 200, 3475)), 2, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0259 : BasePool := (.leaf ⟨((6317, 7756,
    200), (-4556, 3917, -8000), (-6280, 4960, 6005)), 3, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0260 : BasePool := (.node gPool8p55_pool55_part_0258
    gPool8p55_pool55_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0261 : BasePool := (.node gPool8p55_pool55_part_0257
    gPool8p55_pool55_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0262 : BasePool := (.leaf ⟨((1477, -7564, -6380), (-836,
    -6523, 7540), (-9860, -580, -1595)), 3, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0263 : BasePool := (.leaf ⟨((757, -4624, -8840), (4624,
    -7693, 4420), (-8840, -4420, 1555)), 3, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0264 : BasePool := (.node gPool8p55_pool55_part_0262
    gPool8p55_pool55_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0265 : BasePool := (.leaf ⟨((-6443, -1624, 7480), (7624,
    -493, 6460), (-680, 9860, 1555)), 3, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0266 : BasePool := (.leaf ⟨((-8243, 3476, 4480), (5524,
    6707, 4960), (-1280, 6560, -7445)), 3, 1, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0267 : BasePool := (.node gPool8p55_pool55_part_0265
    gPool8p55_pool55_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0268 : BasePool := (.node gPool8p55_pool55_part_0264
    gPool8p55_pool55_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0269 : BasePool := (.node gPool8p55_pool55_part_0261
    gPool8p55_pool55_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0270 : BasePool := (.leaf ⟨((2771, -9272, 2540), (-1880,
    -3115, -9320), (9428, 2104, -2605)), 3, 1,
    20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0271 : BasePool := (.leaf ⟨((8315, -5564, -52), (-3380,
    -5125, 7900), (-4420, -6548, -6139)), 3, 5, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0272 : BasePool := (.node gPool8p55_pool55_part_0270
    gPool8p55_pool55_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0273 : BasePool := (.leaf ⟨((5995, -400, -8000), (-6160,
    6157, -4924), (5120, 7876, 3443)), 3, 5,
    11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0274 : BasePool := (.leaf ⟨((5845, -6520, 4840), (-3160,
    3667, 8756), (-7480, -6644, 83)), 3, 5, 11,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0275 : BasePool := (.node gPool8p55_pool55_part_0273
    gPool8p55_pool55_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0276 : BasePool := (.node gPool8p55_pool55_part_0272
    gPool8p55_pool55_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0277 : BasePool := (.leaf ⟨((8725, -4144, 2608), (-4880,
    -7795, 3940), (400, -4708, -8819)),
    3, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0278 : BasePool := (.leaf ⟨((-8525, 4532, -2624), (1100,
    6451, 7568), (5120, 6160, -5995)), 3, 5,
    24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0279 : BasePool := (.node gPool8p55_pool55_part_0277
    gPool8p55_pool55_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0280 : BasePool := (.leaf ⟨((-5683, -5744, -5900), (-944,
    -6667, 7400), (-8180, 4760, 3245)), 4,
    1, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0281 : BasePool := (.leaf ⟨((-5909, 8000, 1088), (-1088,
    -2125, 9716), (8000, 5620, 2125)), 4, 2, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0282 : BasePool := (.node gPool8p55_pool55_part_0280
    gPool8p55_pool55_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0283 : BasePool := (.node gPool8p55_pool55_part_0279
    gPool8p55_pool55_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0284 : BasePool := (.node gPool8p55_pool55_part_0276
    gPool8p55_pool55_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0285 : BasePool := (.node gPool8p55_pool55_part_0269
    gPool8p55_pool55_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0286 : BasePool := (.leaf ⟨((-4843, -4640, -7424),
    (-8480,
    4595, 2660),
    (2176, 7580, -6157)), 4, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0287 : BasePool := (.leaf ⟨((-4597, -7280, -5096), (7280,
    205, -6860),
    (5096, -6860, 5203)), 4, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0288 : BasePool := (.node gPool8p55_pool55_part_0286
    gPool8p55_pool55_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0289 : BasePool := (.leaf ⟨((-4045, -6380, -6560), (4204,
    5075,
    -7528), (8128, -5800, 629)), 4, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0290 : BasePool := (.leaf ⟨((3373, 9320, 1364), (-7960,
    3595, -4880),
    (-5036, 560, 8627)), 4, 2, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0291 : BasePool := (.node gPool8p55_pool55_part_0289
    gPool8p55_pool55_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0292 : BasePool := (.node gPool8p55_pool55_part_0288
    gPool8p55_pool55_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0293 : BasePool := (.leaf ⟨((-1555, -9860, -680), (6460,
    -493, -7624), (7480, -1624, 6443)), 4, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0294 : BasePool := (.leaf ⟨((-6005, 7736, 2048), (-6520,
    -3245,
    -6860), (-4640, -5452, 6989)), 4, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0295 : BasePool := (.node gPool8p55_pool55_part_0293
    gPool8p55_pool55_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0296 : BasePool := (.leaf ⟨((-4045, 9076, 1168), (3980,
    595, 9160), (8240, 4168, -3851)), 4, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0297 : BasePool := (.leaf ⟨((-7795, 6244, 592), (-5020,
    -5645,
    -6560), (-3760, -5408, 7531)), 4, 5, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0298 : BasePool := (.node gPool8p55_pool55_part_0296
    gPool8p55_pool55_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0299 : BasePool := (.node gPool8p55_pool55_part_0295
    gPool8p55_pool55_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0300 : BasePool := (.node gPool8p55_pool55_part_0292
    gPool8p55_pool55_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0301 : BasePool := (.leaf ⟨((5845, 8120,
    -40), (1960, -1363, 9716), (7880, -5684, -2387)), 4, 5, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0302 : BasePool := (.leaf ⟨((5435, -6356, -5492),
    (3620, 7675, -5300), (7580, 892, 6469)), 4, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0303 : BasePool := (.node gPool8p55_pool55_part_0301
    gPool8p55_pool55_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0304 : BasePool := (.leaf ⟨((-3245, -9100, 2600),
    (7540, -4147, -5104), (5720, 304, 8203)), 4, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0305 : BasePool := (.leaf ⟨((-4595, 836, -8848), (8380,
    3725, -4000), (2960, -9248, -2411)), 4, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0306 : BasePool := (.node gPool8p55_pool55_part_0304
    gPool8p55_pool55_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0307 : BasePool := (.node gPool8p55_pool55_part_0303
    gPool8p55_pool55_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0308 : BasePool := (.leaf ⟨((-7685, -5452,
    -3364), (5020, -1861, -8452), (3980, -8180, 4165)), 4, 6, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0309 : BasePool := (.leaf ⟨((-3245, 7400,
    5900), (-6520, 2773, -7064), (-6860, -6136, 3923)), 4, 6, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0310 : BasePool := (.node gPool8p55_pool55_part_0308
    gPool8p55_pool55_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0311 : BasePool := (.leaf ⟨((1555,
    260, -9880), (8060, 5755, 1420), (5720, -8180, 685)), 4, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0312 : BasePool := (.leaf ⟨((7545, -6282,
    -1926), (-6030, -7785, 1770), (-2610, -174, -9657)), 0, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0313 : BasePool := (.node gPool8p55_pool55_part_0311
    gPool8p55_pool55_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0314 : BasePool := (.node gPool8p55_pool55_part_0310
    gPool8p55_pool55_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0315 : BasePool := (.node gPool8p55_pool55_part_0307
    gPool8p55_pool55_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0316 : BasePool := (.node gPool8p55_pool55_part_0300
    gPool8p55_pool55_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0317 : BasePool := (.node gPool8p55_pool55_part_0285
    gPool8p55_pool55_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0318 : BasePool := (.leaf ⟨((1305, -7830, 6090), (8490,
    -2295, -4770), (5130, 5790, 6345)), 0, 0,
    21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0319 : BasePool := (.leaf ⟨((1575, -6282, -7626), (8370,
    -3255, 4410), (-5250, -7074, 4743)), 0, 5, 20,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0320 : BasePool := (.node gPool8p55_pool55_part_0318
    gPool8p55_pool55_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0321 : BasePool := (.leaf ⟨((855, 8406, -5358), (-8910,
    -1767, -4194), (-4470, 5130, 7335)), 0, 6,
    17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0322 : BasePool := (.leaf ⟨((3445, 9208, -1856), (-9160,
    3731, 1508), (2080, 1180, 9715)), 1, 5, 24,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0323 : BasePool := (.node gPool8p55_pool55_part_0321
    gPool8p55_pool55_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0324 : BasePool := (.node gPool8p55_pool55_part_0320
    gPool8p55_pool55_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0325 : BasePool := (.leaf ⟨((-4165, -3364, -8452),
    (-3980,
    -7685, 5020), (-8180, 5452,
    1861)), 1, 5, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0326 : BasePool := (.leaf ⟨((-365, 7396, 6728), (-7580,
    -4595, 4640), (6520, -4928, 5771)),
    2, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0327 : BasePool := (.node gPool8p55_pool55_part_0325
    gPool8p55_pool55_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0328 : BasePool := (.leaf ⟨((1165, -7108, -6944), (-580,
    6931, -7192), (9920, 1240, 395)),
    3, 5, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0329 : BasePool := (.leaf ⟨((-3245, 8840, 3380), (2600,
    -2603, 9304), (9100, 3896, -1453)), 4, 6,
    10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0330 : BasePool := (.node gPool8p55_pool55_part_0328
    gPool8p55_pool55_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0331 : BasePool := (.node gPool8p55_pool55_part_0327
    gPool8p55_pool55_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0332 : BasePool := (.node gPool8p55_pool55_part_0324
    gPool8p55_pool55_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0333 : BasePool := (.leaf ⟨((-1065, -9054, -4122), (6570,
    -3753, 6546), (-7470,
    -2010, 6345)), 0, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0334 : BasePool := (.leaf ⟨((-5755, -3700, -7300), (260,
    8837, -4684), (8180,
    -2884, -4987)), 1, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0335 : BasePool := (.node gPool8p55_pool55_part_0333
    gPool8p55_pool55_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0336 : BasePool := (.leaf ⟨((7675, 2204, -6028), (-6380,
    1595, -7540),
    (-700, 9628, 2629)), 4, 5, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0337 : BasePool := (.leaf ⟨((-4147, 5104, -7540), (6496,
    -4147, -6380),
    (-6380, -7540, -1595)), 3, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0338 : BasePool := (.node gPool8p55_pool55_part_0336
    gPool8p55_pool55_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0339 : BasePool := (.node gPool8p55_pool55_part_0335
    gPool8p55_pool55_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0340 : BasePool := (.leaf ⟨((-4025, 3818, 8326), (-7130,
    -7015, -230), (5750, -6026, 5543)), 3, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0341 : BasePool := (.leaf ⟨((-1495, -6118, -7774), (9430,
    1495,
    -2990), (2990, -7774, 5543)), 1, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0342 : BasePool := (.node gPool8p55_pool55_part_0340
    gPool8p55_pool55_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0343 : BasePool := (.leaf ⟨((-7785, -5886, -2202),
    (-5130,
    7977, -3186), (3630, -1350, -9225)), 0, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0344 : BasePool := (.leaf ⟨((-7675, -700, -6380), (5380,
    -6125, -5800), (-3500, -7880, 5075)), 2, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0345 : BasePool := (.node gPool8p55_pool55_part_0343
    gPool8p55_pool55_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0346 : BasePool := (.node gPool8p55_pool55_part_0342
    gPool8p55_pool55_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0347 : BasePool := (.node gPool8p55_pool55_part_0339
    gPool8p55_pool55_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0348 : BasePool := (.node gPool8p55_pool55_part_0332
    gPool8p55_pool55_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0349 : BasePool := (.leaf ⟨((-4595, -3280, -8260),
    (-8480,
    -1165, 5180), (-2660, 9380, -2245)), 4, 0, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0350 : BasePool := (.leaf ⟨((9975, -738, 234), (630,
    9495,
    3090), (-450, -3066, 9513)), 0, 6, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0351 : BasePool := (.node gPool8p55_pool55_part_0349
    gPool8p55_pool55_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0352 : BasePool := (.leaf ⟨((-1065, 9846, 1422), (7470,
    -153, 6654), (6570, 1770, -7335)), 0, 6, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0353 : BasePool := (.leaf ⟨((-1595, -6380, 7540), (-6380,
    -5165, -5720), (7540, -5720, -3245)), 1, 0, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0354 : BasePool := (.node gPool8p55_pool55_part_0352
    gPool8p55_pool55_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0355 : BasePool := (.node gPool8p55_pool55_part_0351
    gPool8p55_pool55_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0356 : BasePool := (.leaf ⟨((-365, -3620, -9320), (-7780,
    -5755, 2540), (-6280, 7340, -2605)), 1, 0, 17,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0357 : BasePool := (.leaf ⟨((6085, 5180, -6020), (-6020,
    7955, 760), (5180, 3160, 7955)), 3, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0358 : BasePool := (.node gPool8p55_pool55_part_0356
    gPool8p55_pool55_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0359 : BasePool := (.leaf ⟨((5755, -1420, -8060), (8180,
    685, 5720), (-260, -9880, 1555)), 3, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0360 : BasePool := (.leaf ⟨((5645, 580, -8240), (5020,
    7685,
    3980), (6560, -6380, 4045)), 4, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0361 : BasePool := (.node gPool8p55_pool55_part_0359
    gPool8p55_pool55_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0362 : BasePool := (.node gPool8p55_pool55_part_0358
    gPool8p55_pool55_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0363 : BasePool := (.node gPool8p55_pool55_part_0355
    gPool8p55_pool55_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0364 : BasePool := (.leaf ⟨((4455, -2010, -8730), (-8814,
    -2727, -3870), (-1602, 9414, -2985)), 0,
    1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0365 : BasePool := (.leaf ⟨((-6201, 582, -7830), (2418,
    -9351, -2610), (-7470, -3510, 5655)), 0, 1, 15,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0366 : BasePool := (.node gPool8p55_pool55_part_0364
    gPool8p55_pool55_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0367 : BasePool := (.leaf ⟨((-3609, 3738, -8550), (-9138,
    441, 4050), (1890, 9270, 3255)), 0, 1, 20,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0368 : BasePool := (.leaf ⟨((1065, 4770, -8730), (774,
    -8793, -4710), (-9918, -174, -1305)), 0, 1, 22,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0369 : BasePool := (.node gPool8p55_pool55_part_0367
    gPool8p55_pool55_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0370 : BasePool := (.node gPool8p55_pool55_part_0366
    gPool8p55_pool55_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0371 : BasePool := (.leaf ⟨((855, -2790, -9570), (8910,
    4521, -522), (4470, -8478, 2871)),
    0, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0372 : BasePool := (.leaf ⟨((-1575, -9222, 3546), (9870,
    -1305, 990), (-450, 3654, 9303)), 0, 6, 5,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0373 : BasePool := (.node gPool8p55_pool55_part_0371
    gPool8p55_pool55_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0374 : BasePool := (.leaf ⟨((-2125, -6700, -7120),
    (-5620,
    -5125, 6500), (-8000, 5380, -2675)), 1, 0,
    15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0375 : BasePool := (.leaf ⟨((-365, -7580, -6520), (9820,
    955, -1660), (1880, -6460, 7405)), 2, 0, 15,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0376 : BasePool := (.node gPool8p55_pool55_part_0374
    gPool8p55_pool55_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0377 : BasePool := (.node gPool8p55_pool55_part_0373
    gPool8p55_pool55_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0378 : BasePool := (.node gPool8p55_pool55_part_0370
    gPool8p55_pool55_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0379 : BasePool := (.node gPool8p55_pool55_part_0363
    gPool8p55_pool55_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0380 : BasePool := (.node gPool8p55_pool55_part_0348
    gPool8p55_pool55_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0381 : BasePool := (.node gPool8p55_pool55_part_0317
    gPool8p55_pool55_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0382 : BasePool := (.leaf ⟨((5625, 4950, 6630), (-4446,
    -4953, 7470), (6978, -7146, -585)), 0, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0383 : BasePool := (.leaf ⟨((-3321, 1422, -9330), (-4122,
    8679, 2790), (8490, 4770, -2295)), 0, 1, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0384 : BasePool := (.node gPool8p55_pool55_part_0382
    gPool8p55_pool55_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0385 : BasePool := (.leaf ⟨((7785, 3630, 5130), (2202,
    -9225, 3186), (5886, -1350, -7977)), 0, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0386 : BasePool := (.leaf ⟨((5415, -2682, 7974), (7470,
    5895,
    -3090), (-3870, 7626, 5193)), 0, 5, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0387 : BasePool := (.node gPool8p55_pool55_part_0385
    gPool8p55_pool55_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0388 : BasePool := (.node gPool8p55_pool55_part_0384
    gPool8p55_pool55_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0389 : BasePool := (.leaf ⟨((-1575, 3546, 9222),
    (450, -9303, 3654), (9870, 990, 1305)), 0, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0390 : BasePool := (.leaf ⟨((6355, -4904, -5972), (-7480,
    -5845, -3160), (-1940, 6472, -7379)), 1, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0391 : BasePool := (.node gPool8p55_pool55_part_0389
    gPool8p55_pool55_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0392 : BasePool := (.leaf ⟨((-1285, 4652, -8764),
    (9820, 1861, -452), (1420, -8660, -4805)), 1, 5, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0393 : BasePool := (.leaf ⟨((-5075, 7528, 4204),
    (-5800, 629, -8128), (-6380, -6560, 4045)), 1, 5, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0394 : BasePool := (.node gPool8p55_pool55_part_0392
    gPool8p55_pool55_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0395 : BasePool := (.node gPool8p55_pool55_part_0391
    gPool8p55_pool55_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0396 : BasePool := (.node gPool8p55_pool55_part_0388
    gPool8p55_pool55_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0397 : BasePool := (.leaf ⟨((9205, 40, -3920), (40,
    10003,
    196), (3920, -196, 9203)), 1, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0398 : BasePool := (.leaf ⟨((-7955,
    -5636, 2248), (6020, -7795, 1760), (760, 2752, 9589)), 1, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0399 : BasePool := (.node gPool8p55_pool55_part_0397
    gPool8p55_pool55_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0400 : BasePool := (.leaf ⟨((1747,
    -1004, 9800), (-5804, -8147, 200), (7960, -5720, -2005)), 2, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0401 : BasePool := (.leaf ⟨((-1525, -400,
    9880), (9808, -1331, 1460), (1256, 9908, 595)), 2, 1, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0402 : BasePool := (.node gPool8p55_pool55_part_0400
    gPool8p55_pool55_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0403 : BasePool := (.node gPool8p55_pool55_part_0399
    gPool8p55_pool55_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0404 : BasePool := (.leaf ⟨((1019,
    -508, 9940), (1100, -9925, -620), (9892, 1156, -955)), 2, 1, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0405 : BasePool := (.leaf ⟨((-6061, -5800,
    5452), (-7048, 725, -7064), (3700, -8120, -4525)), 2, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0406 : BasePool := (.node gPool8p55_pool55_part_0404
    gPool8p55_pool55_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0407 : BasePool := (.leaf ⟨((6149, 7700,
    1732), (-2332, -325, 9724), (7540, -6380, 1595)), 2, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0408 : BasePool := (.leaf ⟨((6899, 1280, 7132),
    (-7168, -235, 6976), (1060, -9920, 755)), 2, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0409 : BasePool := (.node gPool8p55_pool55_part_0407
    gPool8p55_pool55_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0410 : BasePool := (.node gPool8p55_pool55_part_0406
    gPool8p55_pool55_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0411 : BasePool := (.node gPool8p55_pool55_part_0403
    gPool8p55_pool55_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0412 : BasePool := (.node gPool8p55_pool55_part_0396
    gPool8p55_pool55_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0413 : BasePool := (.leaf ⟨((-9715, -2320, 580), (304,
    -3605, -9328), (2372, -9040, 3571)), 2, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0414 : BasePool := (.leaf ⟨((-5435, -7580, 3620), (4564,
    955, 8852), (-7052, 6460, 2939)), 2, 2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0415 : BasePool := (.node gPool8p55_pool55_part_0413
    gPool8p55_pool55_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0416 : BasePool := (.leaf ⟨((-6035, -2780, -7480), (4964,
    6035, -6248), (6248, -7480, -2261)), 2, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0417 : BasePool := (.leaf ⟨((-6085, -1708, 7756), (-6020,
    -5381, -5908), (5180, -8260, 2245)), 2, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0418 : BasePool := (.node gPool8p55_pool55_part_0416
    gPool8p55_pool55_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0419 : BasePool := (.node gPool8p55_pool55_part_0415
    gPool8p55_pool55_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0420 : BasePool := (.leaf ⟨((-3725, 8644, 3392), (-8380,
    -1555, -5240), (-4000, -4792, 7819)), 2, 5, 16,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0421 : BasePool := (.leaf ⟨((-9595, -2380, 1540), (-1540,
    -187, -9884), (2380, -9716, -187)), 2, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0422 : BasePool := (.node gPool8p55_pool55_part_0420
    gPool8p55_pool55_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0423 : BasePool := (.leaf ⟨((-7381, 3592, 5720), (4760,
    -3245, 8180), (4792, 8756, 685)), 3, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0424 : BasePool := (.leaf ⟨((-7501, 3532, 5600), (5300,
    8275, 1880), (-3968, 4376, -8075)), 3, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0425 : BasePool := (.node gPool8p55_pool55_part_0423
    gPool8p55_pool55_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0426 : BasePool := (.node gPool8p55_pool55_part_0422
    gPool8p55_pool55_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0427 : BasePool := (.node gPool8p55_pool55_part_0419
    gPool8p55_pool55_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0428 : BasePool := (.leaf ⟨((6355, -4360, -6380), (232,
    -8149, 5800), (-7724, -3832,
    -5075)), 3, 1, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0429 : BasePool := (.leaf ⟨((725, 5800, 8120), (6712,
    5741,
    -4700), (-7384, 5788, -3475)),
    3, 1, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0430 : BasePool := (.node gPool8p55_pool55_part_0428
    gPool8p55_pool55_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0431 : BasePool := (.leaf ⟨((-461, 8852, -4640), (-9580,
    -1715, -2320), (-2848, 4336,
    8555)), 3, 1, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0432 : BasePool := (.leaf ⟨((5075, 1624, 8468), (-7880,
    -3115, 5320), (3500, -9368, -301)),
    3, 6, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0433 : BasePool := (.node gPool8p55_pool55_part_0431
    gPool8p55_pool55_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0434 : BasePool := (.node gPool8p55_pool55_part_0430
    gPool8p55_pool55_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0435 : BasePool := (.leaf ⟨((-5387, -7216, -4360), (4816,
    1613, -8620), (6920,
    -6740, 2605)), 4, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0436 : BasePool := (.leaf ⟨((-4235, -4480, 7880), (-2912,
    8909, 3500), (-8584, -812,
    -5075)), 4, 1, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0437 : BasePool := (.node gPool8p55_pool55_part_0435
    gPool8p55_pool55_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0438 : BasePool := (.leaf ⟨((-1715, -2320, -9580), (9712,
    -2059, -1240), (-1684,
    -9512, 2605)), 4, 1, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0439 : BasePool := (.leaf ⟨((-1165, 580, -9920), (-4676,
    -8845, 32), (-8768, 4640,
    1301)), 4, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0440 : BasePool := (.node gPool8p55_pool55_part_0438
    gPool8p55_pool55_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0441 : BasePool := (.node gPool8p55_pool55_part_0437
    gPool8p55_pool55_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0442 : BasePool := (.node gPool8p55_pool55_part_0434
    gPool8p55_pool55_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0443 : BasePool := (.node gPool8p55_pool55_part_0427
    gPool8p55_pool55_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0444 : BasePool := (.node gPool8p55_pool55_part_0412
    gPool8p55_pool55_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0445 : BasePool := (.leaf ⟨((43, -9880, -1576),
    (-9160, 595, -3980), (4024, 1460, -9043)), 4, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0446 : BasePool := (.leaf ⟨((1715, 4480, -8780), (9056,
    -4235, -392), (-3892, -7880, -4781)), 4, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0447 : BasePool := (.node gPool8p55_pool55_part_0445
    gPool8p55_pool55_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0448 : BasePool := (.leaf ⟨((781, 1280, -9892),
    (-3392, 9365, 944), (9380, 3280, 1165)), 4, 2, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0449 : BasePool := (.leaf ⟨((7571, 4060, 5128), (-1828,
    8845, -4304), (-6280, 2320, 7435)), 4, 2, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0450 : BasePool := (.node gPool8p55_pool55_part_0448
    gPool8p55_pool55_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0451 : BasePool := (.node gPool8p55_pool55_part_0447
    gPool8p55_pool55_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0452 : BasePool := (.leaf ⟨((-6085, 7756,
    1708), (5180, 2245, 8260), (6020, 5908, -5381)), 4, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0453 : BasePool := (.leaf ⟨((-7955, -760, 6020),
    (6040, -43, 7976), (-580, 9976, 493)), 4, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0454 : BasePool := (.node gPool8p55_pool55_part_0452
    gPool8p55_pool55_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0455 : BasePool := (.leaf ⟨((5365, -5104, 6728),
    (3920, -5555, -7340), (7480, 6572, -979)), 4, 5, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0456 : BasePool := (.leaf ⟨((7315, -2296, 6428), (-280,
    -9515, -3080), (6820, 2072, -7021)), 4, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0457 : BasePool := (.node gPool8p55_pool55_part_0455
    gPool8p55_pool55_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0458 : BasePool := (.node gPool8p55_pool55_part_0454
    gPool8p55_pool55_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0459 : BasePool := (.node gPool8p55_pool55_part_0451
    gPool8p55_pool55_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0460 : BasePool := (.leaf ⟨((4795,
    548, -8764), (-140, 9989, 548), (8780, -140, 4795)), 4, 6, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0461 : BasePool := (.leaf ⟨((9205, 2384,
    -3112), (-2320, 9715, 580), (3160, 188, 9491)), 4, 6, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0462 : BasePool := (.node gPool8p55_pool55_part_0460
    gPool8p55_pool55_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0463 : BasePool := (.leaf ⟨((7015, 5566,
    4462), (6670, -7337, -1334), (2530, 3910, -8855)), 1, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0464 : BasePool := (.leaf ⟨((-3289, 598, -9430),
    (7498, -5911, -2990), (-5750, -8050, 1495)), 3, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0465 : BasePool := (.node gPool8p55_pool55_part_0463
    gPool8p55_pool55_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0466 : BasePool := (.node gPool8p55_pool55_part_0462
    gPool8p55_pool55_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0467 : BasePool := (.leaf ⟨((7545,
    -2610, -6030), (3870, -5655, 7290), (-5310, -7830, -3255)), 0, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0468 : BasePool := (.leaf ⟨((5895,
    6570, 4710), (5058, -7545, 4194), (6306, -90, -7767)), 0, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0469 : BasePool := (.node gPool8p55_pool55_part_0467
    gPool8p55_pool55_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0470 : BasePool := (.leaf ⟨((-8775,
    -42, 4806), (-3630, 6615, -6570), (-3150, -7506, -5817)), 0, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0471 : BasePool := (.leaf ⟨((-1555,
    -2180, 9640), (-9220, 3835, -620), (-3560, -8980, -2605)), 4, 0, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0472 : BasePool := (.node gPool8p55_pool55_part_0470
    gPool8p55_pool55_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0473 : BasePool := (.node gPool8p55_pool55_part_0469
    gPool8p55_pool55_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0474 : BasePool := (.node gPool8p55_pool55_part_0466
    gPool8p55_pool55_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0475 : BasePool := (.node gPool8p55_pool55_part_0459
    gPool8p55_pool55_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0476 : BasePool := (.leaf ⟨((7785, -1770, 6030), (-174,
    -9657, -2610), (6282, 1926, -7545)), 0, 1,
    4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0477 : BasePool := (.leaf ⟨((-3595, 5144, -7792), (-8680,
    1235, 4820), (3440, 8492, 4019)), 1, 6, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0478 : BasePool := (.node gPool8p55_pool55_part_0476
    gPool8p55_pool55_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0479 : BasePool := (.leaf ⟨((3731, 1508, 9160), (-1180,
    -9715, 2080), (9208, -1856, -3445)), 2, 1,
    4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0480 : BasePool := (.leaf ⟨((-7435, 1520, 6520), (-6416,
    1165, -7588), (-1912, -9820, 109)), 2, 2, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0481 : BasePool := (.node gPool8p55_pool55_part_0479
    gPool8p55_pool55_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0482 : BasePool := (.node gPool8p55_pool55_part_0478
    gPool8p55_pool55_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0483 : BasePool := (.leaf ⟨((-5675, -3752, -7336), (1400,
    8339, -5348), (8120, -4060,
    -4205)), 2, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0484 : BasePool := (.leaf ⟨((5365, -5104, -6728), (-7280,
    -6835, -620), (-4280, 5228,
    -7379)), 3, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0485 : BasePool := (.node gPool8p55_pool55_part_0483
    gPool8p55_pool55_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0486 : BasePool := (.leaf ⟨((2477, -9164, 3160), (9164,
    3277, 2320), (-3160, 2320,
    9205)), 4, 1, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0487 : BasePool := (.leaf ⟨((7795, 4880, -3940), (4144,
    -8725, -2608), (-4708, 400,
    -8819)), 4, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0488 : BasePool := (.node gPool8p55_pool55_part_0486
    gPool8p55_pool55_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0489 : BasePool := (.node gPool8p55_pool55_part_0485
    gPool8p55_pool55_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0490 : BasePool := (.node gPool8p55_pool55_part_0482
    gPool8p55_pool55_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0491 : BasePool := (.leaf ⟨((9355, 2552, -2464), (-440,
    -6061,
    -7948), (-3520, 7540, -5555)), 4, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0492 : BasePool := (.leaf ⟨((5075, -2900, 8120), (-8468,
    -3451,
    4060), (1624, -8932, -4205)), 3, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0493 : BasePool := (.node gPool8p55_pool55_part_0491
    gPool8p55_pool55_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0494 : BasePool := (.leaf ⟨((3335, -230, 9430), (1334,
    9913,
    -230), (-9338, 1334, 3335)), 4, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0495 : BasePool := (.leaf ⟨((-6395, -2660, 7220), (-2660,
    -8045,
    -5320), (7220, -5320, 4435)), 2, 0, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0496 : BasePool := (.node gPool8p55_pool55_part_0494
    gPool8p55_pool55_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0497 : BasePool := (.node gPool8p55_pool55_part_0493
    gPool8p55_pool55_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0498 : BasePool := (.leaf ⟨((9845, 1280, -1240),
    (1280, -235, 9920), (1240, -9920, -395)), 1, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0499 : BasePool := (.leaf ⟨((725, 5800, -8120), (9880,
    725, 1400), (1400, -8120, -5675)), 4, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0500 : BasePool := (.node gPool8p55_pool55_part_0498
    gPool8p55_pool55_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0501 : BasePool := (.leaf ⟨((-6355, -1940, 7480), (-340,
    -9605, -2780), (7720, -2020, 6035)), 4, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0502 : BasePool := (.leaf ⟨((-3115, 5320, -7880), (6920,
    6955,
    1960), (6520, -4840, -5845)), 4, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0503 : BasePool := (.node gPool8p55_pool55_part_0501
    gPool8p55_pool55_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0504 : BasePool := (.node gPool8p55_pool55_part_0500
    gPool8p55_pool55_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0505 : BasePool := (.node gPool8p55_pool55_part_0497
    gPool8p55_pool55_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0506 : BasePool := (.node gPool8p55_pool55_part_0490
    gPool8p55_pool55_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0507 : BasePool := (.node gPool8p55_pool55_part_0475
    gPool8p55_pool55_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0508 : BasePool := (.node gPool8p55_pool55_part_0444
    gPool8p55_pool55_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0509 : BasePool := (.node gPool8p55_pool55_part_0381
    gPool8p55_pool55_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p55_pool55_part_0510 : BasePool := (.node gPool8p55_pool55_part_0254
    gPool8p55_pool55_part_0509)

/-- Generated certificate root. -/
noncomputable def pool55 : BasePool := gPool8p55_pool55_part_0510

theorem pool55_ok : poolValid 23 29 dirs23 dirs29 pool55 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
