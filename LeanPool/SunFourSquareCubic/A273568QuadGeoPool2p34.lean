/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p34 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool34` for the quad geo pool2p34 case. -/
noncomputable abbrev gPool2p34_pool34_part_0000 : BasePool := (.leaf ⟨((-745, -544, -5792), (-3040,
    5015, -80), (4960, 2992, -919)), 2, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0001 : BasePool := (.leaf ⟨((-385, 3200, 4900), (-4720,
    -3073,
    1636), (3460, -3836, 2777)), 2, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0002 : BasePool := (.node gPool2p34_pool34_part_0000
    gPool2p34_pool34_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0003 : BasePool := (.leaf ⟨((4265, 1880, -3560), (-3560,
    4183,
    -2056), (1880, 3656, 4183)), 2, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0004 : BasePool := (.leaf ⟨((-3425, -2936, -3748), (760,
    -4895, 3140),
    (-4700, 1348, 3239)), 2, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0005 : BasePool := (.node gPool2p34_pool34_part_0003
    gPool2p34_pool34_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0006 : BasePool := (.node gPool2p34_pool34_part_0002
    gPool2p34_pool34_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0007 : BasePool := (.leaf ⟨((-1255, -1228, 5596), (-1460,
    -5471, -1528), (5540, -1720, 865)), 2, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0008 : BasePool := (.leaf ⟨((4735, 2524, -2368), (-3460,
    3545,
    -3140), (80, 3932, 4351)), 2, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0009 : BasePool := (.node gPool2p34_pool34_part_0007
    gPool2p34_pool34_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0010 : BasePool := (.leaf ⟨((-4505, 3244, 1892), (340,
    3295,
    -4840), (-3740, -3608, -2719)), 2, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0011 : BasePool := (.leaf ⟨((2615, -136, 5248), (-5240,
    -425,
    2600), (320, -5848, -311)), 2, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0012 : BasePool := (.node gPool2p34_pool34_part_0010
    gPool2p34_pool34_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0013 : BasePool := (.node gPool2p34_pool34_part_0009
    gPool2p34_pool34_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0014 : BasePool := (.node gPool2p34_pool34_part_0006
    gPool2p34_pool34_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0015 : BasePool := (.leaf ⟨((1055, 1496, 5572),
    (-4760, -2975, 1700), (3260, -4828, 679)), 2, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0016 : BasePool := (.leaf ⟨((2215, 2980, -4540), (-740,
    5023, 2936), (5380, -536, 2273)), 2, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0017 : BasePool := (.node gPool2p34_pool34_part_0015
    gPool2p34_pool34_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0018 : BasePool := (.leaf ⟨((5215, -140, -2680), (2420,
    2777, 4564), (1160, -5164, 2527)), 2, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0019 : BasePool := (.leaf ⟨((1055, 4840, 3140), (-4568,
    -1249,
    3460), (3524, -3068, 3545)), 3, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0020 : BasePool := (.node gPool2p34_pool34_part_0018
    gPool2p34_pool34_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0021 : BasePool := (.node gPool2p34_pool34_part_0017
    gPool2p34_pool34_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0022 : BasePool := (.leaf ⟨((2023, -5236, -1700),
    (236, -1727, 5600), (-5500, -2000, -385)), 3, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0023 : BasePool := (.leaf ⟨((-3241, -4088, -2680),
    (3400, 425, -4760), (3512, -4184, 2135)), 3, 1, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0024 : BasePool := (.node gPool2p34_pool34_part_0022
    gPool2p34_pool34_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0025 : BasePool := (.leaf ⟨((3935, 280, 4340),
    (4088, 1759, -3820), (-1484, 5588, 985)), 3, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0026 : BasePool := (.leaf ⟨((-833, -544, -5780), (-1456,
    -5633, 740), (-5620, 1540, 665)), 3, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0027 : BasePool := (.node gPool2p34_pool34_part_0025
    gPool2p34_pool34_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0028 : BasePool := (.node gPool2p34_pool34_part_0024
    gPool2p34_pool34_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0029 : BasePool := (.node gPool2p34_pool34_part_0021
    gPool2p34_pool34_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0030 : BasePool := (.node gPool2p34_pool34_part_0014
    gPool2p34_pool34_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0031 : BasePool := (.leaf ⟨((-4967, 1244, 2860), (2756,
    -767, 5120), (1460, 5680, 65)), 3, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0032 : BasePool := (.leaf ⟨((1111,
    -5752, 280), (-3400, -425, 4760), (-4648, -1064, -3415)), 3, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0033 : BasePool := (.node gPool2p34_pool34_part_0031
    gPool2p34_pool34_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0034 : BasePool := (.leaf ⟨((-5215, 2680, 140), (-2648,
    -5089, -1220), (-436, -1148, 5735)), 3, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0035 : BasePool := (.leaf ⟨((289, -5548, -1880), (-340,
    -1895, 5540), (-5848, -164, -415)), 3, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0036 : BasePool := (.node gPool2p34_pool34_part_0034
    gPool2p34_pool34_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0037 : BasePool := (.node gPool2p34_pool34_part_0033
    gPool2p34_pool34_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0038 : BasePool := (.leaf ⟨((4385, 340, -3880), (-1900,
    5287, -1684), (3400, 2516, 4063)), 3, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0039 : BasePool := (.leaf ⟨((1985, 544, 5492), (1040,
    5695,
    -940), (-5420, 1292, 1831)), 3, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0040 : BasePool := (.node gPool2p34_pool34_part_0038
    gPool2p34_pool34_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0041 : BasePool := (.leaf ⟨((-665, 4964, 3052), (740,
    -2975,
    5000), (5780, 952, -289)), 3, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0042 : BasePool := (.leaf ⟨((-4735, 2140, 2720), (-380,
    -4903, 3196), (3440, 2404, 4097)), 3, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0043 : BasePool := (.node gPool2p34_pool34_part_0041
    gPool2p34_pool34_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0044 : BasePool := (.node gPool2p34_pool34_part_0040
    gPool2p34_pool34_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0045 : BasePool := (.node gPool2p34_pool34_part_0037
    gPool2p34_pool34_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0046 : BasePool := (.leaf ⟨((1855, -364, -5552), (-4940,
    2585, -1820), (2560, 5252, 511)), 3, 5, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0047 : BasePool := (.leaf ⟨((2615, 1600, 5000), (5120,
    457,
    -2824), (-1160, 5624, -1193)), 3, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0048 : BasePool := (.node gPool2p34_pool34_part_0046
    gPool2p34_pool34_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0049 : BasePool := (.leaf ⟨((-4415, 3824, 532), (3040,
    2945,
    4060), (2380, 3332, -4199)), 3, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0050 : BasePool := (.leaf ⟨((1025, 352, -5764), (4400,
    -3839, 548), (-3740, -4420, -935)), 3, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0051 : BasePool := (.node gPool2p34_pool34_part_0049
    gPool2p34_pool34_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0052 : BasePool := (.node gPool2p34_pool34_part_0048
    gPool2p34_pool34_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0053 : BasePool := (.leaf ⟨((1225, 296, 5728), (1240,
    5705,
    -560), (-5600, 1328, 1129)), 3, 5, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0054 : BasePool := (.leaf ⟨((935, 4420, 3740), (1220,
    3553,
    -4504), (-5660, 1496, -353)), 3, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0055 : BasePool := (.node gPool2p34_pool34_part_0053
    gPool2p34_pool34_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0056 : BasePool := (.leaf ⟨((-4385, -1900, 3400), (-3820,
    3097, -3196), (-760, -4604, -3553)), 3, 6, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0057 : BasePool := (.leaf ⟨((-385, 4900, 3200), (3460,
    2777,
    -3836), (-4720, 1636, -3073)), 3, 6, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0058 : BasePool := (.node gPool2p34_pool34_part_0056
    gPool2p34_pool34_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0059 : BasePool := (.node gPool2p34_pool34_part_0055
    gPool2p34_pool34_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0060 : BasePool := (.node gPool2p34_pool34_part_0052
    gPool2p34_pool34_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0061 : BasePool := (.node gPool2p34_pool34_part_0045
    gPool2p34_pool34_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0062 : BasePool := (.node gPool2p34_pool34_part_0030
    gPool2p34_pool34_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0063 : BasePool := (.leaf ⟨((-2905, -2492, -4444),
    (-3740,
    -2431,
    3808), (-3460, 4720, -385)), 3, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0064 : BasePool := (.leaf ⟨((935, 4420, 3740), (-5380,
    -737,
    2216),
    (2140, -3784, 3937)), 3, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0065 : BasePool := (.node gPool2p34_pool34_part_0063
    gPool2p34_pool34_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0066 : BasePool := (.leaf ⟨((-5015, -544, 2992), (1760,
    -5225, 2000),
    (2480, 2608, 4631)), 3, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0067 : BasePool := (.leaf ⟨((-3145, 2992, 3944), (1040,
    -4169, 3992), (4840,
    2840, 1705)), 3, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0068 : BasePool := (.node gPool2p34_pool34_part_0066
    gPool2p34_pool34_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0069 : BasePool := (.node gPool2p34_pool34_part_0065
    gPool2p34_pool34_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0070 : BasePool := (.leaf ⟨((3455, -4448, -1636), (3440,
    961, 4652),
    (-3260, -3700, 3175)), 3, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0071 : BasePool := (.leaf ⟨((3415, -3640, -3080), (3640,
    -457, 4576),
    (-3080, -4576, 1993)), 3, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0072 : BasePool := (.node gPool2p34_pool34_part_0070
    gPool2p34_pool34_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0073 : BasePool := (.leaf ⟨((5705, -1112, -784), (-40,
    3241,
    -4888), (1360, 4760, 3145)), 3, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0074 : BasePool := (.leaf ⟨((-4865, 224, 3268), (1360,
    -5185, 2380),
    (2980, 2732, 4249)), 3, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0075 : BasePool := (.node gPool2p34_pool34_part_0073
    gPool2p34_pool34_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0076 : BasePool := (.node gPool2p34_pool34_part_0072
    gPool2p34_pool34_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0077 : BasePool := (.node gPool2p34_pool34_part_0069
    gPool2p34_pool34_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0078 : BasePool := (.leaf ⟨((985, -4708, -3356),
    (-1180, 3169, -4792), (5660, 1480, -415)), 3, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0079 : BasePool := (.leaf ⟨((-1255, 5308, 2156),
    (-3740, -2431, 3808), (4340, -560, 3905)), 3, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0080 : BasePool := (.node gPool2p34_pool34_part_0078
    gPool2p34_pool34_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0081 : BasePool := (.leaf ⟨((-2975, -3592,
    3556), (-3400, -1631, -4492), (3740, -4340, -1255)), 3, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0082 : BasePool := (.leaf ⟨((2975, -4664,
    -1948), (4760, 1825, 2900), (-1700, -3052, 4711)), 3, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0083 : BasePool := (.node gPool2p34_pool34_part_0081
    gPool2p34_pool34_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0084 : BasePool := (.node gPool2p34_pool34_part_0080
    gPool2p34_pool34_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0085 : BasePool := (.leaf ⟨((-425, 5096, 2872), (4760,
    1975,
    -2800), (-3400, 2128, -4279)), 3, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0086 : BasePool := (.leaf ⟨((-1975, 2800, -4760), (5488,
    1559, -1360), (616, -4912, -3145)), 4, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0087 : BasePool := (.node gPool2p34_pool34_part_0085
    gPool2p34_pool34_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0088 : BasePool := (.leaf ⟨((-4249, 3268, 2380), (-2980,
    -4865, 1360), (2732, -224, 5185)), 4, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0089 : BasePool := (.leaf ⟨((4777, -3064, -1480), (136,
    -2377, 5360), (-3400, -4400, -1865)), 4, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0090 : BasePool := (.node gPool2p34_pool34_part_0088
    gPool2p34_pool34_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0091 : BasePool := (.node gPool2p34_pool34_part_0087
    gPool2p34_pool34_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0092 : BasePool := (.node gPool2p34_pool34_part_0084
    gPool2p34_pool34_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0093 : BasePool := (.node gPool2p34_pool34_part_0077
    gPool2p34_pool34_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0094 : BasePool := (.leaf ⟨((2975, -5000, -740), (952,
    -289,
    5780), (-4964, -3052, 665)), 4,
    1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0095 : BasePool := (.leaf ⟨((439, 80, -5848), (-752,
    -5815,
    -136), (-5800, 760, -425)), 4, 2, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0096 : BasePool := (.node gPool2p34_pool34_part_0094
    gPool2p34_pool34_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0097 : BasePool := (.leaf ⟨((-4249, 2380, 3268), (2732,
    5185, -224), (-2980, 1360, -4865)), 4, 2, 3,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0098 : BasePool := (.leaf ⟨((-2777, -4900, -1636), (3460,
    -385, -4720), (3836, -3200, 3073)), 4, 2, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0099 : BasePool := (.node gPool2p34_pool34_part_0097
    gPool2p34_pool34_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0100 : BasePool := (.node gPool2p34_pool34_part_0096
    gPool2p34_pool34_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0101 : BasePool := (.leaf ⟨((-3521, -4180, -2128), (3572,
    -665, -4604), (3040, -4060,
    2945)), 4, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0102 : BasePool := (.leaf ⟨((5695, -1360, -340), (544,
    3455,
    -4708), (1292, 4540, 3481)),
    4, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0103 : BasePool := (.node gPool2p34_pool34_part_0101
    gPool2p34_pool34_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0104 : BasePool := (.leaf ⟨((3785, -1064, -4352), (-40,
    -5705, 1360), (-4480, -848,
    -3689)), 4, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0105 : BasePool := (.leaf ⟨((1535, 4672, 3196), (-80,
    3329,
    -4828), (-5660, 1220, 935)),
    4, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0106 : BasePool := (.node gPool2p34_pool34_part_0104
    gPool2p34_pool34_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0107 : BasePool := (.node gPool2p34_pool34_part_0103
    gPool2p34_pool34_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0108 : BasePool := (.node gPool2p34_pool34_part_0100
    gPool2p34_pool34_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0109 : BasePool := (.leaf ⟨((3935, -4340, 280), (4340,
    3943,
    124), (-280,
    124, 5857)), 4, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0110 : BasePool := (.leaf ⟨((-5185, -2144, 1708), (-1360,
    5185, 2380), (-2380, 1708,
    -5081)), 4, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0111 : BasePool := (.node gPool2p34_pool34_part_0109
    gPool2p34_pool34_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0112 : BasePool := (.leaf ⟨((385, 5600, 1700), (2000,
    -1727,
    5236), (5500, 236,
    -2023)), 4, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0113 : BasePool := (.leaf ⟨((2615, -2936, -4352), (1160,
    5065, -2720), (5120, 352, 2839)),
    4, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0114 : BasePool := (.node gPool2p34_pool34_part_0112
    gPool2p34_pool34_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0115 : BasePool := (.node gPool2p34_pool34_part_0111
    gPool2p34_pool34_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0116 : BasePool := (.leaf ⟨((3415, -3976, -2632), (3640,
    4265, -1720), (3080, -632,
    4951)), 4, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0117 : BasePool := (.leaf ⟨((765, -5610, -1530), (5814,
    765,
    102), (102, -1530, 5661)), 0,
    2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0118 : BasePool := (.node gPool2p34_pool34_part_0116
    gPool2p34_pool34_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0119 : BasePool := (.leaf ⟨((-115, -5290, 2530), (-5842,
    -115, -506), (506, -2530, -5267)), 2,
    2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0120 : BasePool := (.leaf ⟨((3565, -1334, -4462), (2530,
    -4163, 3266), (-3910, -3910, -1955)), 2, 5, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0121 : BasePool := (.node gPool2p34_pool34_part_0119
    gPool2p34_pool34_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0122 : BasePool := (.node gPool2p34_pool34_part_0118
    gPool2p34_pool34_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0123 : BasePool := (.node gPool2p34_pool34_part_0115
    gPool2p34_pool34_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0124 : BasePool := (.node gPool2p34_pool34_part_0108
    gPool2p34_pool34_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0125 : BasePool := (.node gPool2p34_pool34_part_0093
    gPool2p34_pool34_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0126 : BasePool := (.node gPool2p34_pool34_part_0062
    gPool2p34_pool34_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0127 : BasePool := (.leaf ⟨((4669, 1150, -3358), (230,
    -5635,
    -1610), (-3542, 1150, -4531)), 2, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0128 : BasePool := (.leaf ⟨((799, 3332, 4760), (3332,
    -4199,
    2380),
    (4760, 2380, -2465)), 4, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0129 : BasePool := (.node gPool2p34_pool34_part_0127
    gPool2p34_pool34_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0130 : BasePool := (.leaf ⟨((-2975, 3400, 3740), (4216,
    4063, -340),
    (-2788, 2516, -4505)), 2, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0131 : BasePool := (.leaf ⟨((-665, 5620, -1540), (4060,
    -665, -4180),
    (-4180, -1540, -3815)), 2, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0132 : BasePool := (.node gPool2p34_pool34_part_0130
    gPool2p34_pool34_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0133 : BasePool := (.node gPool2p34_pool34_part_0129
    gPool2p34_pool34_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0134 : BasePool := (.leaf ⟨((-4505, -3740, -340), (-1460,
    1255, 5540), (-3460, 4340, -1895)), 2, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0135 : BasePool := (.leaf ⟨((1395, -990, -5610), (2574,
    -5043,
    1530), (-5082, -2826, -765)), 0, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0136 : BasePool := (.node gPool2p34_pool34_part_0134
    gPool2p34_pool34_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0137 : BasePool := (.leaf ⟨((2205, 5082, -1926), (3990,
    -2925, -3150), (-3690, -126, -4557)), 0, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0138 : BasePool := (.leaf ⟨((665, -2140, -5420), (-5780,
    -935, -340), (-740, 5380, -2215)), 2, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0139 : BasePool := (.node gPool2p34_pool34_part_0137
    gPool2p34_pool34_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0140 : BasePool := (.node gPool2p34_pool34_part_0136
    gPool2p34_pool34_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0141 : BasePool := (.node gPool2p34_pool34_part_0133
    gPool2p34_pool34_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0142 : BasePool := (.leaf ⟨((1535,
    5380, 1760), (-3460, 2335, -4120), (-4480, 40, 3785)), 3, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0143 : BasePool := (.leaf ⟨((-1865, 80,
    5560), (5360, -1535, 1820), (1480, 5660, 415)), 3, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0144 : BasePool := (.node gPool2p34_pool34_part_0142
    gPool2p34_pool34_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0145 : BasePool := (.leaf ⟨((-3789, 3798,
    2370), (3402, 4461, -1710), (-2910, 270, -5085)), 0, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0146 : BasePool := (.leaf ⟨((3267, 2706, 4050),
    (2910, -4995, 990), (3906, 1458, -4125)), 0, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0147 : BasePool := (.node gPool2p34_pool34_part_0145
    gPool2p34_pool34_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0148 : BasePool := (.node gPool2p34_pool34_part_0144
    gPool2p34_pool34_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0149 : BasePool := (.leaf ⟨((675, -1950,
    -5490), (-5826, -243, -630), (-18, 5526, -1965)), 0, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0150 : BasePool := (.leaf ⟨((-45, 5610, -1710),
    (5178, -765, -2646), (-2754, -1530, -4947)), 0, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0151 : BasePool := (.node gPool2p34_pool34_part_0149
    gPool2p34_pool34_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0152 : BasePool := (.leaf ⟨((2205, -5406,
    -558), (-2910, -1683, 4806), (-4590, -1530, -3315)), 0, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0153 : BasePool := (.leaf ⟨((2135, -1240,
    -5320), (5416, 1225, 1888), (712, -5600, 1591)), 1, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0154 : BasePool := (.node gPool2p34_pool34_part_0152
    gPool2p34_pool34_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0155 : BasePool := (.node gPool2p34_pool34_part_0151
    gPool2p34_pool34_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0156 : BasePool := (.node gPool2p34_pool34_part_0148
    gPool2p34_pool34_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0157 : BasePool := (.node gPool2p34_pool34_part_0141
    gPool2p34_pool34_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0158 : BasePool := (.leaf ⟨((4769, 3020, 1592), (-1292,
    -935, 5644), (3160, -4940, -95)), 1, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0159 : BasePool := (.leaf ⟨((511, -1820, -5552), (5252,
    2585, -364), (2560, -4940, 1855)), 1, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0160 : BasePool := (.node gPool2p34_pool34_part_0158
    gPool2p34_pool34_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0161 : BasePool := (.leaf ⟨((65, 2240, 5420), (-784,
    5375,
    -2212), (-5812, -700, 359)), 1, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0162 : BasePool := (.leaf ⟨((-4135,
    476, -4132), (-3740, -2975, 3400), (-1820, 5032, 2401)), 1, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0163 : BasePool := (.node gPool2p34_pool34_part_0161
    gPool2p34_pool34_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0164 : BasePool := (.node gPool2p34_pool34_part_0160
    gPool2p34_pool34_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0165 : BasePool := (.leaf ⟨((-415, 4580, -3640), (1820,
    -3367, -4444), (-5560, -1444, -1183)), 1, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0166 : BasePool := (.leaf ⟨((985, 4540, 3580), (1180,
    -3713,
    4384), (5660, -16, -1537)), 1, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0167 : BasePool := (.node gPool2p34_pool34_part_0165
    gPool2p34_pool34_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0168 : BasePool := (.leaf ⟨((-863, 3316, 4760), (-4916,
    2137, -2380), (-3080, -4340, 2465)), 2, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0169 : BasePool := (.leaf ⟨((2791, 2788, 4340), (4900,
    -2975, -1240), (1612, 4216, -3745)), 2, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0170 : BasePool := (.node gPool2p34_pool34_part_0168
    gPool2p34_pool34_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0171 : BasePool := (.node gPool2p34_pool34_part_0167
    gPool2p34_pool34_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0172 : BasePool := (.node gPool2p34_pool34_part_0164
    gPool2p34_pool34_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0173 : BasePool := (.leaf ⟨((-193, 3476, 4720), (-3124,
    -4057, 2860), (4960, -2420, 1985)), 2, 1,
    9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0174 : BasePool := (.leaf ⟨((4681, 808, 3440), (-1880,
    -4265, 3560), (2992, -3944, -3145)), 2, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0175 : BasePool := (.node gPool2p34_pool34_part_0173
    gPool2p34_pool34_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0176 : BasePool := (.leaf ⟨((-2471, -5228, 980), (-4940,
    1855, -2560), (1972, -1904, -5185)), 2, 1, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0177 : BasePool := (.leaf ⟨((-737, -2216, -5380), (-3784,
    -3937, 2140), (-4420, 3740, -935)), 2, 1, 12,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0178 : BasePool := (.node gPool2p34_pool34_part_0176
    gPool2p34_pool34_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0179 : BasePool := (.node gPool2p34_pool34_part_0175
    gPool2p34_pool34_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0180 : BasePool := (.leaf ⟨((863, 5684, -1160), (5684,
    -1063, -980), (-1160, -980, -5665)),
    2, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0181 : BasePool := (.leaf ⟨((2663, 3260, 4084), (3460,
    2335,
    -4120), (-3916, 4280, -863)), 2, 2,
    6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0182 : BasePool := (.node gPool2p34_pool34_part_0180
    gPool2p34_pool34_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0183 : BasePool := (.leaf ⟨((4505, 2516, 2788), (1460,
    -5185, 2320), (3460, -1088, -4609)), 2, 5,
    2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0184 : BasePool := (.leaf ⟨((-425, 5848, -136), (2600,
    311,
    5248), (5240, 320, -2615)), 2, 5, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0185 : BasePool := (.node gPool2p34_pool34_part_0183
    gPool2p34_pool34_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0186 : BasePool := (.node gPool2p34_pool34_part_0182
    gPool2p34_pool34_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0187 : BasePool := (.node gPool2p34_pool34_part_0179
    gPool2p34_pool34_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0188 : BasePool := (.node gPool2p34_pool34_part_0172
    gPool2p34_pool34_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0189 : BasePool := (.node gPool2p34_pool34_part_0157
    gPool2p34_pool34_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0190 : BasePool := (.leaf ⟨((-4865, 3040, 1220), (2800,
    4993,
    -1276), (-1700, -476, -5593)), 2, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0191 : BasePool := (.leaf ⟨((-1865, -5360, -1480), (4400,
    -2377,
    3064), (-3400, -136, 4777)), 2, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0192 : BasePool := (.node gPool2p34_pool34_part_0190
    gPool2p34_pool34_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0193 : BasePool := (.leaf ⟨((4223, -3836, -1360), (3164,
    4327, -2380), (2560, 980, 5185)), 3, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0194 : BasePool := (.leaf ⟨((-3905, 560, -4340), (3808,
    -2431,
    -3740), (-2156, -5308, 1255)), 3, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0195 : BasePool := (.node gPool2p34_pool34_part_0193
    gPool2p34_pool34_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0196 : BasePool := (.node gPool2p34_pool34_part_0192
    gPool2p34_pool34_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0197 : BasePool := (.leaf ⟨((415, 1820, 5560),
    (4580, 3367, -1444), (-3640, 4444, -1183)), 3, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0198 : BasePool := (.leaf ⟨((2273, -2936, 4540), (-536,
    -5023, -2980), (5380, 740, -2215)), 4, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0199 : BasePool := (.node gPool2p34_pool34_part_0197
    gPool2p34_pool34_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0200 : BasePool := (.leaf ⟨((3553, -3196, -3400),
    (3196, -1447, 4700), (-3400, -4700, 865)), 4, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0201 : BasePool := (.leaf ⟨((-217, -1580, 5644), (-2380,
    5185, 1360), (-5356, -2240, -833)), 4, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0202 : BasePool := (.node gPool2p34_pool34_part_0200
    gPool2p34_pool34_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0203 : BasePool := (.node gPool2p34_pool34_part_0199
    gPool2p34_pool34_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0204 : BasePool := (.node gPool2p34_pool34_part_0196
    gPool2p34_pool34_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0205 : BasePool := (.leaf ⟨((833, 1360,
    5644), (2240, 5185, -1580), (-5356, 2380, 217)), 4, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0206 : BasePool := (.leaf ⟨((-3785, 3560, 2720),
    (-536, -3895, 4352), (4448, 2560, 2839)), 4, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0207 : BasePool := (.node gPool2p34_pool34_part_0205
    gPool2p34_pool34_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0208 : BasePool := (.leaf ⟨((-4183, -1160, -3944),
    (1160, 5065, -2720), (3944, -2720, -3383)), 4, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0209 : BasePool := (.leaf ⟨((-4513, 3700, -584), (3020,
    4135, 2860), (2216, 1900, -5087)), 4, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0210 : BasePool := (.node gPool2p34_pool34_part_0208
    gPool2p34_pool34_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0211 : BasePool := (.node gPool2p34_pool34_part_0207
    gPool2p34_pool34_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0212 : BasePool := (.leaf ⟨((-1055, -5560,
    -1540), (-5416, 415, 2212), (-1988, 1820, -5209)), 4, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0213 : BasePool := (.leaf ⟨((2719, -2200,
    -4708), (-5192, -1375, -2356), (-220, 5260, -2585)), 4, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0214 : BasePool := (.node gPool2p34_pool34_part_0212
    gPool2p34_pool34_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0215 : BasePool := (.leaf ⟨((-3937,
    2140, 3784), (3740, -935, 4420), (2216, 5380, -737)), 4, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0216 : BasePool := (.leaf ⟨((1895, 1396,
    -5372), (340, -5695, -1360), (-5540, 128, -1921)), 4, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0217 : BasePool := (.node gPool2p34_pool34_part_0215
    gPool2p34_pool34_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0218 : BasePool := (.node gPool2p34_pool34_part_0214
    gPool2p34_pool34_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0219 : BasePool := (.node gPool2p34_pool34_part_0211
    gPool2p34_pool34_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0220 : BasePool := (.node gPool2p34_pool34_part_0204
    gPool2p34_pool34_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0221 : BasePool := (.leaf ⟨((-385, -5852, 64), (380, -89,
    -5852), (5840, -380, 385)), 4, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0222 : BasePool := (.leaf ⟨((-115, -5750, 1150), (-4370,
    851, 3818), (-3910, -782, -4301)), 4, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0223 : BasePool := (.node gPool2p34_pool34_part_0221
    gPool2p34_pool34_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0224 : BasePool := (.leaf ⟨((1955, -3910, 3910), (1610,
    -3565, -4370), (5290, 2530, -115)), 2, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0225 : BasePool := (.leaf ⟨((-765, 5670, 1290), (1530,
    -1059, 5562), (5610, 1062, -1341)), 0, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0226 : BasePool := (.node gPool2p34_pool34_part_0224
    gPool2p34_pool34_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0227 : BasePool := (.node gPool2p34_pool34_part_0223
    gPool2p34_pool34_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0228 : BasePool := (.leaf ⟨((765, -4590, 3570), (-990,
    -3651, -4482), (5730, -18, -1251)), 0, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0229 : BasePool := (.leaf ⟨((2355, -4986, 1998), (810,
    -1827, -5514), (5310, 2490, -45)), 0, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0230 : BasePool := (.node gPool2p34_pool34_part_0228
    gPool2p34_pool34_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0231 : BasePool := (.leaf ⟨((-5015, -2720, -1360), (3040,
    -4553, -2104), (-80, -2504, 5303)), 2, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0232 : BasePool := (.leaf ⟨((3815, -2420, -3740), (4180,
    3647, 1904), (1540, -3904, 4097)), 4, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0233 : BasePool := (.node gPool2p34_pool34_part_0231
    gPool2p34_pool34_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0234 : BasePool := (.node gPool2p34_pool34_part_0230
    gPool2p34_pool34_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0235 : BasePool := (.node gPool2p34_pool34_part_0227
    gPool2p34_pool34_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0236 : BasePool := (.leaf ⟨((1895, 5548, -164), (340,
    -289,
    -5848), (-5540, 1880, -415)), 4, 6, 8,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0237 : BasePool := (.leaf ⟨((3315, -4770, -810), (1530,
    1965, -5310), (4590, 2790, 2355)), 0, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0238 : BasePool := (.node gPool2p34_pool34_part_0236
    gPool2p34_pool34_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0239 : BasePool := (.leaf ⟨((5735, -1060, 620), (1180,
    3937,
    -4184), (340, 4216, 4063)), 1, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0240 : BasePool := (.leaf ⟨((-1955, 3910, 3910), (5198,
    -115, 2714), (1886, 4370, -3427)), 1, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0241 : BasePool := (.node gPool2p34_pool34_part_0239
    gPool2p34_pool34_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0242 : BasePool := (.node gPool2p34_pool34_part_0238
    gPool2p34_pool34_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0243 : BasePool := (.leaf ⟨((-1955, 1886, -5198), (-3910,
    3427, 2714), (3910, 4370, 115)), 3, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0244 : BasePool := (.leaf ⟨((-2431, 2992, -4420), (3808,
    -2431, -3740), (-3740, -4420, -935)), 3, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0245 : BasePool := (.node gPool2p34_pool34_part_0243
    gPool2p34_pool34_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0246 : BasePool := (.leaf ⟨((3315, -2754, -3978), (3330,
    4797, -546), (3510, -1950, 4275)), 0, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0247 : BasePool := (.leaf ⟨((-1053, -4770, 3246), (-2754,
    3315, 3978), (-5070, -810, -2835)), 0, 2, 16,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0248 : BasePool := (.node gPool2p34_pool34_part_0246
    gPool2p34_pool34_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0249 : BasePool := (.node gPool2p34_pool34_part_0245
    gPool2p34_pool34_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0250 : BasePool := (.node gPool2p34_pool34_part_0242
    gPool2p34_pool34_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0251 : BasePool := (.node gPool2p34_pool34_part_0235
    gPool2p34_pool34_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0252 : BasePool := (.node gPool2p34_pool34_part_0220
    gPool2p34_pool34_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0253 : BasePool := (.node gPool2p34_pool34_part_0189
    gPool2p34_pool34_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0254 : BasePool := (.node gPool2p34_pool34_part_0126
    gPool2p34_pool34_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0255 : BasePool := (.leaf ⟨((765, -1530, -5610),
    (5670, -1059, 1062), (-1290, -5562, 1341)), 0, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0256 : BasePool := (.leaf ⟨((4707, -3330, -1074),
    (2574, 4515, -2718), (2370, 1710, 5085)), 0, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0257 : BasePool := (.node gPool2p34_pool34_part_0255
    gPool2p34_pool34_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0258 : BasePool := (.leaf ⟨((3747, -2790, 3546),
    (-954, -4995, -2922), (4410, 1290, -3645)), 0, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0259 : BasePool := (.leaf ⟨((5785, 940, -220), (-220,
    2585, 5260), (940, -5180, 2585)), 2, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0260 : BasePool := (.node gPool2p34_pool34_part_0258
    gPool2p34_pool34_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0261 : BasePool := (.node gPool2p34_pool34_part_0257
    gPool2p34_pool34_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0262 : BasePool := (.leaf ⟨((-4135, 3700, 1900),
    (4100, 3175, 2740), (700, 3260, -4825)), 4, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0263 : BasePool := (.leaf ⟨((1251, -4482, -3570), (18,
    -3651, 4590), (-5730, -990, -765)), 0, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0264 : BasePool := (.node gPool2p34_pool34_part_0262
    gPool2p34_pool34_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0265 : BasePool := (.leaf ⟨((3267, -2910, 3906),
    (-2706, -4995, -1458), (4050, -990, -4125)), 0, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0266 : BasePool := (.leaf ⟨((4199, -2380, 3332),
    (3668, 65, -4576), (1820, 5360, 1535)), 1, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0267 : BasePool := (.node gPool2p34_pool34_part_0265
    gPool2p34_pool34_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0268 : BasePool := (.node gPool2p34_pool34_part_0264
    gPool2p34_pool34_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0269 : BasePool := (.node gPool2p34_pool34_part_0261
    gPool2p34_pool34_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0270 : BasePool := (.leaf ⟨((3041,
    4100, 2888), (388, 3175, -4916), (-5000, 2740, 1375)), 1, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0271 : BasePool := (.leaf ⟨((-665, 1540,
    5620), (-740, -5633, 1456), (5780, -544, 833)), 1, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0272 : BasePool := (.node gPool2p34_pool34_part_0270
    gPool2p34_pool34_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0273 : BasePool := (.leaf ⟨((-1255, 2156,
    -5308), (4340, 3905, 560), (3740, -3808, -2431)), 1, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0274 : BasePool := (.leaf ⟨((1943, 3824, 4000),
    (-4624, -1207, 3400), (3040, -4280, 2615)), 2, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0275 : BasePool := (.node gPool2p34_pool34_part_0273
    gPool2p34_pool34_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0276 : BasePool := (.node gPool2p34_pool34_part_0272
    gPool2p34_pool34_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0277 : BasePool := (.leaf ⟨((2999,
    -3568, -3560), (-4720, -535, -3440), (1768, 4624, -3145)), 2, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0278 : BasePool := (.leaf ⟨((-5633,
    1456, 740), (544, -833, 5780), (1540, 5620, 665)), 2, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0279 : BasePool := (.node gPool2p34_pool34_part_0277
    gPool2p34_pool34_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0280 : BasePool := (.leaf ⟨((-1855,
    4940, 2560), (364, -2585, 5252), (5552, 1820, 511)), 2, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0281 : BasePool := (.leaf ⟨((985, -3356,
    -4708), (5660, -415, 1480), (-1180, -4792, 3169)), 2, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0282 : BasePool := (.node gPool2p34_pool34_part_0280
    gPool2p34_pool34_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0283 : BasePool := (.node gPool2p34_pool34_part_0279
    gPool2p34_pool34_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0284 : BasePool := (.node gPool2p34_pool34_part_0276
    gPool2p34_pool34_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0285 : BasePool := (.node gPool2p34_pool34_part_0269
    gPool2p34_pool34_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0286 : BasePool := (.leaf ⟨((-4415, 1004, -3728), (2740,
    -3175, -4100), (-2720, -4828, 1921)), 3, 5, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0287 : BasePool := (.leaf ⟨((5815, 560, 520), (-560, 407,
    5824), (520, -5824, 457)), 3, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0288 : BasePool := (.node gPool2p34_pool34_part_0286
    gPool2p34_pool34_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0289 : BasePool := (.leaf ⟨((385, -4720, 3460), (3200,
    3073,
    3836), (-4900, 1636, 2777)), 3, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0290 : BasePool := (.leaf ⟨((-1753, 1396, -5420), (5204,
    2497, -1040), (2060, -5120, -1985)), 4, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0291 : BasePool := (.node gPool2p34_pool34_part_0289
    gPool2p34_pool34_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0292 : BasePool := (.node gPool2p34_pool34_part_0288
    gPool2p34_pool34_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0293 : BasePool := (.leaf ⟨((-425, 4760, -3400), (-5096,
    -1975, -2128), (-2872, 2800, 4279)), 4, 2, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0294 : BasePool := (.leaf ⟨((-665, -3052, 4964), (-5780,
    -289, -952), (740, -5000, -2975)), 4, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0295 : BasePool := (.node gPool2p34_pool34_part_0293
    gPool2p34_pool34_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0296 : BasePool := (.leaf ⟨((415, 3304, 4828), (-3640,
    3935,
    -2380), (-4580, -2828, 2329)), 1, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0297 : BasePool := (.leaf ⟨((-115, 3910, -4370), (-5198,
    1955, 1886), (2714, 3910, 3427)), 4, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0298 : BasePool := (.node gPool2p34_pool34_part_0296
    gPool2p34_pool34_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0299 : BasePool := (.node gPool2p34_pool34_part_0295
    gPool2p34_pool34_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0300 : BasePool := (.node gPool2p34_pool34_part_0292
    gPool2p34_pool34_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0301 : BasePool := (.leaf ⟨((-3521, 3572, 3040), (4180,
    665,
    4060), (2128, 4604, -2945)), 3, 1, 13,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0302 : BasePool := (.leaf ⟨((2023, -5236, 1700), (236,
    -1727, -5600), (5500, 2000, -385)), 4, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0303 : BasePool := (.node gPool2p34_pool34_part_0301
    gPool2p34_pool34_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0304 : BasePool := (.leaf ⟨((-535, 1360, 5680), (5680,
    -1207, 824), (1360, 5576, -1207)), 4, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0305 : BasePool := (.leaf ⟨((-1485, -5670, -210), (3570,
    -765, -4590), (4410, -1290, 3645)), 0, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0306 : BasePool := (.node gPool2p34_pool34_part_0304
    gPool2p34_pool34_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0307 : BasePool := (.node gPool2p34_pool34_part_0303
    gPool2p34_pool34_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0308 : BasePool := (.leaf ⟨((989, 2530, 5198), (-5750,
    -115,
    1150), (598, -5290, 2461)), 3, 3, 13,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0309 : BasePool := (.leaf ⟨((-1955, -5474, -782), (-5290,
    2093, -1426), (1610, 230, -5635)), 1, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0310 : BasePool := (.node gPool2p34_pool34_part_0308
    gPool2p34_pool34_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0311 : BasePool := (.leaf ⟨((3427, -2714, -3910), (4370,
    -115, 3910), (-1886, -5198, 1955)), 2, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0312 : BasePool := (.leaf ⟨((1965, -2790, 4770), (-5310,
    -2355, 810), (1530, -4590, -3315)), 0, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0313 : BasePool := (.node gPool2p34_pool34_part_0311
    gPool2p34_pool34_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0314 : BasePool := (.node gPool2p34_pool34_part_0310
    gPool2p34_pool34_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0315 : BasePool := (.node gPool2p34_pool34_part_0307
    gPool2p34_pool34_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0316 : BasePool := (.node gPool2p34_pool34_part_0300
    gPool2p34_pool34_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0317 : BasePool := (.node gPool2p34_pool34_part_0285
    gPool2p34_pool34_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0318 : BasePool := (.leaf ⟨((2975, -1700, 4760), (-4964,
    -2023, 2380), (952,
    -5236, -2465)), 3, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0319 : BasePool := (.leaf ⟨((-3175, 4100, -2740), (3700,
    4135, 1900), (3260, -700,
    -4825)), 1, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0320 : BasePool := (.node gPool2p34_pool34_part_0318
    gPool2p34_pool34_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0321 : BasePool := (.leaf ⟨((-935, 340, 5780), (1220,
    5735,
    -140), (-5660, 1180,
    -985)), 2, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0322 : BasePool := (.leaf ⟨((-3295, -940, -4760), (340,
    5695, -1360), (4840, -1040,
    -3145)), 2, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0323 : BasePool := (.node gPool2p34_pool34_part_0321
    gPool2p34_pool34_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0324 : BasePool := (.node gPool2p34_pool34_part_0320
    gPool2p34_pool34_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0325 : BasePool := (.leaf ⟨((-4825, -3260, 700), (2740,
    -3175, 4100),
    (-1900, 3700, 4135)), 4, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0326 : BasePool := (.leaf ⟨((-665, 4180, -4060), (1540,
    -3815, -4180),
    (-5620, -1540, -665)), 2, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0327 : BasePool := (.node gPool2p34_pool34_part_0325
    gPool2p34_pool34_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0328 : BasePool := (.leaf ⟨((535, 3440, 4720), (80, 4735,
    -3460),
    (-5840, 380, 385)), 3, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0329 : BasePool := (.leaf ⟨((2733, -990, -5094), (-3006,
    -4995, -642), (-4230,
    2910, -2835)), 0, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0330 : BasePool := (.node gPool2p34_pool34_part_0328
    gPool2p34_pool34_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0331 : BasePool := (.node gPool2p34_pool34_part_0327
    gPool2p34_pool34_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0332 : BasePool := (.node gPool2p34_pool34_part_0324
    gPool2p34_pool34_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0333 : BasePool := (.leaf ⟨((-2205, -3990, 3690), (-5082,
    2925, 126), (-1926, -3150, -4557)), 0, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0334 : BasePool := (.leaf ⟨((4461, 270, -3798), (-1710,
    -5085,
    -2370), (-3402, 2910, -3789)), 0, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0335 : BasePool := (.node gPool2p34_pool34_part_0333
    gPool2p34_pool34_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0336 : BasePool := (.leaf ⟨((-2061, -102, 5490), (1398,
    5661, 630), (-5310, 1530, -1965)), 0, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0337 : BasePool := (.leaf ⟨((-5325, -1206, 2142), (2250,
    -333,
    5406), (-990, 5730, 765)), 0, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0338 : BasePool := (.node gPool2p34_pool34_part_0336
    gPool2p34_pool34_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0339 : BasePool := (.node gPool2p34_pool34_part_0335
    gPool2p34_pool34_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0340 : BasePool := (.leaf ⟨((2355, -3834, -3762), (2790,
    -2637, 4434), (-4590, -3570, 765)), 0, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0341 : BasePool := (.leaf ⟨((-3645, 2754, 3678), (4590,
    2397,
    2754), (-210, 4590, -3645)), 0, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0342 : BasePool := (.node gPool2p34_pool34_part_0340
    gPool2p34_pool34_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0343 : BasePool := (.leaf ⟨((5085, 2790, -870), (-1530,
    4029,
    3978), (2490, -3222, 4221)), 0, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0344 : BasePool := (.leaf ⟨((-765, -4230, 3990), (-1530,
    4029, 3978),
    (-5610, -522, -1629)), 0, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0345 : BasePool := (.node gPool2p34_pool34_part_0343
    gPool2p34_pool34_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0346 : BasePool := (.node gPool2p34_pool34_part_0342
    gPool2p34_pool34_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0347 : BasePool := (.node gPool2p34_pool34_part_0339
    gPool2p34_pool34_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0348 : BasePool := (.node gPool2p34_pool34_part_0332
    gPool2p34_pool34_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0349 : BasePool := (.leaf ⟨((5065, 1480,
    -2560), (1160, -5665, -980), (-2720, 340, -5185)), 2, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0350 : BasePool := (.leaf ⟨((1055, -4760, 3260),
    (-3560, -3145, -3440), (4540, -1360, -3455)), 3, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0351 : BasePool := (.node gPool2p34_pool34_part_0349
    gPool2p34_pool34_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0352 : BasePool := (.leaf ⟨((-2215, 2980,
    -4540), (3860, -2585, -3580), (-3820, -4340, -985)), 3, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0353 : BasePool := (.leaf ⟨((385, -4720,
    3460), (-5840, -535, -80), (380, -3440, -4735)), 3, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0354 : BasePool := (.node gPool2p34_pool34_part_0352
    gPool2p34_pool34_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0355 : BasePool := (.node gPool2p34_pool34_part_0351
    gPool2p34_pool34_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0356 : BasePool := (.leaf ⟨((-1629, -522, -5610), (3978,
    4029, -1530), (3990, -4230, -765)), 0, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0357 : BasePool := (.leaf ⟨((-1683, -5094, 2370), (1530,
    1965, 5310), (-5406, 2142, 765)), 0, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0358 : BasePool := (.node gPool2p34_pool34_part_0356
    gPool2p34_pool34_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0359 : BasePool := (.leaf ⟨((-4995, -990, 2910), (-3006,
    2733, -4230), (-642, -5094, -2835)), 0, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0360 : BasePool := (.leaf ⟨((2403, -654, -5310), (210,
    -5805, 810), (-5346, -522, -2355)), 0, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0361 : BasePool := (.node gPool2p34_pool34_part_0359
    gPool2p34_pool34_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0362 : BasePool := (.node gPool2p34_pool34_part_0358
    gPool2p34_pool34_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0363 : BasePool := (.node gPool2p34_pool34_part_0355
    gPool2p34_pool34_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0364 : BasePool := (.leaf ⟨((-2061, 1398, -5310), (-102,
    5661, 1530), (5490, 630, -1965)), 0, 4,
    13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0365 : BasePool := (.leaf ⟨((-1341, -5562, 1290), (1062,
    1059, 5670), (-5610, 1530, 765)), 0, 4, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0366 : BasePool := (.node gPool2p34_pool34_part_0364
    gPool2p34_pool34_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0367 : BasePool := (.leaf ⟨((-4995, -2922, 954), (-1290,
    3645, 4410), (-2790, 3546, -3747)), 0, 5,
    5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0368 : BasePool := (.leaf ⟨((2205, 5346, -978), (4590,
    -2397, -2754), (-2910, 270, -5085)), 0, 6, 5,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0369 : BasePool := (.node gPool2p34_pool34_part_0367
    gPool2p34_pool34_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0370 : BasePool := (.node gPool2p34_pool34_part_0366
    gPool2p34_pool34_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0371 : BasePool := (.leaf ⟨((1055, 5560, -1540), (-4840,
    1705, 2840), (3140, 760, 4895)), 3,
    0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0372 : BasePool := (.leaf ⟨((-1965, 3330, -4410), (4014,
    4077, 1290), (3798, -2586, -3645)), 0, 1,
    16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0373 : BasePool := (.node gPool2p34_pool34_part_0371
    gPool2p34_pool34_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0374 : BasePool := (.leaf ⟨((-3315, -810, -4770), (3978,
    2835, -3246), (2754, -5070, -1053)), 0,
    2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0375 : BasePool := (.leaf ⟨((4707, 2574, -2370), (3330,
    -4515, 1710), (-1074, -2718, -5085)), 0, 4, 7,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0376 : BasePool := (.node gPool2p34_pool34_part_0374
    gPool2p34_pool34_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0377 : BasePool := (.node gPool2p34_pool34_part_0373
    gPool2p34_pool34_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0378 : BasePool := (.node gPool2p34_pool34_part_0370
    gPool2p34_pool34_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0379 : BasePool := (.node gPool2p34_pool34_part_0363
    gPool2p34_pool34_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0380 : BasePool := (.node gPool2p34_pool34_part_0348
    gPool2p34_pool34_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0381 : BasePool := (.node gPool2p34_pool34_part_0317
    gPool2p34_pool34_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0382 : BasePool := (.leaf ⟨((-3315, -3510, 3330), (-1530,
    -3069, -4758), (4590, -3558, 819)), 0, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0383 : BasePool := (.leaf ⟨((-5665, -1160, 980), (-1480,
    5065,
    -2560), (-340, -2720, -5185)), 3, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0384 : BasePool := (.node gPool2p34_pool34_part_0382
    gPool2p34_pool34_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0385 : BasePool := (.leaf ⟨((-1341, -3330, -4638),
    (-4770,
    -1965, 2790), (-3138, 4410, -2259)), 0, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0386 : BasePool := (.leaf ⟨((765, -1290, 5670), (102,
    -5715,
    -1314), (5814, 270, -723)), 0, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0387 : BasePool := (.node gPool2p34_pool34_part_0385
    gPool2p34_pool34_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0388 : BasePool := (.node gPool2p34_pool34_part_0384
    gPool2p34_pool34_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0389 : BasePool := (.leaf ⟨((-5695, -1360, -340),
    (-128, 1921, -5540), (1396, -5372, -1895)), 1, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0390 : BasePool := (.leaf ⟨((4447, -2804, -2600),
    (-1396, -4903, 2900), (-3560, -1580, -4385)), 1, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0391 : BasePool := (.node gPool2p34_pool34_part_0389
    gPool2p34_pool34_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0392 : BasePool := (.leaf ⟨((479, -3028,
    5000), (-1900, -4825, -2740), (5528, -1396, -1375)), 1, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0393 : BasePool := (.leaf ⟨((-1183, -1444,
    -5560), (4444, 3367, -1820), (3640, -4580, 415)), 1, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0394 : BasePool := (.node gPool2p34_pool34_part_0392
    gPool2p34_pool34_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0395 : BasePool := (.node gPool2p34_pool34_part_0391
    gPool2p34_pool34_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0396 : BasePool := (.node gPool2p34_pool34_part_0388
    gPool2p34_pool34_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0397 : BasePool := (.leaf ⟨((4151, -2632, 3200), (-3400,
    425, 4760), (-2368, -5224, -1225)), 1, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0398 : BasePool := (.leaf ⟨((-89, -380, -5852), (5852,
    -385,
    -64), (-380, -5840, 385)), 1, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0399 : BasePool := (.node gPool2p34_pool34_part_0397
    gPool2p34_pool34_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0400 : BasePool := (.leaf ⟨((5407, 1480, -1724), (1880,
    -415, 5540), (1276, -5660, -857)), 1, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0401 : BasePool := (.leaf ⟨((3073, -3200, -3836), (4720,
    385, 3460), (-1636, -4900, 2777)), 1, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0402 : BasePool := (.node gPool2p34_pool34_part_0400
    gPool2p34_pool34_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0403 : BasePool := (.node gPool2p34_pool34_part_0399
    gPool2p34_pool34_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0404 : BasePool := (.leaf ⟨((-193, -4720, 3476), (-4960,
    1985, 2420), (-3124, -2860, -4057)), 1, 2, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0405 : BasePool := (.leaf ⟨((4033, -140, -4256), (-980,
    -5735, -740), (-4144, 1220, -3967)), 1, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0406 : BasePool := (.node gPool2p34_pool34_part_0404
    gPool2p34_pool34_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0407 : BasePool := (.leaf ⟨((2329, 5380, 172), (5372,
    -2335,
    296), (340, 40, -5855)), 1, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0408 : BasePool := (.leaf ⟨((2905, -3740, 3460), (4964,
    2975, -952), (-1148, 3400, 4639)), 1, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0409 : BasePool := (.node gPool2p34_pool34_part_0407
    gPool2p34_pool34_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0410 : BasePool := (.node gPool2p34_pool34_part_0406
    gPool2p34_pool34_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0411 : BasePool := (.node gPool2p34_pool34_part_0403
    gPool2p34_pool34_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0412 : BasePool := (.node gPool2p34_pool34_part_0396
    gPool2p34_pool34_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0413 : BasePool := (.leaf ⟨((-3785, -2240, 3880), (1216,
    4375, 3712), (-4312, 3200,
    -2359)), 1, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0414 : BasePool := (.leaf ⟨((-4001, -4280, 268), (2168,
    -2335, -4924), (3700, -3260,
    3175)), 1, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0415 : BasePool := (.node gPool2p34_pool34_part_0413
    gPool2p34_pool34_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0416 : BasePool := (.leaf ⟨((-1313, -5240, 2284), (40,
    2335,
    5380), (-5716, 1220,
    -487)), 1, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0417 : BasePool := (.leaf ⟨((2975, -1240, -4900), (-4216,
    -3745, -1612), (-2788, 4340,
    -2791)), 1, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0418 : BasePool := (.node gPool2p34_pool34_part_0416
    gPool2p34_pool34_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0419 : BasePool := (.node gPool2p34_pool34_part_0415
    gPool2p34_pool34_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0420 : BasePool := (.leaf ⟨((3145, -1040, 4840), (4624,
    2665, -2432),
    (-1768, 5120, 2249)), 1, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0421 : BasePool := (.leaf ⟨((-5593, 380, 1724), (-1700,
    385,
    -5600), (-476,
    -5840, -257)), 1, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0422 : BasePool := (.node gPool2p34_pool34_part_0420
    gPool2p34_pool34_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0423 : BasePool := (.leaf ⟨((-5705, 40, 1360), (-1112,
    3241,
    -4760), (-784,
    -4888, -3145)), 1, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0424 : BasePool := (.leaf ⟨((-3647, -1904, 4180), (-3904,
    4097, -1540), (-2420,
    -3740, -3815)), 1, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0425 : BasePool := (.node gPool2p34_pool34_part_0423
    gPool2p34_pool34_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0426 : BasePool := (.node gPool2p34_pool34_part_0422
    gPool2p34_pool34_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0427 : BasePool := (.node gPool2p34_pool34_part_0419
    gPool2p34_pool34_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0428 : BasePool := (.leaf ⟨((-3839, 352, 4420), (-4400,
    -1025, -3740), (548, -5764, 935)), 1, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0429 : BasePool := (.leaf ⟨((2663, -4084, 3260), (-3916,
    863,
    4280), (-3460, -4120, -2335)), 1, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0430 : BasePool := (.node gPool2p34_pool34_part_0428
    gPool2p34_pool34_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0431 : BasePool := (.leaf ⟨((3967, 4144, -1220), (-4256,
    4033, -140), (740, 980, 5735)), 1, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0432 : BasePool := (.leaf ⟨((-425, 3400, -4760), (2632,
    -4151,
    -3200), (-5224, -2368, -1225)), 1, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0433 : BasePool := (.node gPool2p34_pool34_part_0431
    gPool2p34_pool34_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0434 : BasePool := (.node gPool2p34_pool34_part_0430
    gPool2p34_pool34_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0435 : BasePool := (.leaf ⟨((3073, 1636, 4720),
    (3836, 2777, -3460), (-3200, 4900, 385)), 1, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0436 : BasePool := (.leaf ⟨((1129, 928, 5680), (2720,
    5015, -1360), (-5072, 2896, 535)), 1, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0437 : BasePool := (.node gPool2p34_pool34_part_0435
    gPool2p34_pool34_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0438 : BasePool := (.leaf ⟨((-457, -2824, 5120),
    (-5624, -1193, -1160), (1600, -5000, -2615)), 1, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0439 : BasePool := (.leaf ⟨((1727, -1936, -5260),
    (4064, 4223, -220), (3860, -3580, 2585)), 1, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0440 : BasePool := (.node gPool2p34_pool34_part_0438
    gPool2p34_pool34_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0441 : BasePool := (.node gPool2p34_pool34_part_0437
    gPool2p34_pool34_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0442 : BasePool := (.node gPool2p34_pool34_part_0434
    gPool2p34_pool34_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0443 : BasePool := (.node gPool2p34_pool34_part_0427
    gPool2p34_pool34_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0444 : BasePool := (.node gPool2p34_pool34_part_0412
    gPool2p34_pool34_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0445 : BasePool := (.leaf ⟨((-1535, -1820, -5360), (3332,
    4199, -2380), (4576, -3668, -65)), 1, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0446 : BasePool := (.leaf ⟨((1055, 3560, -4540), (248,
    -4639, -3580), (-5764, 452, -985)), 1, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0447 : BasePool := (.node gPool2p34_pool34_part_0445
    gPool2p34_pool34_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0448 : BasePool := (.leaf ⟨((-3041, 388, -5000), (-4100,
    3175, 2740), (2888, 4916, -1375)), 1, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0449 : BasePool := (.leaf ⟨((3689, 848, -4480), (1360,
    -5705, 40), (-4352, -1064, -3785)), 1, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0450 : BasePool := (.node gPool2p34_pool34_part_0448
    gPool2p34_pool34_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0451 : BasePool := (.node gPool2p34_pool34_part_0447
    gPool2p34_pool34_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0452 : BasePool := (.leaf ⟨((425, 2600, 5240), (-1768,
    -4951, 2600), (5576, -1768, 425)), 1, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0453 : BasePool := (.leaf ⟨((5593, 1276, -1220), (-476,
    4993, 3040), (1700, -2800, 4865)), 1, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0454 : BasePool := (.node gPool2p34_pool34_part_0452
    gPool2p34_pool34_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0455 : BasePool := (.leaf ⟨((1225, 3736, -4352), (4760,
    -3145, -1360), (-3200, -3248, -3689)), 1, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0456 : BasePool := (.leaf ⟨((2615, -3400, -4000), (4280,
    -1207, 3824), (-3040, -4624, 1943)), 1, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0457 : BasePool := (.node gPool2p34_pool34_part_0455
    gPool2p34_pool34_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0458 : BasePool := (.node gPool2p34_pool34_part_0454
    gPool2p34_pool34_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0459 : BasePool := (.node gPool2p34_pool34_part_0451
    gPool2p34_pool34_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0460 : BasePool := (.leaf ⟨((535, 4720, -3440), (-3440,
    -2537, -4016), (-4720, 2384, 2537)),
    1, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0461 : BasePool := (.leaf ⟨((-1865, 2032, 5176), (-80,
    5449,
    -2168), (-5560, -760, -1705)), 1, 5, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0462 : BasePool := (.node gPool2p34_pool34_part_0460
    gPool2p34_pool34_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0463 : BasePool := (.leaf ⟨((415, -3356, 4792), (-5660,
    985,
    1180), (-1480, -4708, -3169)), 1, 5,
    14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0464 : BasePool := (.leaf ⟨((-935, -1292, 5644), (3020,
    4769, 1592), (-4940, 3160, -95)), 1, 5, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0465 : BasePool := (.node gPool2p34_pool34_part_0463
    gPool2p34_pool34_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0466 : BasePool := (.node gPool2p34_pool34_part_0462
    gPool2p34_pool34_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0467 : BasePool := (.leaf ⟨((-4415, -560, 3820), (-3040,
    -3073, -3964), (2380, -4964,
    2023)), 1, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0468 : BasePool := (.leaf ⟨((-1865, 1480, -5360), (3400,
    4777, 136), (4400, -3064, -2377)),
    1, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0469 : BasePool := (.node gPool2p34_pool34_part_0467
    gPool2p34_pool34_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0470 : BasePool := (.leaf ⟨((935, -5260, 2420), (340,
    2497,
    5296), (-5780, -704, 703)), 1,
    5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0471 : BasePool := (.leaf ⟨((5695, -1088, -884), (-1360,
    -3391, -4588), (340, 4660, -3545)), 1, 5, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0472 : BasePool := (.node gPool2p34_pool34_part_0470
    gPool2p34_pool34_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0473 : BasePool := (.node gPool2p34_pool34_part_0469
    gPool2p34_pool34_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0474 : BasePool := (.node gPool2p34_pool34_part_0466
    gPool2p34_pool34_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0475 : BasePool := (.node gPool2p34_pool34_part_0459
    gPool2p34_pool34_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0476 : BasePool := (.leaf ⟨((3145, -3248, 3736), (-1360,
    3689, 4352), (-4760,
    -3200, 1225)), 1, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0477 : BasePool := (.leaf ⟨((-385, -64, 5852), (-5840,
    385,
    -380), (-380, -5852,
    -89)), 1, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0478 : BasePool := (.node gPool2p34_pool34_part_0476
    gPool2p34_pool34_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0479 : BasePool := (.leaf ⟨((3815, -1276, 4268), (-1540,
    4895, 2840), (-4180, -2968,
    2849)), 1, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0480 : BasePool := (.leaf ⟨((-3545, -4652, 436), (340,
    289,
    5848), (-4660, 3560, 95)), 1,
    6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0481 : BasePool := (.node gPool2p34_pool34_part_0479
    gPool2p34_pool34_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0482 : BasePool := (.node gPool2p34_pool34_part_0478
    gPool2p34_pool34_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0483 : BasePool := (.leaf ⟨((2615, 5000, -1600), (-5240,
    2377, -1136), (-320, 1936,
    5527)), 1, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0484 : BasePool := (.leaf ⟨((3145, 3736, -3248), (-4760,
    1225, -3200), (-1360, 4352,
    3689)), 1, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0485 : BasePool := (.node gPool2p34_pool34_part_0483
    gPool2p34_pool34_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0486 : BasePool := (.leaf ⟨((3145, 616, 4912), (-4760,
    1975,
    2800), (-1360, -5488,
    1559)), 1, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0487 : BasePool := (.leaf ⟨((935, 3020, 4940), (-5780,
    193,
    976), (340, -5024, 3007)), 1,
    6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0488 : BasePool := (.node gPool2p34_pool34_part_0486
    gPool2p34_pool34_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0489 : BasePool := (.node gPool2p34_pool34_part_0485
    gPool2p34_pool34_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0490 : BasePool := (.node gPool2p34_pool34_part_0482
    gPool2p34_pool34_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0491 : BasePool := (.leaf ⟨((-3481, 1292, 4540), (-340,
    -5695, 1360), (4708,
    544, 3455)), 2, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0492 : BasePool := (.leaf ⟨((2177, -964, -5360), (-4964,
    2023, -2380), (2240, 5420,
    -65)), 2, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0493 : BasePool := (.node gPool2p34_pool34_part_0491
    gPool2p34_pool34_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0494 : BasePool := (.leaf ⟨((3007, 976, 4940), (-5024,
    193,
    3020), (340, -5780,
    935)), 2, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0495 : BasePool := (.leaf ⟨((1433, -556, -5660), (-1844,
    -5567, 80), (-5380, 1760, -1535)),
    2, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0496 : BasePool := (.node gPool2p34_pool34_part_0494
    gPool2p34_pool34_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0497 : BasePool := (.node gPool2p34_pool34_part_0493
    gPool2p34_pool34_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0498 : BasePool := (.leaf ⟨((-3647, 1504, 4340), (4496,
    2303, 2980), (-940, 5180,
    -2585)), 2, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0499 : BasePool := (.leaf ⟨((-3607, 1424, -4400), (-4624,
    -1207, 3400), (-80, 5560,
    1865)), 2, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0500 : BasePool := (.node gPool2p34_pool34_part_0498
    gPool2p34_pool34_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0501 : BasePool := (.leaf ⟨((-4505, -3140, 2060), (-2788,
    641, -5120), (2516,
    -4912, -1985)), 2, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0502 : BasePool := (.leaf ⟨((-1433, 700, -5644), (-2980,
    4865, 1360), (4844, 3200,
    -833)), 2, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0503 : BasePool := (.node gPool2p34_pool34_part_0501
    gPool2p34_pool34_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0504 : BasePool := (.node gPool2p34_pool34_part_0500
    gPool2p34_pool34_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0505 : BasePool := (.node gPool2p34_pool34_part_0497
    gPool2p34_pool34_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0506 : BasePool := (.node gPool2p34_pool34_part_0490
    gPool2p34_pool34_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0507 : BasePool := (.node gPool2p34_pool34_part_0475
    gPool2p34_pool34_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0508 : BasePool := (.node gPool2p34_pool34_part_0444
    gPool2p34_pool34_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0509 : BasePool := (.node gPool2p34_pool34_part_0381
    gPool2p34_pool34_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p34_pool34_part_0510 : BasePool := (.node gPool2p34_pool34_part_0254
    gPool2p34_pool34_part_0509)

/-- Generated certificate root. -/
noncomputable def pool34 : BasePool := gPool2p34_pool34_part_0510

theorem pool34_ok : poolValid 17 23 dirs17 dirs23 pool34 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
