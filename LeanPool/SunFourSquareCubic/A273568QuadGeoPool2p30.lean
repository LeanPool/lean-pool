/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p30 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool30` for the quad geo pool2p30 case. -/
noncomputable abbrev gPool2p30_pool30Part0000 : BasePool := (.leaf ⟨((1055, -4840, -3140), (4568,
    -1249, 3460), (-3524, -3068, 3545)), 2, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0001 : BasePool := (.leaf ⟨((-5215, -2680, -140), (2648,
    -5089, -1220), (436, -1148, 5735)), 2, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0002 : BasePool := (.node gPool2p30_pool30Part0000
    gPool2p30_pool30Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0003 : BasePool := (.leaf ⟨((4007, -3076, 2980),
    (-2524, -4993, -1760), (3460, -80, -4735)), 2, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0004 : BasePool := (.leaf ⟨((1111, 5752, -280), (3400,
    -425, 4760), (4648, -1064, -3415)), 2, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0005 : BasePool := (.node gPool2p30_pool30Part0003
    gPool2p30_pool30Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0006 : BasePool := (.node gPool2p30_pool30Part0002
    gPool2p30_pool30Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0007 : BasePool := (.leaf ⟨((-4967, -1244,
    -2860), (-2756, -767, 5120), (-1460, 5680, 65)), 2, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0008 : BasePool := (.leaf ⟨((-833, 544, 5780),
    (1456, -5633, 740), (5620, 1540, 665)), 2, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0009 : BasePool := (.node gPool2p30_pool30Part0007
    gPool2p30_pool30Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0010 : BasePool := (.leaf ⟨((3935, -280, -4340),
    (-4088, 1759, -3820), (1484, 5588, 985)), 2, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0011 : BasePool := (.leaf ⟨((-1631, -392, -5620), (-5560,
    1055, 1540), (908, 5756, -665)), 2, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0012 : BasePool := (.node gPool2p30_pool30Part0010
    gPool2p30_pool30Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0013 : BasePool := (.node gPool2p30_pool30Part0009
    gPool2p30_pool30Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0014 : BasePool := (.node gPool2p30_pool30Part0006
    gPool2p30_pool30Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0015 : BasePool := (.leaf ⟨((-1055, 1540,
    -5560), (1988, -5209, -1820), (-5416, -2212, 415)), 2, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0016 : BasePool := (.leaf ⟨((-3241, 4088,
    2680), (-3400, 425, -4760), (-3512, -4184, 2135)), 2, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0017 : BasePool := (.node gPool2p30_pool30Part0015
    gPool2p30_pool30Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0018 : BasePool := (.leaf ⟨((289, 5548,
    1880), (340, -1895, 5540), (5848, -164, -415)), 2, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0019 : BasePool := (.leaf ⟨((-4735, -2140, -2720),
    (380, -4903, 3196), (-3440, 2404, 4097)), 2, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0020 : BasePool := (.node gPool2p30_pool30Part0018
    gPool2p30_pool30Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0021 : BasePool := (.node gPool2p30_pool30Part0017
    gPool2p30_pool30Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0022 : BasePool := (.leaf ⟨((4385, -340,
    3880), (1900, 5287, -1684), (-3400, 2516, 4063)), 2, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0023 : BasePool := (.leaf ⟨((1985, -544, -5492),
    (-1040, 5695, -940), (5420, 1292, 1831)), 2, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0024 : BasePool := (.node gPool2p30_pool30Part0022
    gPool2p30_pool30Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0025 : BasePool := (.leaf ⟨((-665, -4964, -3052),
    (-740, -2975, 5000), (-5780, 952, -289)), 2, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0026 : BasePool := (.leaf ⟨((2615, -1600, -5000), (-5120,
    457, -2824), (1160, 5624, -1193)), 2, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0027 : BasePool := (.node gPool2p30_pool30Part0025
    gPool2p30_pool30Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0028 : BasePool := (.node gPool2p30_pool30Part0024
    gPool2p30_pool30Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0029 : BasePool := (.node gPool2p30_pool30Part0021
    gPool2p30_pool30Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0030 : BasePool := (.node gPool2p30_pool30Part0014
    gPool2p30_pool30Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0031 : BasePool := (.leaf ⟨((1855, 364, 5552), (4940,
    2585,
    -1820), (-2560, 5252, 511)), 2, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0032 : BasePool := (.leaf ⟨((1225,
    -296, -5728), (-1240, 5705, -560), (5600, 1328, 1129)), 2, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0033 : BasePool := (.node gPool2p30_pool30Part0031
    gPool2p30_pool30Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0034 : BasePool := (.leaf ⟨((-535,
    -5584, -1712), (5840, -535, -80), (-80, -1712, 5609)), 2, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0035 : BasePool := (.leaf ⟨((1025, -352,
    5764), (-4400, -3839, 548), (3740, -4420, -935)), 2, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0036 : BasePool := (.node gPool2p30_pool30Part0034
    gPool2p30_pool30Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0037 : BasePool := (.node gPool2p30_pool30Part0033
    gPool2p30_pool30Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0038 : BasePool := (.leaf ⟨((985, -5660, -1180), (-3580,
    -1537, 4384), (-4540, -16, -3713)), 2, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0039 : BasePool := (.leaf ⟨((1055, -5416, -1988), (-5560,
    -415, -1820), (1540, 2212, -5209)), 2, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0040 : BasePool := (.node gPool2p30_pool30Part0038
    gPool2p30_pool30Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0041 : BasePool := (.leaf ⟨((-4415, -3824, -532), (-3040,
    2945, 4060), (-2380, 3332, -4199)), 2, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0042 : BasePool := (.leaf ⟨((5015, 80, 3040), (1360,
    -5303,
    -2104), (2720, 2504, -4553)), 2, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0043 : BasePool := (.node gPool2p30_pool30Part0041
    gPool2p30_pool30Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0044 : BasePool := (.node gPool2p30_pool30Part0040
    gPool2p30_pool30Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0045 : BasePool := (.node gPool2p30_pool30Part0037
    gPool2p30_pool30Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0046 : BasePool := (.leaf ⟨((-4385, 1900, -3400), (3820,
    3097, -3196), (760, -4604, -3553)),
    2, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0047 : BasePool := (.leaf ⟨((385, -1700, 5600), (-5500,
    -2023, -236), (2000, -5236, -1727)), 2, 6,
    2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0048 : BasePool := (.node gPool2p30_pool30Part0046
    gPool2p30_pool30Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0049 : BasePool := (.leaf ⟨((935, -4420, -3740), (-1220,
    3553, -4504), (5660, 1496, -353)), 2, 6,
    2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0050 : BasePool := (.leaf ⟨((935, -3196, 4828), (-5660,
    -1535, 80), (1220, -4672, -3329)), 2, 6, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0051 : BasePool := (.node gPool2p30_pool30Part0049
    gPool2p30_pool30Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0052 : BasePool := (.node gPool2p30_pool30Part0048
    gPool2p30_pool30Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0053 : BasePool := (.leaf ⟨((-5015, 544, -2992), (-1760,
    -5225, 2000), (-2480, 2608, 4631)),
    2, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0054 : BasePool := (.leaf ⟨((1535, -5380, -1760), (5660,
    1433, 556), (-80, -1844, 5567)), 2, 6, 6,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0055 : BasePool := (.node gPool2p30_pool30Part0053
    gPool2p30_pool30Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0056 : BasePool := (.leaf ⟨((935, -4420, -3740), (5380,
    -737, 2216), (-2140, -3784, 3937)), 2, 6, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0057 : BasePool := (.leaf ⟨((-2905, 2492, 4444), (3740,
    -2431, 3808), (3460, 4720, -385)), 2, 6, 7,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0058 : BasePool := (.node gPool2p30_pool30Part0056
    gPool2p30_pool30Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0059 : BasePool := (.node gPool2p30_pool30Part0055
    gPool2p30_pool30Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0060 : BasePool := (.node gPool2p30_pool30Part0052
    gPool2p30_pool30Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0061 : BasePool := (.node gPool2p30_pool30Part0045
    gPool2p30_pool30Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0062 : BasePool := (.node gPool2p30_pool30Part0030
    gPool2p30_pool30Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0063 : BasePool := (.leaf ⟨((-5185, -1972, -1904),
    (-1580,
    5479,
    -1372), (2240, -700, -5375)), 2, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0064 : BasePool := (.leaf ⟨((-385, -4900, -3200), (-3460,
    2777,
    -3836), (4720, 1636, -3073)), 2, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0065 : BasePool := (.node gPool2p30_pool30Part0063
    gPool2p30_pool30Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0066 : BasePool := (.leaf ⟨((-1255, -5308, -2156), (3740,
    -2431, 3808), (-4340, -560, 3905)), 2, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0067 : BasePool := (.leaf ⟨((3895, 1312, 4184), (3040,
    -4841,
    -1312), (3160, 3040, -3895)), 2, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0068 : BasePool := (.node gPool2p30_pool30Part0066
    gPool2p30_pool30Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0069 : BasePool := (.node gPool2p30_pool30Part0065
    gPool2p30_pool30Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0070 : BasePool := (.leaf ⟨((985, 4708, 3356), (1180,
    3169, -4792), (-5660, 1480, -415)), 2, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0071 : BasePool := (.leaf ⟨((-4865, -224, -3268), (-1360,
    -5185, 2380), (-2980, 2732, 4249)), 2, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0072 : BasePool := (.node gPool2p30_pool30Part0070
    gPool2p30_pool30Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0073 : BasePool := (.leaf ⟨((3415, 3640, 3080),
    (-3640, -457, 4576), (3080, -4576, 1993)), 2, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0074 : BasePool := (.leaf ⟨((5705, 1112, 784), (40,
    3241, -4888), (-1360, 4760, 3145)), 2, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0075 : BasePool := (.node gPool2p30_pool30Part0073
    gPool2p30_pool30Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0076 : BasePool := (.node gPool2p30_pool30Part0072
    gPool2p30_pool30Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0077 : BasePool := (.node gPool2p30_pool30Part0069
    gPool2p30_pool30Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0078 : BasePool := (.leaf ⟨((-3145,
    -2992, -3944), (-1040, -4169, 3992), (-4840, 2840, 1705)), 2, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0079 : BasePool := (.leaf ⟨((3455, 4448,
    1636), (-3440, 961, 4652), (3260, -3700, 3175)), 2, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0080 : BasePool := (.node gPool2p30_pool30Part0078
    gPool2p30_pool30Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0081 : BasePool := (.leaf ⟨((-2335, -5380,
    40), (1220, -487, 5716), (-5240, 2284, 1313)), 2, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0082 : BasePool := (.leaf ⟨((-535, 80, -5840),
    (5840, -73, -536), (-80, -5864, -73)), 2, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0083 : BasePool := (.node gPool2p30_pool30Part0081
    gPool2p30_pool30Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0084 : BasePool := (.node gPool2p30_pool30Part0080
    gPool2p30_pool30Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0085 : BasePool := (.leaf ⟨((-2975, 3592,
    -3556), (3400, -1631, -4492), (-3740, -4340, -1255)), 2, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0086 : BasePool := (.leaf ⟨((-425, -5096,
    -2872), (-4760, 1975, -2800), (3400, 2128, -4279)), 2, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0087 : BasePool := (.node gPool2p30_pool30Part0085
    gPool2p30_pool30Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0088 : BasePool := (.leaf ⟨((2975,
    4664, 1948), (-4760, 1825, 2900), (1700, -3052, 4711)), 2, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0089 : BasePool := (.leaf ⟨((4063, -340,
    4216), (-620, 5735, 1060), (-4184, -1180, 3937)), 3, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0090 : BasePool := (.node gPool2p30_pool30Part0088
    gPool2p30_pool30Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0091 : BasePool := (.node gPool2p30_pool30Part0087
    gPool2p30_pool30Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0092 : BasePool := (.node gPool2p30_pool30Part0084
    gPool2p30_pool30Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0093 : BasePool := (.node gPool2p30_pool30Part0077
    gPool2p30_pool30Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0094 : BasePool := (.leaf ⟨((1255, 1460, -5540), (5716,
    65,
    1312), (388, -5680, -1409)), 3, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0095 : BasePool := (.leaf ⟨((-665, -1540, 5620), (5756,
    -1055, 392), (908, 5560, 1631)), 3, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0096 : BasePool := (.node gPool2p30_pool30Part0094
    gPool2p30_pool30Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0097 : BasePool := (.leaf ⟨((1535, -1760, -5380), (-5456,
    1025, -1892), (1508, 5500, -1369)), 3, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0098 : BasePool := (.leaf ⟨((1855, -3040, 4660), (2416,
    4865, 2212), (-5012, 1220, 2791)), 3, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0099 : BasePool := (.node gPool2p30_pool30Part0097
    gPool2p30_pool30Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0100 : BasePool := (.node gPool2p30_pool30Part0096
    gPool2p30_pool30Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0101 : BasePool := (.leaf ⟨((-3545, 3140, 3460), (3524,
    -1055, 4568), (3068, 4840, -1249)), 3, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0102 : BasePool := (.leaf ⟨((289, -340, 5848), (4652,
    -3545,
    -436), (3560, 4660, 95)), 3, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0103 : BasePool := (.node gPool2p30_pool30Part0101
    gPool2p30_pool30Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0104 : BasePool := (.leaf ⟨((1409, -5540, -1312), (-388,
    1255, -5716), (5680, 1460, -65)), 3, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0105 : BasePool := (.leaf ⟨((-3425, -100, -4760), (2212,
    5159, -1700), (4216, -2788, -2975)), 3, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0106 : BasePool := (.node gPool2p30_pool30Part0104
    gPool2p30_pool30Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0107 : BasePool := (.node gPool2p30_pool30Part0103
    gPool2p30_pool30Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0108 : BasePool := (.node gPool2p30_pool30Part0100
    gPool2p30_pool30Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0109 : BasePool := (.leaf ⟨((-1825, 1900, 5240), (-2068,
    -5351, 1220), (5176, -1468, 2335)), 3, 4,
    6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0110 : BasePool := (.leaf ⟨((2335, 1220, -5240), (-1468,
    -5351, -1900), (-5176, 2068, -1825)), 3, 4, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0111 : BasePool := (.node gPool2p30_pool30Part0109
    gPool2p30_pool30Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0112 : BasePool := (.leaf ⟨((-1055, 3140, 4840), (5372,
    2329, -340), (-2104, 4372, -3295)), 3, 4, 8,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0113 : BasePool := (.leaf ⟨((-2537, 4016, -3440), (2384,
    -2537, -4720), (-4720, -3440, -535)), 3, 4, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0114 : BasePool := (.node gPool2p30_pool30Part0112
    gPool2p30_pool30Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0115 : BasePool := (.node gPool2p30_pool30Part0111
    gPool2p30_pool30Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0116 : BasePool := (.leaf ⟨((-4385, 1580, -3560), (-3308,
    1319, 4660), (2056, 5492, -95)), 3,
    4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0117 : BasePool := (.leaf ⟨((-2431, 3808, 3740), (-4720,
    385, -3460), (-2492, -4444, 2905)), 3, 4,
    14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0118 : BasePool := (.node gPool2p30_pool30Part0116
    gPool2p30_pool30Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0119 : BasePool := (.leaf ⟨((-1481, 5408, 1720), (-3040,
    745, -4960), (-4792, -2144, 2615)), 3,
    4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0120 : BasePool := (.leaf ⟨((-1631, 908, 5560), (-5620,
    -665, -1540), (392, -5756, 1055)), 3, 4, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0121 : BasePool := (.node gPool2p30_pool30Part0119
    gPool2p30_pool30Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0122 : BasePool := (.node gPool2p30_pool30Part0118
    gPool2p30_pool30Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0123 : BasePool := (.node gPool2p30_pool30Part0115
    gPool2p30_pool30Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0124 : BasePool := (.node gPool2p30_pool30Part0108
    gPool2p30_pool30Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0125 : BasePool := (.node gPool2p30_pool30Part0093
    gPool2p30_pool30Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0126 : BasePool := (.node gPool2p30_pool30Part0062
    gPool2p30_pool30Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0127 : BasePool := (.leaf ⟨((985, -1180, -5660), (4708,
    -3169, 1480), (-3356, -4792, 415)), 3, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0128 : BasePool := (.leaf ⟨((-745, 544, 5792), (3040,
    5015,
    -80), (-4960, 2992, -919)), 3, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0129 : BasePool := (.node gPool2p30_pool30Part0127
    gPool2p30_pool30Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0130 : BasePool := (.leaf ⟨((-2615, 2144, 4792), (-4960,
    745,
    -3040), (-1720, -5408, 1481)), 3, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0131 : BasePool := (.leaf ⟨((-385, -3200, -4900), (4720,
    -3073,
    1636), (-3460, -3836, 2777)), 3, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0132 : BasePool := (.node gPool2p30_pool30Part0130
    gPool2p30_pool30Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0133 : BasePool := (.node gPool2p30_pool30Part0129
    gPool2p30_pool30Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0134 : BasePool := (.leaf ⟨((4265, -1880, 3560),
    (3560, 4183, -2056), (-1880, 3656, 4183)), 3, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0135 : BasePool := (.leaf ⟨((5215, 524, 2632), (2060,
    2905, -4660), (-1720, 5068, 2399)), 3, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0136 : BasePool := (.node gPool2p30_pool30Part0134
    gPool2p30_pool30Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0137 : BasePool := (.leaf ⟨((1055, 5416, 1988), (5560,
    -415, -1820), (-1540, 2212, -5209)), 3, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0138 : BasePool := (.leaf ⟨((4735, -2524, 2368), (3460,
    3545,
    -3140), (-80, 3932, 4351)), 3, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0139 : BasePool := (.node gPool2p30_pool30Part0137
    gPool2p30_pool30Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0140 : BasePool := (.node gPool2p30_pool30Part0136
    gPool2p30_pool30Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0141 : BasePool := (.node gPool2p30_pool30Part0133
    gPool2p30_pool30Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0142 : BasePool := (.leaf ⟨((-3425, 2936,
    3748), (-760, -4895, 3140), (4700, 1348, 3239)), 3, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0143 : BasePool := (.leaf ⟨((-1255, 1228, -5596),
    (1460, -5471, -1528), (-5540, -1720, 865)), 3, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0144 : BasePool := (.node gPool2p30_pool30Part0142
    gPool2p30_pool30Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0145 : BasePool := (.leaf ⟨((-4505, -3244,
    -1892), (-340, 3295, -4840), (3740, -3608, -2719)), 3, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0146 : BasePool := (.leaf ⟨((2615, 136,
    -5248), (5240, -425, 2600), (-320, -5848, -311)), 3, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0147 : BasePool := (.node gPool2p30_pool30Part0145
    gPool2p30_pool30Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0148 : BasePool := (.node gPool2p30_pool30Part0144
    gPool2p30_pool30Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0149 : BasePool := (.leaf ⟨((1055,
    -1496, -5572), (4760, -2975, 1700), (-3260, -4828, 679)), 3, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0150 : BasePool := (.leaf ⟨((1535, 5380,
    1760), (-5660, 1433, 556), (80, -1844, 5567)), 3, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0151 : BasePool := (.node gPool2p30_pool30Part0149
    gPool2p30_pool30Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0152 : BasePool := (.leaf ⟨((935, 3196,
    -4828), (5660, -1535, 80), (-1220, -4672, -3329)), 3, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0153 : BasePool := (.leaf ⟨((5215, 140, 2680),
    (-2420, 2777, 4564), (-1160, -5164, 2527)), 3, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0154 : BasePool := (.node gPool2p30_pool30Part0152
    gPool2p30_pool30Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0155 : BasePool := (.node gPool2p30_pool30Part0151
    gPool2p30_pool30Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0156 : BasePool := (.node gPool2p30_pool30Part0148
    gPool2p30_pool30Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0157 : BasePool := (.node gPool2p30_pool30Part0141
    gPool2p30_pool30Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0158 : BasePool := (.leaf ⟨((2215, -2980, 4540), (740,
    5023,
    2936), (-5380, -536, 2273)), 3, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0159 : BasePool := (.leaf ⟨((4327, -2380, 3164), (-980,
    -5185, -2560), (3836, 1360, -4223)), 4, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0160 : BasePool := (.node gPool2p30_pool30Part0158
    gPool2p30_pool30Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0161 : BasePool := (.leaf ⟨((-3041, -520, 4988), (3512,
    -4385, 1684), (3580, 3860, 2585)), 4, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0162 : BasePool := (.leaf ⟨((-193, 4960, 3124), (-4720,
    -1985, 2860), (3476, -2420, 4057)), 4, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0163 : BasePool := (.node gPool2p30_pool30Part0161
    gPool2p30_pool30Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0164 : BasePool := (.node gPool2p30_pool30Part0160
    gPool2p30_pool30Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0165 : BasePool := (.leaf ⟨((2335, 5240, 1220), (-5176,
    1825, 2068), (1468, -1900, 5351)), 4, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0166 : BasePool := (.leaf ⟨((4007, 3460, 2524), (-2980,
    4735, -1760), (-3076, -80, 4993)), 4, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0167 : BasePool := (.node gPool2p30_pool30Part0165
    gPool2p30_pool30Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0168 : BasePool := (.leaf ⟨((-1183, 5560, 1444), (3640,
    -415, 4580), (4444, 1820, -3367)), 4, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0169 : BasePool := (.leaf ⟨((3175, -2740, 4100), (4916,
    1375, -2888), (388, 5000, 3041)), 4, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0170 : BasePool := (.node gPool2p30_pool30Part0168
    gPool2p30_pool30Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0171 : BasePool := (.node gPool2p30_pool30Part0167
    gPool2p30_pool30Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0172 : BasePool := (.node gPool2p30_pool30Part0164
    gPool2p30_pool30Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0173 : BasePool := (.leaf ⟨((-2585, -940, 5180), (4076,
    3295, 2632), (-3332, 4760, -799)), 4, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0174 : BasePool := (.leaf ⟨((-65, 1460, -5680), (5716,
    -1255, -388), (-1312, -5540, -1409)), 4, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0175 : BasePool := (.node gPool2p30_pool30Part0173
    gPool2p30_pool30Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0176 : BasePool := (.leaf ⟨((-5761, -320, -1052), (-848,
    4865, 3164), (700, 3260, -4825)), 4, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0177 : BasePool := (.leaf ⟨((-457, 1600, -5624), (5120,
    -2615, -1160), (-2824, -5000, -1193)), 4, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0178 : BasePool := (.node gPool2p30_pool30Part0176
    gPool2p30_pool30Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0179 : BasePool := (.node gPool2p30_pool30Part0175
    gPool2p30_pool30Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0180 : BasePool := (.leaf ⟨((5665, 1160, 980), (-616,
    5215,
    -2612), (-1388, 2420, 5159)), 4, 3, 12,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0181 : BasePool := (.leaf ⟨((-2777, 2420, -4564), (-140,
    -5215, -2680), (-5164, -1160, 2527)), 4, 3, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0182 : BasePool := (.node gPool2p30_pool30Part0180
    gPool2p30_pool30Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0183 : BasePool := (.leaf ⟨((2431, 560, -5308), (3808,
    3905,
    2156), (3740, -4340, 1255)), 4, 3, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0184 : BasePool := (.leaf ⟨((2135, 2680, -4760), (5000,
    -3017, 544), (-2200, -4256, -3383)), 4, 5, 1,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0185 : BasePool := (.node gPool2p30_pool30Part0183
    gPool2p30_pool30Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0186 : BasePool := (.node gPool2p30_pool30Part0182
    gPool2p30_pool30Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0187 : BasePool := (.node gPool2p30_pool30Part0179
    gPool2p30_pool30Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0188 : BasePool := (.node gPool2p30_pool30Part0172
    gPool2p30_pool30Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0189 : BasePool := (.node gPool2p30_pool30Part0157
    gPool2p30_pool30Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0190 : BasePool := (.leaf ⟨((4415, 2380, 3040), (-3820,
    2023, 3964),
    (560, -4964, 3073)), 4, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0191 : BasePool := (.leaf ⟨((-2335, -5372, -296), (-5380,
    2329, 172), (-40,
    340, -5855)), 4, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0192 : BasePool := (.node gPool2p30_pool30Part0190
    gPool2p30_pool30Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0193 : BasePool := (.leaf ⟨((4825, -2188, 2516), (-1900,
    -5441, -1088),
    (2740, 80, -5185)), 4, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0194 : BasePool := (.leaf ⟨((3745, -1612, -4216), (4340,
    2791, 2788), (1240,
    -4900, 2975)), 4, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0195 : BasePool := (.node gPool2p30_pool30Part0193
    gPool2p30_pool30Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0196 : BasePool := (.node gPool2p30_pool30Part0192
    gPool2p30_pool30Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0197 : BasePool := (.leaf ⟨((4385, 3820, 760), (-1900,
    3097,
    -4604),
    (-3400, 3196, 3553)), 4, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0198 : BasePool := (.leaf ⟨((95, 2056, -5492), (3560,
    -4385,
    -1580), (-4660,
    -3308, -1319)), 4, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0199 : BasePool := (.node gPool2p30_pool30Part0197
    gPool2p30_pool30Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0200 : BasePool := (.leaf ⟨((-2135, 4184, 3512), (-4760,
    425, -3400),
    (-2680, -4088, 3241)), 4, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0201 : BasePool := (.leaf ⟨((-3145, 1768, 4624), (-4840,
    -2249, -2432),
    (1040, -5120, 2665)), 4, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0202 : BasePool := (.node gPool2p30_pool30Part0200
    gPool2p30_pool30Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0203 : BasePool := (.node gPool2p30_pool30Part0199
    gPool2p30_pool30Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0204 : BasePool := (.node gPool2p30_pool30Part0196
    gPool2p30_pool30Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0205 : BasePool := (.leaf ⟨((425, 136, 5848), (760,
    -5815, 80), (5800, 752, -439)), 4, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0206 : BasePool := (.leaf ⟨((5185, 752, 2636), (-2720,
    2111,
    4748), (-340, -5420, 2215)), 4, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0207 : BasePool := (.node gPool2p30_pool30Part0205
    gPool2p30_pool30Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0208 : BasePool := (.leaf ⟨((3935, 3640, 2380), (-3640,
    4513,
    -884), (-2380, -884, 5287)), 4, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0209 : BasePool := (.leaf ⟨((-5225, -544, -2608), (1760,
    -5015,
    -2480), (-2000, -2992, 4631)), 4, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0210 : BasePool := (.node gPool2p30_pool30Part0208
    gPool2p30_pool30Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0211 : BasePool := (.node gPool2p30_pool30Part0207
    gPool2p30_pool30Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0212 : BasePool := (.leaf ⟨((-4735, 2140, -2720),
    (-380, -4903, -3196), (-3440, -2404, 4097)), 4, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0213 : BasePool := (.leaf ⟨((2615, 4000, 3400), (3040,
    1943, -4624), (-4280, 3824, -1207)), 4, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0214 : BasePool := (.node gPool2p30_pool30Part0212
    gPool2p30_pool30Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0215 : BasePool := (.leaf ⟨((2615, 1600, -5000), (5120,
    457, 2824), (1160, -5624, -1193)), 4, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0216 : BasePool := (.leaf ⟨((4415, -2252, 3136), (-3820,
    -3239,
    3052), (560, -4340, -3905)), 4, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0217 : BasePool := (.node gPool2p30_pool30Part0215
    gPool2p30_pool30Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0218 : BasePool := (.node gPool2p30_pool30Part0214
    gPool2p30_pool30Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0219 : BasePool := (.node gPool2p30_pool30Part0211
    gPool2p30_pool30Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0220 : BasePool := (.node gPool2p30_pool30Part0204
    gPool2p30_pool30Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0221 : BasePool := (.leaf ⟨((-425,
    -5848, -136), (-2600, 311, -5248), (5240, -320, -2615)), 4, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0222 : BasePool := (.leaf ⟨((2215, -4540,
    -2980), (5380, 2273, 536), (740, -2936, 5023)), 4, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0223 : BasePool := (.node gPool2p30_pool30Part0221
    gPool2p30_pool30Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0224 : BasePool := (.leaf ⟨((-65, -5716,
    -1312), (-1460, -1255, 5540), (-5680, 388, -1409)), 4, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0225 : BasePool := (.leaf ⟨((-5015, -2992,
    -544), (-80, -919, 5792), (-3040, 4960, 745)), 4, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0226 : BasePool := (.node gPool2p30_pool30Part0224
    gPool2p30_pool30Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0227 : BasePool := (.node gPool2p30_pool30Part0223
    gPool2p30_pool30Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0228 : BasePool := (.leaf ⟨((-1535,
    80, 5660), (-1760, 5567, -556), (-5380, -1844, -1433)), 4, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0229 : BasePool := (.leaf ⟨((865, -100,
    -5800), (5540, 1753, 796), (1720, -5596, 353)), 4, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0230 : BasePool := (.node gPool2p30_pool30Part0228
    gPool2p30_pool30Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0231 : BasePool := (.leaf ⟨((2585, 364,
    -5252), (4940, 1855, 2560), (1820, -5552, 511)), 4, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0232 : BasePool := (.leaf ⟨((-5215, 436, -2648),
    (140, -5735, -1220), (-2680, -1148, 5089)), 4, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0233 : BasePool := (.node gPool2p30_pool30Part0231
    gPool2p30_pool30Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0234 : BasePool := (.node gPool2p30_pool30Part0230
    gPool2p30_pool30Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0235 : BasePool := (.node gPool2p30_pool30Part0227
    gPool2p30_pool30Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0236 : BasePool := (.leaf ⟨((5015, -80, 3040), (-1360,
    -5303, 2104), (2720, -2504, -4553)), 4, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0237 : BasePool := (.leaf ⟨((-425, 4184, 4088), (4760,
    -2135, 2680), (3400, 3512, -3241)), 4, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0238 : BasePool := (.node gPool2p30_pool30Part0236
    gPool2p30_pool30Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0239 : BasePool := (.leaf ⟨((765, 5610, 1530), (-5814,
    765,
    102), (-102, -1530, 5661)), 0, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0240 : BasePool := (.leaf ⟨((3145,
    4760, 1360), (4760, -2465, -2380), (-1360, 2380, -5185)), 3, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0241 : BasePool := (.node gPool2p30_pool30Part0239
    gPool2p30_pool30Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0242 : BasePool := (.node gPool2p30_pool30Part0238
    gPool2p30_pool30Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0243 : BasePool := (.leaf ⟨((-425, 3400, 4760), (-4760,
    -2975, 1700), (3400, -3740, 2975)), 2, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0244 : BasePool := (.leaf ⟨((-115, 5290, -2530), (5842,
    -115, -506), (-506, -2530, -5267)), 3, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0245 : BasePool := (.node gPool2p30_pool30Part0243
    gPool2p30_pool30Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0246 : BasePool := (.leaf ⟨((-115, 1150, -5750), (-3910,
    -4301, -782), (-4370, 3818, 851)), 4, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0247 : BasePool := (.leaf ⟨((3565, 1334, 4462), (-2530,
    -4163, 3266), (3910, -3910, -1955)), 3, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0248 : BasePool := (.node gPool2p30_pool30Part0246
    gPool2p30_pool30Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0249 : BasePool := (.node gPool2p30_pool30Part0245
    gPool2p30_pool30Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0250 : BasePool := (.node gPool2p30_pool30Part0242
    gPool2p30_pool30Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0251 : BasePool := (.node gPool2p30_pool30Part0235
    gPool2p30_pool30Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0252 : BasePool := (.node gPool2p30_pool30Part0220
    gPool2p30_pool30Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0253 : BasePool := (.node gPool2p30_pool30Part0189
    gPool2p30_pool30Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0254 : BasePool := (.node gPool2p30_pool30Part0126
    gPool2p30_pool30Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0255 : BasePool := (.leaf ⟨((935, 3740, 4420), (4420,
    2431,
    -2992),
    (-3740, 3808, -2431)), 2, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0256 : BasePool := (.leaf ⟨((4669, -1150, 3358), (-230,
    -5635, -1610),
    (3542, 1150, -4531)), 3, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0257 : BasePool := (.node gPool2p30_pool30Part0255
    gPool2p30_pool30Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0258 : BasePool := (.leaf ⟨((115, -1150, 5750), (-5290,
    2461, 598),
    (-2530, -5198, -989)), 4, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0259 : BasePool := (.leaf ⟨((799, -3332, -4760), (-3332,
    -4199, 2380),
    (-4760, 2380, -2465)), 1, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0260 : BasePool := (.node gPool2p30_pool30Part0258
    gPool2p30_pool30Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0261 : BasePool := (.node gPool2p30_pool30Part0257
    gPool2p30_pool30Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0262 : BasePool := (.leaf ⟨((425, -136, -5848), (3400,
    4777,
    136), (4760, -3400, 425)), 1, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0263 : BasePool := (.leaf ⟨((-2975, -3400, -3740),
    (-4216,
    4063, -340),
    (2788, 2516, -4505)), 3, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0264 : BasePool := (.node gPool2p30_pool30Part0262
    gPool2p30_pool30Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0265 : BasePool := (.leaf ⟨((2023, 1700, 5236), (-4964,
    2975, 952),
    (-2380, -4760, 2465)), 3, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0266 : BasePool := (.leaf ⟨((2461, -598, 5290), (-5198,
    989,
    2530), (-1150,
    -5750, -115)), 3, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0267 : BasePool := (.node gPool2p30_pool30Part0265
    gPool2p30_pool30Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0268 : BasePool := (.node gPool2p30_pool30Part0264
    gPool2p30_pool30Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0269 : BasePool := (.node gPool2p30_pool30Part0261
    gPool2p30_pool30Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0270 : BasePool := (.leaf ⟨((-3315, 4590, 1530), (-810,
    -2355, 5310), (4770, 2790, 1965)), 0, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0271 : BasePool := (.leaf ⟨((-851, 4370, 3818), (5750,
    115,
    1150), (782, 3910, -4301)), 4, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0272 : BasePool := (.node gPool2p30_pool30Part0270
    gPool2p30_pool30Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0273 : BasePool := (.leaf ⟨((4415, -3040, -2380), (2720,
    5015,
    -1360), (2740, -80, 5185)), 1, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0274 : BasePool := (.leaf ⟨((-1155, -4410, -3690),
    (-5490,
    1965, -630),
    (1710, 3330, -4515)), 0, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0275 : BasePool := (.node gPool2p30_pool30Part0273
    gPool2p30_pool30Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0276 : BasePool := (.node gPool2p30_pool30Part0272
    gPool2p30_pool30Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0277 : BasePool := (.leaf ⟨((-2215, 3820, 3860), (4540,
    -985, 3580), (2980, 4340, -2585)), 3, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0278 : BasePool := (.leaf ⟨((3545, 4660, 340), (-3460,
    2905,
    -3740), (-3140, 2060, 4505)), 4, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0279 : BasePool := (.node gPool2p30_pool30Part0277
    gPool2p30_pool30Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0280 : BasePool := (.leaf ⟨((-1155, 4410, 3690), (5490,
    1965,
    -630), (-1710, 3330, -4515)), 0, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0281 : BasePool := (.leaf ⟨((4385, -520, 3860), (-760,
    -5815, 80),
    (3820, -560, -4415)), 1, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0282 : BasePool := (.node gPool2p30_pool30Part0280
    gPool2p30_pool30Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0283 : BasePool := (.node gPool2p30_pool30Part0279
    gPool2p30_pool30Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0284 : BasePool := (.node gPool2p30_pool30Part0276
    gPool2p30_pool30Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0285 : BasePool := (.node gPool2p30_pool30Part0269
    gPool2p30_pool30Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0286 : BasePool := (.leaf ⟨((-5215, 1160,
    2420), (1720, -2615, 4960), (2060, 5120, 1985)), 1, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0287 : BasePool := (.leaf ⟨((-4505, 340, -3740),
    (3460, -1895, -4340), (-1460, -5540, 1255)), 1, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0288 : BasePool := (.node gPool2p30_pool30Part0286
    gPool2p30_pool30Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0289 : BasePool := (.leaf ⟨((-3895, -3040,
    -3160), (-2560, -1855, 4940), (-3560, 4660, -95)), 1, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0290 : BasePool := (.leaf ⟨((-5015, -1760,
    -2480), (2720, -4735, -2140), (-1360, -2980, 4865)), 1, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0291 : BasePool := (.node gPool2p30_pool30Part0289
    gPool2p30_pool30Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0292 : BasePool := (.node gPool2p30_pool30Part0288
    gPool2p30_pool30Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0293 : BasePool := (.leaf ⟨((-2215, -3820, -3860),
    (-4540,
    -985, 3580), (-2980, 4340, -2585)), 2, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0294 : BasePool := (.leaf ⟨((-665, -5620, 1540), (-4060,
    -665, -4180), (4180, -1540, -3815)), 3, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0295 : BasePool := (.node gPool2p30_pool30Part0293
    gPool2p30_pool30Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0296 : BasePool := (.leaf ⟨((-4505, 3740, 340), (1460,
    1255,
    5540), (3460, 4340, -1895)), 3, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0297 : BasePool := (.leaf ⟨((865, -5800, 100), (-3400,
    -425,
    4760), (-4700, -760, -3425)), 3, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0298 : BasePool := (.node gPool2p30_pool30Part0296
    gPool2p30_pool30Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0299 : BasePool := (.node gPool2p30_pool30Part0295
    gPool2p30_pool30Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0300 : BasePool := (.node gPool2p30_pool30Part0292
    gPool2p30_pool30Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0301 : BasePool := (.leaf ⟨((4415, 3040, 2380), (-2720,
    5015, -1360), (-2740, -80, 5185)), 4, 0, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0302 : BasePool := (.leaf ⟨((-4505, -340, 3740), (-3460,
    -1895, -4340), (1460, -5540, 1255)), 4, 0, 13,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0303 : BasePool := (.node gPool2p30_pool30Part0301
    gPool2p30_pool30Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0304 : BasePool := (.leaf ⟨((1395, 990, 5610), (-2574,
    -5043, 1530), (5082, -2826, -765)), 0, 4, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0305 : BasePool := (.leaf ⟨((-1965, 1530, -5310), (-630,
    -5661, -1398), (-5490, 102, 2061)), 0, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0306 : BasePool := (.node gPool2p30_pool30Part0304
    gPool2p30_pool30Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0307 : BasePool := (.node gPool2p30_pool30Part0303
    gPool2p30_pool30Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0308 : BasePool := (.leaf ⟨((2205, -5082, 1926), (-3990,
    -2925, -3150), (3690, -126, -4557)), 0, 6,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0309 : BasePool := (.leaf ⟨((765, -5406, -2142), (-5730,
    -333, -1206), (990, 2250, -5325)), 0, 6, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0310 : BasePool := (.node gPool2p30_pool30Part0308
    gPool2p30_pool30Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0311 : BasePool := (.leaf ⟨((-765, -3762, -4434), (-4590,
    -2355, 2790), (-3570, 3834, -2637)), 0, 6,
    17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0312 : BasePool := (.leaf ⟨((-985, 140, 5780), (-1180,
    5735,
    -340), (-5660, -1220, -935)), 1, 0, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0313 : BasePool := (.node gPool2p30_pool30Part0311
    gPool2p30_pool30Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0314 : BasePool := (.node gPool2p30_pool30Part0310
    gPool2p30_pool30Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0315 : BasePool := (.node gPool2p30_pool30Part0307
    gPool2p30_pool30Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0316 : BasePool := (.node gPool2p30_pool30Part0300
    gPool2p30_pool30Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0317 : BasePool := (.node gPool2p30_pool30Part0285
    gPool2p30_pool30Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0318 : BasePool := (.leaf ⟨((-2665, 1040, 5120), (4720,
    -1985,
    2860), (2240, 5420, 65)), 1, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0319 : BasePool := (.leaf ⟨((1535, -5380, -1760), (3460,
    2335, -4120),
    (4480, 40, 3785)), 2, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0320 : BasePool := (.node gPool2p30_pool30Part0318
    gPool2p30_pool30Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0321 : BasePool := (.leaf ⟨((-95, -4940, -3160), (-4660,
    -1855, 3040),
    (-3560, 2560, -3895)), 2, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0322 : BasePool := (.leaf ⟨((-1865, -80, -5560), (-5360,
    -1535, 1820),
    (-1480, 5660, 415)), 2, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0323 : BasePool := (.node gPool2p30_pool30Part0321
    gPool2p30_pool30Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0324 : BasePool := (.node gPool2p30_pool30Part0320
    gPool2p30_pool30Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0325 : BasePool := (.leaf ⟨((-4415, -80, 3860), (560,
    -5815,
    520), (3820, 760, 4385)), 2, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0326 : BasePool := (.leaf ⟨((-2135, -5000, -2200),
    (-2200,
    -1375, 5260),
    (-5000, 2740, -1375)), 2, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0327 : BasePool := (.node gPool2p30_pool30Part0325
    gPool2p30_pool30Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0328 : BasePool := (.leaf ⟨((865, 5800, -100), (3400,
    -425,
    4760),
    (4700, -760, -3425)), 2, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0329 : BasePool := (.leaf ⟨((-1535, 1820, -5360), (5660,
    415, -1480), (-80,
    -5560, -1865)), 3, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0330 : BasePool := (.node gPool2p30_pool30Part0328
    gPool2p30_pool30Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0331 : BasePool := (.node gPool2p30_pool30Part0327
    gPool2p30_pool30Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0332 : BasePool := (.node gPool2p30_pool30Part0324
    gPool2p30_pool30Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0333 : BasePool := (.leaf ⟨((-3785, 1760, 4120), (4480,
    1535, 3460), (-40, 5380, -2335)), 3, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0334 : BasePool := (.leaf ⟨((665, 2140, 5420), (5780,
    -935,
    -340), (740, 5380, -2215)), 3, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0335 : BasePool := (.node gPool2p30_pool30Part0333
    gPool2p30_pool30Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0336 : BasePool := (.leaf ⟨((2975, -3740, -3400), (3740,
    -1025, 4400), (-3400, -4400, 1865)), 3, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0337 : BasePool := (.leaf ⟨((-2665, -1040, -5120),
    (-4720,
    -1985, 2860), (-2240, 5420, 65)), 4, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0338 : BasePool := (.node gPool2p30_pool30Part0336
    gPool2p30_pool30Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0339 : BasePool := (.node gPool2p30_pool30Part0335
    gPool2p30_pool30Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0340 : BasePool := (.leaf ⟨((-5215, -1160,
    -2420), (-1720, -2615, 4960), (-2060, 5120, 1985)), 4, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0341 : BasePool := (.leaf ⟨((4385, 520,
    -3860), (760, -5815, 80), (-3820, -560, -4415)), 4, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0342 : BasePool := (.node gPool2p30_pool30Part0340
    gPool2p30_pool30Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0343 : BasePool := (.leaf ⟨((-5015, 1760,
    2480), (-2720, -4735, -2140), (1360, -2980, 4865)), 4, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0344 : BasePool := (.leaf ⟨((-45, -5610,
    1710), (-5178, -765, -2646), (2754, -1530, -4947)), 0, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0345 : BasePool := (.node gPool2p30_pool30Part0343
    gPool2p30_pool30Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0346 : BasePool := (.node gPool2p30_pool30Part0342
    gPool2p30_pool30Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0347 : BasePool := (.node gPool2p30_pool30Part0339
    gPool2p30_pool30Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0348 : BasePool := (.node gPool2p30_pool30Part0332
    gPool2p30_pool30Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0349 : BasePool := (.leaf ⟨((-4221, -2490, -3222), (-870,
    5085, -2790), (3978, -1530, -4029)), 0, 3, 7,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0350 : BasePool := (.leaf ⟨((-1965, -1530, -5310), (5094,
    1683, -2370), (2142, -5406, 765)), 0, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0351 : BasePool := (.node gPool2p30_pool30Part0349
    gPool2p30_pool30Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0352 : BasePool := (.leaf ⟨((-3789, -3798, -2370),
    (-3402,
    4461, -1710), (2910, 270, -5085)), 0, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0353 : BasePool := (.leaf ⟨((675, 1950, 5490), (5826,
    -243,
    -630), (18, 5526, -1965)), 0, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0354 : BasePool := (.node gPool2p30_pool30Part0352
    gPool2p30_pool30Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0355 : BasePool := (.node gPool2p30_pool30Part0351
    gPool2p30_pool30Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0356 : BasePool := (.leaf ⟨((3267, -2706, -4050), (-2910,
    -4995, 990), (-3906, 1458, -4125)), 0, 4, 13,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0357 : BasePool := (.leaf ⟨((-1965, -1530, 5310), (630,
    -5661, -1398), (5490, 102, 2061)), 0, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0358 : BasePool := (.node gPool2p30_pool30Part0356
    gPool2p30_pool30Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0359 : BasePool := (.leaf ⟨((-45, -2754, 5178), (-1710,
    -4947, -2646), (5610, -1530, -765)), 0, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0360 : BasePool := (.leaf ⟨((2205, 5406, 558), (2910,
    -1683,
    4806), (4590, -1530, -3315)), 0, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0361 : BasePool := (.node gPool2p30_pool30Part0359
    gPool2p30_pool30Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0362 : BasePool := (.node gPool2p30_pool30Part0358
    gPool2p30_pool30Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0363 : BasePool := (.node gPool2p30_pool30Part0355
    gPool2p30_pool30Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0364 : BasePool := (.leaf ⟨((-765, -5610, 1530), (-3990,
    1629, 3978), (-4230, -522, -4029)),
    0, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0365 : BasePool := (.leaf ⟨((-765, 5610, -1530), (3990,
    1629, 3978), (4230, -522, -4029)), 0, 6, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0366 : BasePool := (.node gPool2p30_pool30Part0364
    gPool2p30_pool30Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0367 : BasePool := (.leaf ⟨((-675, 18, 5826), (5490,
    1965,
    630), (-1950, 5526, -243)), 0, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0368 : BasePool := (.leaf ⟨((-4183, 1160, 3944), (-1160,
    5065, -2720), (-3944, -2720, -3383)), 1, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0369 : BasePool := (.node gPool2p30_pool30Part0367
    gPool2p30_pool30Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0370 : BasePool := (.node gPool2p30_pool30Part0366
    gPool2p30_pool30Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0371 : BasePool := (.leaf ⟨((-3785, -3560, -2720), (536,
    -3895, 4352), (-4448, 2560, 2839)), 1, 3,
    1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0372 : BasePool := (.leaf ⟨((833, -1360, -5644), (-2240,
    5185, -1580), (5356, 2380, 217)), 1, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0373 : BasePool := (.node gPool2p30_pool30Part0371
    gPool2p30_pool30Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0374 : BasePool := (.leaf ⟨((-217, 1580, -5644), (2380,
    5185, 1360), (5356, -2240, -833)), 1, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0375 : BasePool := (.leaf ⟨((-4513, -3700, 584), (-3020,
    4135, 2860), (-2216, 1900, -5087)), 1, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0376 : BasePool := (.node gPool2p30_pool30Part0374
    gPool2p30_pool30Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0377 : BasePool := (.node gPool2p30_pool30Part0373
    gPool2p30_pool30Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0378 : BasePool := (.node gPool2p30_pool30Part0370
    gPool2p30_pool30Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0379 : BasePool := (.node gPool2p30_pool30Part0363
    gPool2p30_pool30Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0380 : BasePool := (.node gPool2p30_pool30Part0348
    gPool2p30_pool30Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0381 : BasePool := (.node gPool2p30_pool30Part0317
    gPool2p30_pool30Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0382 : BasePool := (.leaf ⟨((2335, 3460, 4120), (3196,
    -4505, 1972),
    (4328, 1460, -3679)), 1, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0383 : BasePool := (.leaf ⟨((-3937, -2140, -3784),
    (-3740,
    -935, 4420),
    (-2216, 5380, -737)), 1, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0384 : BasePool := (.node gPool2p30_pool30Part0382
    gPool2p30_pool30Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0385 : BasePool := (.leaf ⟨((2719, 2200, 4708), (5192,
    -1375, -2356),
    (220, 5260, -2585)), 1, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0386 : BasePool := (.leaf ⟨((-1055, 5560, 1540), (5416,
    415,
    2212), (1988,
    1820, -5209)), 1, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0387 : BasePool := (.node gPool2p30_pool30Part0385
    gPool2p30_pool30Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0388 : BasePool := (.node gPool2p30_pool30Part0384
    gPool2p30_pool30Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0389 : BasePool := (.leaf ⟨((2273, 2936, -4540), (536,
    -5023,
    -2980), (-5380, 740, -2215)), 1, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0390 : BasePool := (.leaf ⟨((3553, 3196, 3400), (-3196,
    -1447, 4700),
    (3400, -4700, 865)), 1, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0391 : BasePool := (.node gPool2p30_pool30Part0389
    gPool2p30_pool30Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0392 : BasePool := (.leaf ⟨((4415, -2380, -3040), (3820,
    2023, 3964),
    (-560, -4964, 3073)), 1, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0393 : BasePool := (.leaf ⟨((-2335, 5372, 296), (5380,
    2329,
    172), (40, 340,
    -5855)), 1, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0394 : BasePool := (.node gPool2p30_pool30Part0392
    gPool2p30_pool30Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0395 : BasePool := (.node gPool2p30_pool30Part0391
    gPool2p30_pool30Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0396 : BasePool := (.node gPool2p30_pool30Part0388
    gPool2p30_pool30Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0397 : BasePool := (.leaf ⟨((1895, -1396, 5372), (-340,
    -5695,
    -1360), (5540, 128, -1921)), 1, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0398 : BasePool := (.leaf ⟨((4385, -3820, -760), (1900,
    3097, -4604),
    (3400, 3196, 3553)), 1, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0399 : BasePool := (.node gPool2p30_pool30Part0397
    gPool2p30_pool30Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0400 : BasePool := (.leaf ⟨((-385, 5852, -64), (-380,
    -89,
    -5852),
    (-5840, -380, 385)), 1, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0401 : BasePool := (.leaf ⟨((-2335, -5380, -40), (1220,
    -487, -5716), (5240,
    -2284, 1313)), 1, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0402 : BasePool := (.node gPool2p30_pool30Part0400
    gPool2p30_pool30Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0403 : BasePool := (.node gPool2p30_pool30Part0399
    gPool2p30_pool30Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0404 : BasePool := (.leaf ⟨((-2585, 2860, 4420), (-2860,
    -4897,
    1496), (4420, -1496, 3553)), 1, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0405 : BasePool := (.leaf ⟨((3935, -3640, -2380), (3640,
    4513, -884),
    (2380, -884, 5287)), 1, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0406 : BasePool := (.node gPool2p30_pool30Part0404
    gPool2p30_pool30Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0407 : BasePool := (.leaf ⟨((2615, -1600, 5000), (-5120,
    457, 2824),
    (-1160, -5624, -1193)), 1, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0408 : BasePool := (.leaf ⟨((4223, 3836, 1360), (-3164,
    4327, -2380),
    (-2560, 980, 5185)), 2, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0409 : BasePool := (.node gPool2p30_pool30Part0407
    gPool2p30_pool30Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0410 : BasePool := (.node gPool2p30_pool30Part0406
    gPool2p30_pool30Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0411 : BasePool := (.node gPool2p30_pool30Part0403
    gPool2p30_pool30Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0412 : BasePool := (.node gPool2p30_pool30Part0396
    gPool2p30_pool30Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0413 : BasePool := (.leaf ⟨((-3905, -560,
    4340), (-3808, -2431, -3740), (2156, -5308, 1255)), 2, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0414 : BasePool := (.leaf ⟨((415, -1820,
    -5560), (-4580, 3367, -1444), (3640, 4444, -1183)), 2, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0415 : BasePool := (.node gPool2p30_pool30Part0413
    gPool2p30_pool30Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0416 : BasePool := (.leaf ⟨((-2615,
    -2144, -4792), (4960, 745, -3040), (1720, -5408, 1481)), 2, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0417 : BasePool := (.leaf ⟨((-3145, -4624,
    1768), (-1040, 2665, 5120), (-4840, 2432, -2249)), 2, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0418 : BasePool := (.node gPool2p30_pool30Part0416
    gPool2p30_pool30Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0419 : BasePool := (.node gPool2p30_pool30Part0415
    gPool2p30_pool30Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0420 : BasePool := (.leaf ⟨((-2465, -140, -5320), (-2380,
    5273, 964), (4760, 2564, -2273)), 2, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0421 : BasePool := (.leaf ⟨((2663, -3260, -4084), (-3460,
    2335, -4120), (3916, 4280, -863)), 3, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0422 : BasePool := (.node gPool2p30_pool30Part0420
    gPool2p30_pool30Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0423 : BasePool := (.leaf ⟨((2791, -2788, -4340), (-4900,
    -2975, -1240), (-1612, 4216, -3745)), 3, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0424 : BasePool := (.leaf ⟨((-863, -3316, -4760), (4916,
    2137, -2380), (3080, -4340, 2465)), 3, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0425 : BasePool := (.node gPool2p30_pool30Part0423
    gPool2p30_pool30Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0426 : BasePool := (.node gPool2p30_pool30Part0422
    gPool2p30_pool30Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0427 : BasePool := (.node gPool2p30_pool30Part0419
    gPool2p30_pool30Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0428 : BasePool := (.leaf ⟨((863, -5684, 1160), (-5684,
    -1063, -980), (1160, -980, -5665)), 3, 4,
    10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0429 : BasePool := (.leaf ⟨((-737, 2216, 5380), (3784,
    -3937, 2140), (4420, 3740, -935)), 3, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0430 : BasePool := (.node gPool2p30_pool30Part0428
    gPool2p30_pool30Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0431 : BasePool := (.leaf ⟨((-193, -3476, -4720), (3124,
    -4057, 2860), (-4960, -2420, 1985)), 3, 4, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0432 : BasePool := (.leaf ⟨((-2471, 5228, -980), (4940,
    1855, -2560), (-1972, -1904, -5185)), 3, 4, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0433 : BasePool := (.node gPool2p30_pool30Part0431
    gPool2p30_pool30Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0434 : BasePool := (.node gPool2p30_pool30Part0430
    gPool2p30_pool30Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0435 : BasePool := (.leaf ⟨((4681, -808, -3440), (1880,
    -4265, 3560), (-2992, -3944,
    -3145)), 3, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0436 : BasePool := (.leaf ⟨((4505, -2516, -2788), (-1460,
    -5185, 2320), (-3460, -1088,
    -4609)), 3, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0437 : BasePool := (.node gPool2p30_pool30Part0435
    gPool2p30_pool30Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0438 : BasePool := (.leaf ⟨((-425, -5848, 136), (-2600,
    311,
    5248), (-5240, 320,
    -2615)), 3, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0439 : BasePool := (.leaf ⟨((-3145, 4624, -1768), (1040,
    2665, 5120), (4840, 2432, -2249)),
    3, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0440 : BasePool := (.node gPool2p30_pool30Part0438
    gPool2p30_pool30Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0441 : BasePool := (.node gPool2p30_pool30Part0437
    gPool2p30_pool30Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0442 : BasePool := (.node gPool2p30_pool30Part0434
    gPool2p30_pool30Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0443 : BasePool := (.node gPool2p30_pool30Part0427
    gPool2p30_pool30Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0444 : BasePool := (.node gPool2p30_pool30Part0412
    gPool2p30_pool30Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0445 : BasePool := (.leaf ⟨((985, 5660, 1180), (3580,
    -1537, 4384), (4540, -16, -3713)), 3, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0446 : BasePool := (.leaf ⟨((-1865, 5360, 1480), (-4400,
    -2377,
    3064), (3400, -136, 4777)), 3, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0447 : BasePool := (.node gPool2p30_pool30Part0445
    gPool2p30_pool30Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0448 : BasePool := (.leaf ⟨((-4865, -3040, -1220),
    (-2800,
    4993, -1276), (1700, -476, -5593)), 3, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0449 : BasePool := (.leaf ⟨((-535, 5584, 1712), (-5840,
    -535,
    -80), (80, -1712, 5609)), 3, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0450 : BasePool := (.node gPool2p30_pool30Part0448
    gPool2p30_pool30Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0451 : BasePool := (.node gPool2p30_pool30Part0447
    gPool2p30_pool30Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0452 : BasePool := (.leaf ⟨((-2465, 140, 5320), (2380,
    5273, 964), (-4760, 2564, -2273)), 3, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0453 : BasePool := (.leaf ⟨((1559, 1360, 5488), (-4912,
    3145,
    616), (-2800, -4760, 1975)), 4, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0454 : BasePool := (.node gPool2p30_pool30Part0452
    gPool2p30_pool30Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0455 : BasePool := (.leaf ⟨((4769, -3020, -1592), (1292,
    -935,
    5644), (-3160, -4940, -95)), 4, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0456 : BasePool := (.leaf ⟨((2135, 1240, 5320), (-5416,
    1225, 1888),
    (-712, -5600, 1591)), 4, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0457 : BasePool := (.node gPool2p30_pool30Part0455
    gPool2p30_pool30Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0458 : BasePool := (.node gPool2p30_pool30Part0454
    gPool2p30_pool30Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0459 : BasePool := (.node gPool2p30_pool30Part0451
    gPool2p30_pool30Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0460 : BasePool := (.leaf ⟨((65, -2240, -5420), (784,
    5375, -2212), (5812, -700, 359)), 4, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0461 : BasePool := (.leaf ⟨((511, 1820, 5552), (-5252,
    2585,
    -364), (-2560, -4940, 1855)), 4, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0462 : BasePool := (.node gPool2p30_pool30Part0460
    gPool2p30_pool30Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0463 : BasePool := (.leaf ⟨((-4135, -476, 4132), (3740,
    -2975, 3400), (1820, 5032, 2401)), 4, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0464 : BasePool := (.leaf ⟨((-2335, 5380, 40), (-1220,
    -487,
    -5716), (-5240, -2284, 1313)), 4, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0465 : BasePool := (.node gPool2p30_pool30Part0463
    gPool2p30_pool30Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0466 : BasePool := (.node gPool2p30_pool30Part0462
    gPool2p30_pool30Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0467 : BasePool := (.leaf ⟨((2215, -2980, -4540),
    (740, 5023, -2936), (5380, 536, 2273)), 4, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0468 : BasePool := (.leaf ⟨((-2975, -952, 4964), (-3400,
    4639, -1148), (-3740, -3460, -2905)), 4, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0469 : BasePool := (.node gPool2p30_pool30Part0467
    gPool2p30_pool30Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0470 : BasePool := (.leaf ⟨((4135, 1820, 3740),
    (-700, 5503, -1904), (-4100, 896, 4097)), 4, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0471 : BasePool := (.leaf ⟨((-2585, -2860, -4420), (2860,
    -4897, 1496), (-4420, -1496, 3553)), 4, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0472 : BasePool := (.node gPool2p30_pool30Part0470
    gPool2p30_pool30Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0473 : BasePool := (.node gPool2p30_pool30Part0469
    gPool2p30_pool30Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0474 : BasePool := (.node gPool2p30_pool30Part0466
    gPool2p30_pool30Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0475 : BasePool := (.node gPool2p30_pool30Part0459
    gPool2p30_pool30Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0476 : BasePool := (.leaf ⟨((-1895, -4636, -3052),
    (-3460,
    -1535, 4480), (-4340, 3248, -2239)), 4, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0477 : BasePool := (.leaf ⟨((985, -4540, -3580), (-1180,
    -3713, 4384), (-5660, -16, -1537)), 4, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0478 : BasePool := (.node gPool2p30_pool30Part0476
    gPool2p30_pool30Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0479 : BasePool := (.leaf ⟨((4135, -1900, -3700), (2860,
    5087, 584), (3020, -2216, 4513)), 4, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0480 : BasePool := (.leaf ⟨((-415, -4580, 3640), (-1820,
    -3367, -4444), (5560, -1444, -1183)), 4, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0481 : BasePool := (.node gPool2p30_pool30Part0479
    gPool2p30_pool30Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0482 : BasePool := (.node gPool2p30_pool30Part0478
    gPool2p30_pool30Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0483 : BasePool := (.leaf ⟨((-425, -3400, -4760), (4760,
    -2975, 1700), (-3400, -3740, 2975)), 3, 0, 0,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0484 : BasePool := (.leaf ⟨((115, 1150, -5750), (5290,
    2461,
    598), (2530, -5198, -989)), 1, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0485 : BasePool := (.node gPool2p30_pool30Part0483
    gPool2p30_pool30Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0486 : BasePool := (.leaf ⟨((4505, -2788, 2516), (-3740,
    -2975, 3400), (-340, -4216, -4063)), 1, 5, 0,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0487 : BasePool := (.leaf ⟨((4505, 2788, -2516), (3740,
    -2975, 3400), (340, -4216, -4063)), 4, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0488 : BasePool := (.node gPool2p30_pool30Part0486
    gPool2p30_pool30Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0489 : BasePool := (.node gPool2p30_pool30Part0485
    gPool2p30_pool30Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0490 : BasePool := (.node gPool2p30_pool30Part0482
    gPool2p30_pool30Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0491 : BasePool := (.leaf ⟨((-115, 5750, -1150), (4370,
    851,
    3818), (3910, -782, -4301)), 1,
    5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0492 : BasePool := (.leaf ⟨((-115, -4370, -3910), (2530,
    -3565, 3910), (-5290, -1610, 1955)), 3, 0, 4,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0493 : BasePool := (.node gPool2p30_pool30Part0491
    gPool2p30_pool30Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0494 : BasePool := (.leaf ⟨((1955, 3910, -3910), (-1610,
    -3565, -4370), (-5290, 2530, -115)), 3, 0,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0495 : BasePool := (.leaf ⟨((3545, -4660, -340), (3460,
    2905, -3740), (3140, 2060, 4505)), 1, 0, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0496 : BasePool := (.node gPool2p30_pool30Part0494
    gPool2p30_pool30Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0497 : BasePool := (.node gPool2p30_pool30Part0493
    gPool2p30_pool30Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0498 : BasePool := (.leaf ⟨((-2835, 3690, 3570), (-5130,
    -1869, -2142), (-210, -4158,
    4131)), 0, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0499 : BasePool := (.leaf ⟨((-765, -5670, -1290), (-1530,
    -1059, 5562), (-5610, 1062,
    -1341)), 0, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0500 : BasePool := (.node gPool2p30_pool30Part0498
    gPool2p30_pool30Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0501 : BasePool := (.leaf ⟨((1535, -1760, 5380), (4480,
    3785, -40), (-3460, 4120,
    2335)), 4, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0502 : BasePool := (.leaf ⟨((765, 2142, 5406), (-5310,
    -1965, 1530), (2370, -5094, 1683)),
    0, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0503 : BasePool := (.node gPool2p30_pool30Part0501
    gPool2p30_pool30Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0504 : BasePool := (.node gPool2p30_pool30Part0500
    gPool2p30_pool30Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0505 : BasePool := (.node gPool2p30_pool30Part0497
    gPool2p30_pool30Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0506 : BasePool := (.node gPool2p30_pool30Part0490
    gPool2p30_pool30Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0507 : BasePool := (.node gPool2p30_pool30Part0475
    gPool2p30_pool30Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0508 : BasePool := (.node gPool2p30_pool30Part0444
    gPool2p30_pool30Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0509 : BasePool := (.node gPool2p30_pool30Part0381
    gPool2p30_pool30Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p30_pool30Part0510 : BasePool := (.node gPool2p30_pool30Part0254
    gPool2p30_pool30Part0509)

/-- Generated certificate root. -/
noncomputable def pool30 : BasePool := gPool2p30_pool30Part0510

theorem pool30_ok : poolValid 17 23 dirs17 dirs23 pool30 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
