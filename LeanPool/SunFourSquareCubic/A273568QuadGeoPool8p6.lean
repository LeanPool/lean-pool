/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p6 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool6` for the quad geo pool8p6 case. -/
noncomputable abbrev gPool8p6_pool6_part_0000 : BasePool := (.leaf ⟨((-5845, 5128, 6296), (4840,
    8429, -2372), (-6520, 1660, -7405)), 3, 6, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0001 : BasePool := (.leaf ⟨((1301, -32, -9920), (4640,
    8845,
    580), (8768, -4676, 1165)), 4, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0002 : BasePool := (.node gPool8p6_pool6_part_0000
    gPool8p6_pool6_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0003 : BasePool := (.leaf ⟨((-6149, 7868, 620), (3380,
    1915,
    9220), (7132, 5876, -3835)), 4, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0004 : BasePool := (.leaf ⟨((6899, 7132, -1280), (1060,
    755,
    9920),
    (7168, -6976, -235)), 4, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0005 : BasePool := (.node gPool8p6_pool6_part_0003
    gPool8p6_pool6_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0006 : BasePool := (.node gPool8p6_pool6_part_0002
    gPool8p6_pool6_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0007 : BasePool := (.leaf ⟨((-6971, 7172, 260), (-3980,
    -4165, 8180), (5972, 5596, 5755)), 4, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0008 : BasePool := (.leaf ⟨((2171, -9572, -1940), (-9460,
    -2555,
    2020), (-2428, 1396, -9605)), 4, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0009 : BasePool := (.node gPool8p6_pool6_part_0007
    gPool8p6_pool6_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0010 : BasePool := (.leaf ⟨((3947, -9104, -1280), (-6896,
    -3853, 6140), (-6080, -1540, -7795)), 4, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0011 : BasePool := (.leaf ⟨((-8173, -764, -5720), (2236,
    8723, -4360), (5320, -4840, -6955)), 4, 1, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0012 : BasePool := (.node gPool8p6_pool6_part_0010
    gPool8p6_pool6_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0013 : BasePool := (.node gPool8p6_pool6_part_0009
    gPool8p6_pool6_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0014 : BasePool := (.node gPool8p6_pool6_part_0006
    gPool8p6_pool6_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0015 : BasePool := (.leaf ⟨((-3451,
    8932, -2900), (-2900, 1925, 9380), (8932, 4076, 1925)), 4, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0016 : BasePool := (.leaf ⟨((8813, -4616,
    1060), (-584, 1163, 9920), (-4700, -8800, 755)), 4, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0017 : BasePool := (.node gPool8p6_pool6_part_0015
    gPool8p6_pool6_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0018 : BasePool := (.leaf ⟨((3955, -6160,
    -6820), (-8272, -5621, 280), (-4004, 5528, -7315)), 4, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0019 : BasePool := (.leaf ⟨((6955, -4360,
    5720), (-3752, 4589, 8060), (-6136, -7748, 1555)), 4, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0020 : BasePool := (.node gPool8p6_pool6_part_0018
    gPool8p6_pool6_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0021 : BasePool := (.node gPool8p6_pool6_part_0017
    gPool8p6_pool6_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0022 : BasePool := (.leaf ⟨((5971, 7028, -3880), (-4940,
    -595,
    -8680), (-6328, 7096, 3115)), 4, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0023 : BasePool := (.leaf ⟨((461, 2848, 9580), (-4640,
    8555,
    -2320), (-8852, -4336, 1715)), 4, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0024 : BasePool := (.node gPool8p6_pool6_part_0022
    gPool8p6_pool6_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0025 : BasePool := (.leaf ⟨((9901, -232, -1420), (-1400,
    725,
    -9880), (332, 9976, 685)), 4, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0026 : BasePool := (.leaf ⟨((-9709, -2312, 700), (-1960,
    5845,
    -7880), (1412, -7784, -6125)), 4, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0027 : BasePool := (.node gPool8p6_pool6_part_0025
    gPool8p6_pool6_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0028 : BasePool := (.node gPool8p6_pool6_part_0024
    gPool8p6_pool6_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0029 : BasePool := (.node gPool8p6_pool6_part_0021
    gPool8p6_pool6_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0030 : BasePool := (.node gPool8p6_pool6_part_0014
    gPool8p6_pool6_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0031 : BasePool := (.leaf ⟨((-3835, 9220, -620), (-8492,
    -3781, -3700), (-3644, -892,
    9275)), 4, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0032 : BasePool := (.leaf ⟨((7301, 4468, -5180), (-6820,
    4165,
    -6020), (-532, 7924,
    6085)), 4, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0033 : BasePool := (.node gPool8p6_pool6_part_0031
    gPool8p6_pool6_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0034 : BasePool := (.leaf ⟨((7157, -6824, -1520), (-1624,
    493,
    -9860), (6800, 7300,
    -755)), 4, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0035 : BasePool := (.leaf ⟨((-7237, 1684, 6700), (5884,
    6587,
    4700), (-3620, 7340,
    -5755)), 4, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0036 : BasePool := (.node gPool8p6_pool6_part_0034
    gPool8p6_pool6_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0037 : BasePool := (.node gPool8p6_pool6_part_0033
    gPool8p6_pool6_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0038 : BasePool := (.leaf ⟨((-5909, 1088, 8000), (8000,
    2125,
    5620),
    (-1088, 9716, -2125)), 4, 1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0039 : BasePool := (.leaf ⟨((109, 2012, 9800), (-3100,
    9325,
    -1880),
    (-9512, -3016, 725)), 4, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0040 : BasePool := (.node gPool8p6_pool6_part_0038
    gPool8p6_pool6_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0041 : BasePool := (.leaf ⟨((-9365, 1280, -3280), (3392,
    781,
    -9380),
    (-944, -9892, -1165)), 4, 1, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0042 : BasePool := (.leaf ⟨((7979, -1928, -5720), (5800,
    5075,
    6380),
    (1672, -8404, 5165)), 4, 1, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0043 : BasePool := (.node gPool8p6_pool6_part_0041
    gPool8p6_pool6_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0044 : BasePool := (.node gPool8p6_pool6_part_0040
    gPool8p6_pool6_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0045 : BasePool := (.node gPool8p6_pool6_part_0037
    gPool8p6_pool6_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0046 : BasePool := (.leaf ⟨((-7669, -2192, 6040),
    (-2320, 9715, 580), (-5992, -956, -7955)), 4, 1, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0047 : BasePool := (.leaf ⟨((-9395, 3440, 20), (3088,
    8459, -4360), (-1516, -4088, -9005)), 4, 1, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0048 : BasePool := (.node gPool8p6_pool6_part_0046
    gPool8p6_pool6_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0049 : BasePool := (.leaf ⟨((-7379, 620, 6728),
    (-5228, -6835, -5104), (4280, -7280, 5365)), 4, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0050 : BasePool := (.leaf ⟨((-6989, 4640, -5452),
    (-2048, 6005, 7736), (6860, 6520, -3245)), 4, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0051 : BasePool := (.node gPool8p6_pool6_part_0049
    gPool8p6_pool6_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0052 : BasePool := (.node gPool8p6_pool6_part_0048
    gPool8p6_pool6_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0053 : BasePool := (.leaf ⟨((-8749,
    4360, -2132), (-568, 3445, 9376), (4820, 8320, -2765)), 4, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0054 : BasePool := (.leaf ⟨((-9589, -1280,
    -2552), (2848, -4915, -8236), (-200, -8620, 5075)), 4, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0055 : BasePool := (.node gPool8p6_pool6_part_0053
    gPool8p6_pool6_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0056 : BasePool := (.leaf ⟨((-7819,
    -5240, -3392), (4792, -1555, -8644), (4000, -8380, 3725)), 4, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0057 : BasePool := (.leaf ⟨((5845,
    -6520, -4840), (6296, 7405, -2372), (5128, -1660, 8429)), 4, 2, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0058 : BasePool := (.node gPool8p6_pool6_part_0056
    gPool8p6_pool6_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0059 : BasePool := (.node gPool8p6_pool6_part_0055
    gPool8p6_pool6_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0060 : BasePool := (.node gPool8p6_pool6_part_0052
    gPool8p6_pool6_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0061 : BasePool := (.node gPool8p6_pool6_part_0045
    gPool8p6_pool6_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0062 : BasePool := (.node gPool8p6_pool6_part_0030
    gPool8p6_pool6_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0063 : BasePool := (.leaf ⟨((-2933, 3080, 9056), (-8120,
    4205,
    -4060), (-5056, -8540,
    1267)), 4, 2, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0064 : BasePool := (.leaf ⟨((5771, -8120, 928), (8072,
    5485,
    -2204), (1280, 2020, 9715)),
    4, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0065 : BasePool := (.node gPool8p6_pool6_part_0063
    gPool8p6_pool6_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0066 : BasePool := (.leaf ⟨((-8819, 2180, -4192), (-892,
    -9485, -3056), (-4640, -2320,
    8555)), 4, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0067 : BasePool := (.leaf ⟨((5771, -8120, 928), (1672,
    2285,
    9596), (-8000, -5380, 2675)),
    4, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0068 : BasePool := (.node gPool8p6_pool6_part_0066
    gPool8p6_pool6_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0069 : BasePool := (.node gPool8p6_pool6_part_0065
    gPool8p6_pool6_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0070 : BasePool := (.leaf ⟨((7795, -5680, 2660), (2416,
    6635,
    7088), (-5788,
    -4880, 6541)), 4, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0071 : BasePool := (.leaf ⟨((2539, 3920, -8848), (8848,
    2765,
    3764), (3920, -8780,
    -2765)), 4, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0072 : BasePool := (.node gPool8p6_pool6_part_0070
    gPool8p6_pool6_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0073 : BasePool := (.leaf ⟨((-1285, 9820, 1420), (-9716,
    -955,
    -2188), (-2012,
    -1660, 9659)), 4, 2, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0074 : BasePool := (.leaf ⟨((-3451, -2900, 8932), (-3332,
    9275, 1724), (-8780,
    -2380, -4165)), 4, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0075 : BasePool := (.node gPool8p6_pool6_part_0073
    gPool8p6_pool6_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0076 : BasePool := (.node gPool8p6_pool6_part_0072
    gPool8p6_pool6_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0077 : BasePool := (.node gPool8p6_pool6_part_0069
    gPool8p6_pool6_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0078 : BasePool := (.leaf ⟨((-8891, 20, -4588), (4388,
    -2885, -8516), (-1340, -9580, 2555)), 4, 2, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0079 : BasePool := (.leaf ⟨((5621, -3560, -7472), (7528,
    -1555, 6404), (-3440, -9220, 1805)), 4, 2, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0080 : BasePool := (.node gPool8p6_pool6_part_0078
    gPool8p6_pool6_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0081 : BasePool := (.leaf ⟨((5755, -7780, 2540),
    (8044, 4805, -3508), (1508, 4060, 9019)), 4, 2, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0082 : BasePool := (.leaf ⟨((-9083, -4180, 356), (2660,
    -6395, -7220), (3244, -6460, 6917)), 4, 2, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0083 : BasePool := (.node gPool8p6_pool6_part_0081
    gPool8p6_pool6_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0084 : BasePool := (.node gPool8p6_pool6_part_0080
    gPool8p6_pool6_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0085 : BasePool := (.leaf ⟨((-7493, -1180,
    6524), (2540, -9605, 1180), (6124, 2540, 7493)), 4, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0086 : BasePool := (.leaf ⟨((8341, 1520, 5312),
    (5488, -1165, -8284), (-640, 9820, -1805)), 4, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0087 : BasePool := (.node gPool8p6_pool6_part_0085
    gPool8p6_pool6_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0088 : BasePool := (.leaf ⟨((-251, 4220, 9068),
    (-9932, 965, -724), (-1180, -9020, 4165)), 4, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0089 : BasePool := (.leaf ⟨((8635, 2780, 4220), (-4364,
    8315, 3452), (-2548, -4820, 8389)), 4, 3, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0090 : BasePool := (.node gPool8p6_pool6_part_0088
    gPool8p6_pool6_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0091 : BasePool := (.node gPool8p6_pool6_part_0087
    gPool8p6_pool6_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0092 : BasePool := (.node gPool8p6_pool6_part_0084
    gPool8p6_pool6_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0093 : BasePool := (.node gPool8p6_pool6_part_0077
    gPool8p6_pool6_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0094 : BasePool := (.leaf ⟨((-8645, 2180, -4540), (-5036,
    -3835, 7748), (-52, 8980, 4411)), 4, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0095 : BasePool := (.leaf ⟨((-3149, 1760, 9332), (832,
    9845,
    -1576), (-9460, 280, -3245)), 4, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0096 : BasePool := (.node gPool8p6_pool6_part_0094
    gPool8p6_pool6_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0097 : BasePool := (.leaf ⟨((-6061, -440, 7948), (2552,
    9355,
    2464), (-7540, 3520, -5555)), 4, 3, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0098 : BasePool := (.leaf ⟨((6523, -7540, 836), (580, 1595,
    9860), (-7564, -6380, 1477)), 4, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0099 : BasePool := (.node gPool8p6_pool6_part_0097
    gPool8p6_pool6_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0100 : BasePool := (.node gPool8p6_pool6_part_0096
    gPool8p6_pool6_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0101 : BasePool := (.leaf ⟨((4165, 6020, -6820), (7924,
    -6085,
    -532), (-4468, -5180, -7301)), 4, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0102 : BasePool := (.leaf ⟨((8429, 1660, 5128), (-2372,
    -7405,
    6296), (4840, -6520, -5845)), 4, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0103 : BasePool := (.node gPool8p6_pool6_part_0101
    gPool8p6_pool6_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0104 : BasePool := (.leaf ⟨((-6931, 4540, 5608), (-4292,
    -8845, 1856), (5800, -1120, 8075)), 4, 3, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0105 : BasePool := (.leaf ⟨((-8635, 5020, 580), (-4756,
    -7685,
    -4292), (-1708, -3980, 9019)), 4, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0106 : BasePool := (.node gPool8p6_pool6_part_0104
    gPool8p6_pool6_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0107 : BasePool := (.node gPool8p6_pool6_part_0103
    gPool8p6_pool6_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0108 : BasePool := (.node gPool8p6_pool6_part_0100
    gPool8p6_pool6_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0109 : BasePool := (.leaf ⟨((7301, -4940, 4732), (4732,
    8645,
    1724), (-4940, 980, 8645)), 4,
    3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0110 : BasePool := (.leaf ⟨((-9787, 1420, 1516), (2020,
    4805,
    8540), (484, 8660, -4987)), 4, 3, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0111 : BasePool := (.node gPool8p6_pool6_part_0109
    gPool8p6_pool6_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0112 : BasePool := (.leaf ⟨((-5741, 7580, -3112), (4388,
    -365,
    -8984), (-6920, -6520, -3115)), 4, 3,
    13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0113 : BasePool := (.leaf ⟨((4309, -6040, -6712), (-2488,
    6355, -7316), (8680, 4820, 1235)), 4, 3, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0114 : BasePool := (.node gPool8p6_pool6_part_0112
    gPool8p6_pool6_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0115 : BasePool := (.node gPool8p6_pool6_part_0111
    gPool8p6_pool6_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0116 : BasePool := (.leaf ⟨((5893, -7300, 3476), (2540,
    5755,
    7780), (-7676, -3700, 5243)),
    4, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0117 : BasePool := (.leaf ⟨((-8725, -4880, 400), (3664,
    -5965,
    7148), (-3248, 6380, 6989)), 4, 3,
    14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0118 : BasePool := (.node gPool8p6_pool6_part_0116
    gPool8p6_pool6_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0119 : BasePool := (.leaf ⟨((6805, -3280, 6560), (7216,
    4595,
    -5188), (-1312, 8260, 5491)), 4,
    3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0120 : BasePool := (.leaf ⟨((-6139, 4420, -6548), (52,
    8315,
    5564), (7900, 3380, -5125)), 4, 3, 19,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0121 : BasePool := (.node gPool8p6_pool6_part_0119
    gPool8p6_pool6_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0122 : BasePool := (.node gPool8p6_pool6_part_0118
    gPool8p6_pool6_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0123 : BasePool := (.node gPool8p6_pool6_part_0115
    gPool8p6_pool6_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0124 : BasePool := (.node gPool8p6_pool6_part_0108
    gPool8p6_pool6_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0125 : BasePool := (.node gPool8p6_pool6_part_0093
    gPool8p6_pool6_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0126 : BasePool := (.node gPool8p6_pool6_part_0062
    gPool8p6_pool6_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0127 : BasePool := (.leaf ⟨((-9197, 3896, -580), (3704,
    8053, -4640), (-1340, -4480, -8845)), 4, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0128 : BasePool := (.leaf ⟨((5771, -4928, 6520), (-4640,
    4595,
    7580), (-6728, -7396, 365)), 4, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0129 : BasePool := (.node gPool8p6_pool6_part_0127
    gPool8p6_pool6_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0130 : BasePool := (.leaf ⟨((-9715, -1280, 2020), (928,
    5771,
    8120), (-2204, 8072, -5485)), 4, 4, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0131 : BasePool := (.leaf ⟨((9677, -2036, -1520), (-1036,
    -8627,
    4960), (-2320, -4640, -8555)), 4, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0132 : BasePool := (.node gPool8p6_pool6_part_0130
    gPool8p6_pool6_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0133 : BasePool := (.node gPool8p6_pool6_part_0129
    gPool8p6_pool6_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0134 : BasePool := (.leaf ⟨((7829, 928, 6160),
    (2080, -9715, -1180), (5872, 2204, -7795)), 4, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0135 : BasePool := (.leaf ⟨((9779, -1172, -1760),
    (-1900, -8525, -4880), (-928, 5104, -8555)), 4, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0136 : BasePool := (.node gPool8p6_pool6_part_0134
    gPool8p6_pool6_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0137 : BasePool := (.leaf ⟨((5125, -1900,
    -8380), (-4292, -9019, -580), (-7444, 3892, -5435)), 4, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0138 : BasePool := (.leaf ⟨((-3269, 7292,
    6020), (6860, -2555, 6820), (6508, 6356, -4165)), 4, 4, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0139 : BasePool := (.node gPool8p6_pool6_part_0137
    gPool8p6_pool6_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0140 : BasePool := (.node gPool8p6_pool6_part_0136
    gPool8p6_pool6_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0141 : BasePool := (.node gPool8p6_pool6_part_0133
    gPool8p6_pool6_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0142 : BasePool := (.leaf ⟨((-1915, 9820, -20), (2828, 571,
    9580), (9404, 1828, -2885)), 4, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0143 : BasePool := (.leaf ⟨((7301,
    4732, -4940), (4940, -8645, -980), (-4732, -1724, -8645)), 4, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0144 : BasePool := (.node gPool8p6_pool6_part_0142
    gPool8p6_pool6_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0145 : BasePool := (.leaf ⟨((-9787, 1516, 1420), (-484,
    4987,
    -8660), (-2020, -8540, -4805)), 4, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0146 : BasePool := (.leaf ⟨((7675, -3100, -5620), (-2068,
    7099, -6740), (6076, 6332, 4805)), 4, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0147 : BasePool := (.node gPool8p6_pool6_part_0145
    gPool8p6_pool6_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0148 : BasePool := (.node gPool8p6_pool6_part_0144
    gPool8p6_pool6_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0149 : BasePool := (.leaf ⟨((2771, -9428, -1880), (2540,
    2605,
    -9320), (9272, 2104, 3115)), 4, 4, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0150 : BasePool := (.leaf ⟨((2677, -8536, -4480), (-7064,
    1427, -6940), (6560, 5020, -5645)), 4, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0151 : BasePool := (.node gPool8p6_pool6_part_0149
    gPool8p6_pool6_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0152 : BasePool := (.leaf ⟨((-493, 7624, 6460), (-1624,
    -6443,
    7480), (9860, -680, 1555)), 4, 4, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0153 : BasePool := (.leaf ⟨((-517, 6556, 7540), (-1844,
    -7483,
    6380), (9820, -1060, 1595)), 4, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0154 : BasePool := (.node gPool8p6_pool6_part_0152
    gPool8p6_pool6_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0155 : BasePool := (.node gPool8p6_pool6_part_0151
    gPool8p6_pool6_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0156 : BasePool := (.node gPool8p6_pool6_part_0148
    gPool8p6_pool6_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0157 : BasePool := (.node gPool8p6_pool6_part_0141
    gPool8p6_pool6_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0158 : BasePool := (.leaf ⟨((245, 6640, 7480), (-2608,
    -7181,
    6460), (9656, -2108,
    1555)), 4, 4, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0159 : BasePool := (.leaf ⟨((8389, 5348, -1060), (20, 1915,
    9820), (5452, -8236, 1595)),
    4, 4, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0160 : BasePool := (.node gPool8p6_pool6_part_0158
    gPool8p6_pool6_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0161 : BasePool := (.leaf ⟨((6203, -6404, 4540), (6196,
    7547,
    2180), (-4820, 1460, 8645)),
    4, 4, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0162 : BasePool := (.leaf ⟨((3307, -9376, -1120), (8224,
    3443,
    -4540), (4640, 580, 8845)), 4, 4,
    24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0163 : BasePool := (.node gPool8p6_pool6_part_0161
    gPool8p6_pool6_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0164 : BasePool := (.node gPool8p6_pool6_part_0160
    gPool8p6_pool6_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0165 : BasePool := (.leaf ⟨((4997, 4204, -7580), (4796,
    5947,
    6460), (7220, -6860,
    955)), 4, 4, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0166 : BasePool := (.leaf ⟨((-3725, 8228, 4304), (-7900,
    -371,
    -6128), (-4880, -5680,
    6635)), 4, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0167 : BasePool := (.node gPool8p6_pool6_part_0165
    gPool8p6_pool6_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0168 : BasePool := (.leaf ⟨((-3205, 9460, 580), (-3940,
    -773,
    -9164), (-8620, -3164,
    3973)), 4, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0169 : BasePool := (.leaf ⟨((205, -9940, -1120), (9940, 77,
    1136), (-1120, -1136, 9877)), 4,
    5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0170 : BasePool := (.node gPool8p6_pool6_part_0168
    gPool8p6_pool6_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0171 : BasePool := (.node gPool8p6_pool6_part_0167
    gPool8p6_pool6_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0172 : BasePool := (.node gPool8p6_pool6_part_0164
    gPool8p6_pool6_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0173 : BasePool := (.leaf ⟨((6035, -4316, 6712), (-2020,
    7315,
    6520), (-7720,
    -5288, 3541)), 4, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0174 : BasePool := (.leaf ⟨((2245, 3500, -9100), (9380,
    -3323,
    1036), (-2660, -8764,
    -4027)), 4, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0175 : BasePool := (.node gPool8p6_pool6_part_0173
    gPool8p6_pool6_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0176 : BasePool := (.leaf ⟨((1555, 2684, 9512), (2180,
    -9485,
    2320), (9640, 1712,
    -2059)), 4, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0177 : BasePool := (.leaf ⟨((-1165, 5488, 8284), (1520,
    8341,
    -5312), (-9820, 640, -1805)),
    4, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0178 : BasePool := (.node gPool8p6_pool6_part_0176
    gPool8p6_pool6_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0179 : BasePool := (.node gPool8p6_pool6_part_0175
    gPool8p6_pool6_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0180 : BasePool := (.leaf ⟨((5075, -6776, 5332), (8120,
    1675,
    -5600), (2900, 7168,
    6349)), 4, 5, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0181 : BasePool := (.leaf ⟨((-3245, 3380, 8840), (9100,
    -1453,
    3896), (2600, 9304,
    -2603)), 4, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0182 : BasePool := (.node gPool8p6_pool6_part_0180
    gPool8p6_pool6_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0183 : BasePool := (.leaf ⟨((-4525, 1912, 8716), (8600,
    3541,
    3688), (-2380, 9160,
    -3245)), 4, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0184 : BasePool := (.leaf ⟨((9715, 2192, 956), (2320,
    -7669,
    -5992), (-580, 6040,
    -7955)), 4, 5, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0185 : BasePool := (.node gPool8p6_pool6_part_0183
    gPool8p6_pool6_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0186 : BasePool := (.node gPool8p6_pool6_part_0182
    gPool8p6_pool6_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0187 : BasePool := (.node gPool8p6_pool6_part_0179
    gPool8p6_pool6_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0188 : BasePool := (.node gPool8p6_pool6_part_0172
    gPool8p6_pool6_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0189 : BasePool := (.node gPool8p6_pool6_part_0157
    gPool8p6_pool6_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0190 : BasePool := (.leaf ⟨((-4205, -4060, 8120),
    (2660, -9107, -3176), (8680, 824, 4907)), 4, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0191 : BasePool := (.leaf ⟨((-8005, -5972, -596), (2660,
    -4421, 8572), (-5380, 6700, 5125)), 4, 5, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0192 : BasePool := (.node gPool8p6_pool6_part_0190
    gPool8p6_pool6_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0193 : BasePool := (.leaf ⟨((-7405, -6212, 2584),
    (-6460, 5491, -5312), (1880, -5600, -8075)), 4, 5, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0194 : BasePool := (.leaf ⟨((9715, 2372, -304),
    (-580, 3571, 9328), (2320, -9040, 3605)), 4, 5, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0195 : BasePool := (.node gPool8p6_pool6_part_0193
    gPool8p6_pool6_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0196 : BasePool := (.node gPool8p6_pool6_part_0192
    gPool8p6_pool6_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0197 : BasePool := (.leaf ⟨((-8555,
    -4960, 1520), (-4640, 8627, 2036), (-2320, 1036, -9677)), 4, 5, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0198 : BasePool := (.leaf ⟨((-245,
    -9544, -2992), (4280, 2605, -8660), (9040, -1492, 4019)), 4, 5, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0199 : BasePool := (.node gPool8p6_pool6_part_0197
    gPool8p6_pool6_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0200 : BasePool := (.leaf ⟨((4795, -2980, -8260), (8780,
    1477,
    4564), (-140, -9436, 3323)), 4, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0201 : BasePool := (.leaf ⟨((-8315, -2188, -5116), (5380,
    -5509, -6388), (-1420, -8060, 5755)), 4, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0202 : BasePool := (.node gPool8p6_pool6_part_0200
    gPool8p6_pool6_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0203 : BasePool := (.node gPool8p6_pool6_part_0199
    gPool8p6_pool6_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0204 : BasePool := (.node gPool8p6_pool6_part_0196
    gPool8p6_pool6_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0205 : BasePool := (.leaf ⟨((-9595, 196, -2828), (980,
    9595,
    -2660), (2660, -2828, -9221)), 4, 6,
    7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0206 : BasePool := (.leaf ⟨((8845, -1120, -4540), (4640,
    3307,
    8224), (580, -9376, 3443)), 4, 6, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0207 : BasePool := (.node gPool8p6_pool6_part_0205
    gPool8p6_pool6_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0208 : BasePool := (.leaf ⟨((-9605, -2740, -580), (-580,
    3973,
    -9164), (2740, -8764, -3973)), 4, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0209 : BasePool := (.leaf ⟨((-3205, 8620, 3940), (-580,
    3973,
    -9164), (-9460, -3164, -773)), 4, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0210 : BasePool := (.node gPool8p6_pool6_part_0208
    gPool8p6_pool6_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0211 : BasePool := (.node gPool8p6_pool6_part_0207
    gPool8p6_pool6_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0212 : BasePool := (.leaf ⟨((4165, -4156, -8092), (8780,
    4165,
    2380), (2380, -8092, 5381)), 4, 6,
    8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0213 : BasePool := (.leaf ⟨((8005, 2660, -5380), (1100,
    -9467,
    -3044), (-5900, 1844, -7867)), 4, 6, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0214 : BasePool := (.node gPool8p6_pool6_part_0212
    gPool8p6_pool6_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0215 : BasePool := (.leaf ⟨((8645, 2980, 4060), (-4940,
    6587,
    5684), (-980, -6916, 7163)), 4, 6, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0216 : BasePool := (.leaf ⟨((5645, -7952, 2236), (8240,
    5611,
    -848), (-580, 2320, 9715)), 4, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0217 : BasePool := (.node gPool8p6_pool6_part_0215
    gPool8p6_pool6_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0218 : BasePool := (.node gPool8p6_pool6_part_0214
    gPool8p6_pool6_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0219 : BasePool := (.node gPool8p6_pool6_part_0211
    gPool8p6_pool6_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0220 : BasePool := (.node gPool8p6_pool6_part_0204
    gPool8p6_pool6_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0221 : BasePool := (.leaf ⟨((8315, -5564, 52), (-3380,
    -5125,
    -7900), (4420, 6548,
    -6139)), 4, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0222 : BasePool := (.leaf ⟨((1235, -8492, -5144), (-4820,
    4019, -7792), (8680, 3440,
    -3595)), 4, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0223 : BasePool := (.node gPool8p6_pool6_part_0221
    gPool8p6_pool6_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0224 : BasePool := (.leaf ⟨((8075, 2584, -5312), (1880,
    7405,
    6460), (5600,
    -6212, 5491)), 4, 6, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0225 : BasePool := (.leaf ⟨((-2555, 6356, 7292), (6820,
    -4165,
    6020), (6860, 6508,
    -3269)), 4, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0226 : BasePool := (.node gPool8p6_pool6_part_0224
    gPool8p6_pool6_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0227 : BasePool := (.node gPool8p6_pool6_part_0223
    gPool8p6_pool6_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0228 : BasePool := (.leaf ⟨((-7955, 4220, -4360), (-5180,
    -8467, 1256),
    (-3160, 3256, 8917)), 4, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0229 : BasePool := (.leaf ⟨((-9205, -560, 3880), (-560,
    -9613,
    -2716), (3880,
    -2716, 8813)), 4, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0230 : BasePool := (.node gPool8p6_pool6_part_0228
    gPool8p6_pool6_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0231 : BasePool := (.leaf ⟨((6125, -5288, 5884), (5800,
    -2059,
    -7888),
    (5380, 8240, 1805)), 4, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0232 : BasePool := (.leaf ⟨((-1715, 6272, 7604), (4480,
    -6379,
    6272), (8780,
    4480, -1715)), 4, 6, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0233 : BasePool := (.node gPool8p6_pool6_part_0231
    gPool8p6_pool6_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0234 : BasePool := (.node gPool8p6_pool6_part_0230
    gPool8p6_pool6_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0235 : BasePool := (.node gPool8p6_pool6_part_0227
    gPool8p6_pool6_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0236 : BasePool := (.leaf ⟨((-9515, -2632, -1624), (280,
    4499, -8932), (3080, -8540, -4205)), 4, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0237 : BasePool := (.leaf ⟨((8845, -196, -4672), (580,
    9965,
    680), (4640, -872, 8821)), 4, 6, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0238 : BasePool := (.node gPool8p6_pool6_part_0236
    gPool8p6_pool6_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0239 : BasePool := (.leaf ⟨((4915, 428, -8704), (8620,
    1229,
    4928), (1280, -9920, 235)), 4, 6, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0240 : BasePool := (.leaf ⟨((1555, 2180, -9640), (8380,
    4883,
    2456),
    (5240, -8456, -1067)), 4, 6, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0241 : BasePool := (.node gPool8p6_pool6_part_0239
    gPool8p6_pool6_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0242 : BasePool := (.node gPool8p6_pool6_part_0238
    gPool8p6_pool6_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0243 : BasePool := (.leaf ⟨((-5845, -6296, 5128), (6520,
    -7405, -1660), (4840, 2372, 8429)), 4, 6, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0244 : BasePool := (.leaf ⟨((6003, 0, 8004), (0, -10005,
    0),
    (8004, 0, -6003)), 0, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0245 : BasePool := (.node gPool8p6_pool6_part_0243
    gPool8p6_pool6_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0246 : BasePool := (.leaf ⟨((-7337, 6670, -1334), (-1334,
    -3335, -9338),
    (-6670, -6670, 3335)), 1, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0247 : BasePool := (.leaf ⟨((-7337, 1334, -6670), (6670,
    3335,
    -6670), (1334,
    -9338, -3335)), 4, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0248 : BasePool := (.node gPool8p6_pool6_part_0246
    gPool8p6_pool6_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0249 : BasePool := (.node gPool8p6_pool6_part_0245
    gPool8p6_pool6_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0250 : BasePool := (.node gPool8p6_pool6_part_0242
    gPool8p6_pool6_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0251 : BasePool := (.node gPool8p6_pool6_part_0235
    gPool8p6_pool6_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0252 : BasePool := (.node gPool8p6_pool6_part_0220
    gPool8p6_pool6_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0253 : BasePool := (.node gPool8p6_pool6_part_0189
    gPool8p6_pool6_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0254 : BasePool := (.node gPool8p6_pool6_part_0126
    gPool8p6_pool6_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0255 : BasePool := (.leaf ⟨((-3795, 4140, 8280), (4140,
    -7245,
    5520), (8280, 5520, 1035)), 0, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0256 : BasePool := (.leaf ⟨((7245,
    -6900, 0), (-6900, -7245, 0), (0, 0, -10005)), 0, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0257 : BasePool := (.node gPool8p6_pool6_part_0255
    gPool8p6_pool6_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0258 : BasePool := (.leaf ⟨((-7337, 1334,
    6670), (6670, 3335, 6670), (-1334, 9338, -3335)), 3, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0259 : BasePool := (.leaf ⟨((-7245, 5520, 4140),
    (5520, 1035, 8280), (4140, 8280, -3795)), 0, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0260 : BasePool := (.node gPool8p6_pool6_part_0258
    gPool8p6_pool6_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0261 : BasePool := (.node gPool8p6_pool6_part_0257
    gPool8p6_pool6_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0262 : BasePool := (.leaf ⟨((-7245,
    -4140, 5520), (-4140, -3795, -8280), (5520, -8280, 1035)), 0, 0, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0263 : BasePool := (.leaf ⟨((10005, 0,
    0), (0, 9867, -1656), (0, 1656, 9867)), 0, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0264 : BasePool := (.node gPool8p6_pool6_part_0262
    gPool8p6_pool6_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0265 : BasePool := (.leaf ⟨((1035, 5520, -8280),
    (3312, 7659, 5520), (9384, -3312, -1035)), 0, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0266 : BasePool := (.leaf ⟨((3795, 8280, -4140), (-8280,
    5037, 2484), (4140, 2484, 8763)), 0, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0267 : BasePool := (.node gPool8p6_pool6_part_0265
    gPool8p6_pool6_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0268 : BasePool := (.node gPool8p6_pool6_part_0264
    gPool8p6_pool6_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0269 : BasePool := (.node gPool8p6_pool6_part_0261
    gPool8p6_pool6_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0270 : BasePool := (.leaf ⟨((8855, -3910,
    -2530), (4370, 8855, 1610), (1610, -2530, 9545)), 1, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0271 : BasePool := (.leaf ⟨((9545, 2530, -1610),
    (-1610, 8855, 4370), (2530, -3910, 8855)), 4, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0272 : BasePool := (.node gPool8p6_pool6_part_0270
    gPool8p6_pool6_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0273 : BasePool := (.leaf ⟨((1305, -2610,
    -9570), (-9570, -2871, -522), (-2610, 9222, -2871)), 0, 6, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0274 : BasePool := (.leaf ⟨((5655, -7830,
    -2610), (7830, 4089, 4698), (-2610, -4698, 8439)), 0, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0275 : BasePool := (.node gPool8p6_pool6_part_0273
    gPool8p6_pool6_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0276 : BasePool := (.node gPool8p6_pool6_part_0272
    gPool8p6_pool6_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0277 : BasePool := (.leaf ⟨((-7015, 230, 7130), (-6670,
    3335,
    -6670), (-2530, -9430, -2185)), 1, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0278 : BasePool := (.leaf ⟨((5655, -4698, 6786), (-7830,
    -5655, 2610), (2610, -6786, -6873)), 0, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0279 : BasePool := (.node gPool8p6_pool6_part_0277
    gPool8p6_pool6_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0280 : BasePool := (.leaf ⟨((-8439, -4698, -2610), (4698,
    -4089, -7830), (2610, -7830, 5655)), 0, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0281 : BasePool := (.leaf ⟨((7245, 6900, 0), (-4140, 4347,
    -8004), (-5520, 5796, 6003)), 0, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0282 : BasePool := (.node gPool8p6_pool6_part_0280
    gPool8p6_pool6_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0283 : BasePool := (.node gPool8p6_pool6_part_0279
    gPool8p6_pool6_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0284 : BasePool := (.node gPool8p6_pool6_part_0276
    gPool8p6_pool6_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0285 : BasePool := (.node gPool8p6_pool6_part_0269
    gPool8p6_pool6_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0286 : BasePool := (.leaf ⟨((1305, 6090, -7830), (7830,
    -5481,
    -2958), (-6090, -5742,
    -5481)), 0, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0287 : BasePool := (.leaf ⟨((-5481, 7830, 2958), (6090,
    1305,
    7830), (5742, 6090, -5481)),
    0, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0288 : BasePool := (.node gPool8p6_pool6_part_0286
    gPool8p6_pool6_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0289 : BasePool := (.leaf ⟨((-7015, -7130, 230), (2530,
    -2185,
    9430), (-6670, 6670, 3335)),
    3, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0290 : BasePool := (.leaf ⟨((-9657, -174, -2610), (2610,
    -1305, -9570), (-174, -9918, 1305)), 0, 4,
    15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0291 : BasePool := (.node gPool8p6_pool6_part_0289
    gPool8p6_pool6_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0292 : BasePool := (.node gPool8p6_pool6_part_0288
    gPool8p6_pool6_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0293 : BasePool := (.leaf ⟨((-8845, 4060, 2320), (-4060,
    -4205, -8120), (-2320, -8120,
    5365)), 4, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0294 : BasePool := (.leaf ⟨((1305, -9918, -174), (9570,
    1305,
    -2610), (2610, 174, 9657)), 0,
    5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0295 : BasePool := (.node gPool8p6_pool6_part_0293
    gPool8p6_pool6_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0296 : BasePool := (.leaf ⟨((5655, 4698, 6786), (7830,
    -5655,
    -2610), (2610, 6786, -6873)), 0,
    6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0297 : BasePool := (.leaf ⟨((5655, 2610, -7830), (-2610,
    -8439, -4698), (-7830, 4698, -4089)), 0, 6,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0298 : BasePool := (.node gPool8p6_pool6_part_0296
    gPool8p6_pool6_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0299 : BasePool := (.node gPool8p6_pool6_part_0295
    gPool8p6_pool6_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0300 : BasePool := (.node gPool8p6_pool6_part_0292
    gPool8p6_pool6_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0301 : BasePool := (.leaf ⟨((-5655, 2610, -7830), (-6786,
    -6873, 2610), (-4698,
    6786, 5655)), 0, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0302 : BasePool := (.leaf ⟨((-8845, -2320, -4060), (2320,
    5365, -8120), (4060, -8120,
    -4205)), 1, 0, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0303 : BasePool := (.node gPool8p6_pool6_part_0301
    gPool8p6_pool6_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0304 : BasePool := (.leaf ⟨((9715, -580, 2320), (-580,
    8845,
    4640), (-2320, -4640,
    8555)), 3, 0, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0305 : BasePool := (.leaf ⟨((9715, -2320, -580), (2320,
    8555,
    4640), (-580, -4640, 8845)),
    4, 0, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0306 : BasePool := (.node gPool8p6_pool6_part_0304
    gPool8p6_pool6_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0307 : BasePool := (.node gPool8p6_pool6_part_0303
    gPool8p6_pool6_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0308 : BasePool := (.leaf ⟨((5365, -2320, -8120), (2320,
    -8845, 4060), (-8120,
    -4060, -4205)), 3, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0309 : BasePool := (.leaf ⟨((-5481, -2958, 7830), (-5742,
    -5481, -6090), (6090,
    -7830, 1305)), 0, 1, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0310 : BasePool := (.node gPool8p6_pool6_part_0308
    gPool8p6_pool6_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0311 : BasePool := (.leaf ⟨((-8763, -4140, 2484), (-4140,
    3795, -8280),
    (2484, -8280, -5037)), 0, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0312 : BasePool := (.leaf ⟨((4089, -4698, 7830), (4698,
    8439,
    2610), (-7830,
    2610, 5655)), 0, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0313 : BasePool := (.node gPool8p6_pool6_part_0311
    gPool8p6_pool6_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0314 : BasePool := (.node gPool8p6_pool6_part_0310
    gPool8p6_pool6_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0315 : BasePool := (.node gPool8p6_pool6_part_0307
    gPool8p6_pool6_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0316 : BasePool := (.node gPool8p6_pool6_part_0300
    gPool8p6_pool6_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0317 : BasePool := (.node gPool8p6_pool6_part_0285
    gPool8p6_pool6_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0318 : BasePool := (.leaf ⟨((6873, -6786,
    2610), (2610, 5655, 7830), (-6786, -4698, 5655)), 0, 1, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0319 : BasePool := (.leaf ⟨((5075, -6380, -5800),
    (2900, -5075, 8120), (-8120, -5800, -725)), 3, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0320 : BasePool := (.node gPool8p6_pool6_part_0318
    gPool8p6_pool6_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0321 : BasePool := (.leaf ⟨((-6003, 0, 8004),
    (-5520, -7245, -4140), (5796, -6900, 4347)), 0, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0322 : BasePool := (.leaf ⟨((-6003, 8004, 0), (-5796,
    -4347, -6900), (-5520, -4140, 7245)), 0, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0323 : BasePool := (.node gPool8p6_pool6_part_0321
    gPool8p6_pool6_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0324 : BasePool := (.node gPool8p6_pool6_part_0320
    gPool8p6_pool6_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0325 : BasePool := (.leaf ⟨((-7659, 3312,
    5520), (5520, -1035, 8280), (3312, 9384, -1035)), 0, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0326 : BasePool := (.leaf ⟨((3335, -9430, 230),
    (-6670, -2185, 7130), (-6670, -2530, -7015)), 1, 0, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0327 : BasePool := (.node gPool8p6_pool6_part_0325
    gPool8p6_pool6_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0328 : BasePool := (.leaf ⟨((4025, 4370,
    -8050), (-7130, -4025, -5750), (-5750, 8050, 1495)), 1, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0329 : BasePool := (.leaf ⟨((-9545, 230,
    -2990), (-2990, -1495, 9430), (-230, 9890, 1495)), 3, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0330 : BasePool := (.node gPool8p6_pool6_part_0328
    gPool8p6_pool6_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0331 : BasePool := (.node gPool8p6_pool6_part_0327
    gPool8p6_pool6_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0332 : BasePool := (.node gPool8p6_pool6_part_0324
    gPool8p6_pool6_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0333 : BasePool := (.leaf ⟨((5075, 5800, -6380), (8120,
    -725,
    5800), (2900, -8120, -5075)), 4, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0334 : BasePool := (.leaf ⟨((4347, -8004, -4140), (5796,
    6003,
    -5520), (6900, 0, 7245)), 0, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0335 : BasePool := (.node gPool8p6_pool6_part_0333
    gPool8p6_pool6_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0336 : BasePool := (.leaf ⟨((4347, 6900, -5796), (-4140,
    7245,
    5520), (8004, 0, 6003)), 0, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0337 : BasePool := (.leaf ⟨((-5589,
    -552, -8280), (-8280, 1035, 5520), (552, 9936, -1035)), 0, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0338 : BasePool := (.node gPool8p6_pool6_part_0336
    gPool8p6_pool6_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0339 : BasePool := (.node gPool8p6_pool6_part_0335
    gPool8p6_pool6_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0340 : BasePool := (.leaf ⟨((8845, -1856, -4292), (-2320,
    -9715, -580), (-4060, 1508, -9019)), 1, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0341 : BasePool := (.leaf ⟨((8149, 5800, -232), (-232, 725,
    9976), (5800, -8120, 725)), 2, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0342 : BasePool := (.node gPool8p6_pool6_part_0340
    gPool8p6_pool6_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0343 : BasePool := (.leaf ⟨((-5075, 1624, 8468), (8120,
    4205,
    4060), (-2900, 8932, -3451)), 2, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0344 : BasePool := (.leaf ⟨((-6931, 4292, -5800), (-580,
    7685,
    6380), (7192, 4756, -5075)), 1, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0345 : BasePool := (.node gPool8p6_pool6_part_0343
    gPool8p6_pool6_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0346 : BasePool := (.node gPool8p6_pool6_part_0342
    gPool8p6_pool6_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0347 : BasePool := (.node gPool8p6_pool6_part_0339
    gPool8p6_pool6_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0348 : BasePool := (.node gPool8p6_pool6_part_0332
    gPool8p6_pool6_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0349 : BasePool := (.leaf ⟨((-7163, -5684, -4060), (-5684,
    1363, 8120), (-4060, 8120,
    -4205)), 2, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0350 : BasePool := (.leaf ⟨((-4147, 6380, 6496), (-7540,
    1595,
    -6380), (-5104, -7540,
    4147)), 2, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0351 : BasePool := (.node gPool8p6_pool6_part_0349
    gPool8p6_pool6_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0352 : BasePool := (.leaf ⟨((-9715, 1856, -1508), (2320,
    8845,
    -4060), (580, -4292,
    -9019)), 2, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0353 : BasePool := (.leaf ⟨((4025, -322, 9154), (-4370,
    -8855,
    1610), (8050, -4646,
    -3703)), 2, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0354 : BasePool := (.node gPool8p6_pool6_part_0352
    gPool8p6_pool6_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0355 : BasePool := (.node gPool8p6_pool6_part_0351
    gPool8p6_pool6_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0356 : BasePool := (.leaf ⟨((-3335, 5842, 7406), (6670,
    7015,
    -2530),
    (-6670, 4094, -6233)), 2, 5, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0357 : BasePool := (.leaf ⟨((8149, 232, 5800), (5800, -725,
    -8120), (232,
    9976, -725)), 1, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0358 : BasePool := (.node gPool8p6_pool6_part_0356
    gPool8p6_pool6_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0359 : BasePool := (.leaf ⟨((-5365, -2320, 8120), (-7888,
    -2059, -5800),
    (3016, -9512, -725)), 1, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0360 : BasePool := (.leaf ⟨((4205, -4060, -8120), (4060,
    -7163, 5684), (-8120,
    -5684, -1363)), 2, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0361 : BasePool := (.node gPool8p6_pool6_part_0359
    gPool8p6_pool6_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0362 : BasePool := (.node gPool8p6_pool6_part_0358
    gPool8p6_pool6_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0363 : BasePool := (.node gPool8p6_pool6_part_0355
    gPool8p6_pool6_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0364 : BasePool := (.leaf ⟨((-2745, 8910, -3630), (-3630,
    -4455, -8190), (-8910, -930, 4455)), 0, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0365 : BasePool := (.leaf ⟨((8441, -4738, 2530), (4462,
    8809,
    1610), (-2990, -230, 9545)), 2, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0366 : BasePool := (.node gPool8p6_pool6_part_0364
    gPool8p6_pool6_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0367 : BasePool := (.leaf ⟨((-6233, -6670, 4094), (7406,
    -3335, 5842), (-2530, 6670, 7015)), 4, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0368 : BasePool := (.leaf ⟨((-7015, -7130, -230), (3818,
    -4025,
    8326), (-6026, 5750, 5543)), 4, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0369 : BasePool := (.node gPool8p6_pool6_part_0367
    gPool8p6_pool6_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0370 : BasePool := (.node gPool8p6_pool6_part_0366
    gPool8p6_pool6_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0371 : BasePool := (.leaf ⟨((-6647, -2254, 7130),
    (-2990, 9545, 230), (-6854, -1978, -7015)), 4, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0372 : BasePool := (.leaf ⟨((5075, 2900, 8120), (8468,
    -3451, -4060), (1624, 8932, -4205)), 1, 1, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0373 : BasePool := (.node gPool8p6_pool6_part_0371
    gPool8p6_pool6_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0374 : BasePool := (.leaf ⟨((6931, 7192, 580), (5800,
    -5075, -6380), (-4292, 4756, -7685)), 1, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0375 : BasePool := (.leaf ⟨((7685, -5452, -3364), (-6380,
    -6989, -3248), (-580, 4640, -8845)), 1, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0376 : BasePool := (.node gPool8p6_pool6_part_0374
    gPool8p6_pool6_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0377 : BasePool := (.node gPool8p6_pool6_part_0373
    gPool8p6_pool6_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0378 : BasePool := (.node gPool8p6_pool6_part_0370
    gPool8p6_pool6_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0379 : BasePool := (.node gPool8p6_pool6_part_0363
    gPool8p6_pool6_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0380 : BasePool := (.node gPool8p6_pool6_part_0348
    gPool8p6_pool6_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0381 : BasePool := (.node gPool8p6_pool6_part_0317
    gPool8p6_pool6_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0382 : BasePool := (.leaf ⟨((7685, -580, -6380), (-3364,
    -8845, -3248), (-5452, 4640, -6989)), 2, 3, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0383 : BasePool := (.leaf ⟨((-5543, -6026, 5750), (230,
    -7015,
    -7130), (8326, -3818, 4025)), 2, 4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0384 : BasePool := (.node gPool8p6_pool6_part_0382
    gPool8p6_pool6_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0385 : BasePool := (.leaf ⟨((-9545, 2990, -230), (-2530,
    -8441, -4738), (-1610, -4462, 8809)), 3, 5, 0,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0386 : BasePool := (.leaf ⟨((4205, -8932, -1624), (4060,
    3451,
    -8468), (8120, 2900, 5075)), 1, 6, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0387 : BasePool := (.node gPool8p6_pool6_part_0385
    gPool8p6_pool6_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0388 : BasePool := (.node gPool8p6_pool6_part_0384
    gPool8p6_pool6_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0389 : BasePool := (.leaf ⟨((-8845, 3248, 3364), (-4640,
    -6989, -5452), (580, -6380, 7685)), 2, 5,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0390 : BasePool := (.leaf ⟨((7337, 3910, -5566), (-1334,
    8855,
    4462), (6670, -2530, 7015)), 3, 3, 0,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0391 : BasePool := (.node gPool8p6_pool6_part_0389
    gPool8p6_pool6_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0392 : BasePool := (.leaf ⟨((-5543, 230, -8326), (6026,
    7015,
    -3818), (5750, -7130, -4025)), 4, 3,
    0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0393 : BasePool := (.leaf ⟨((-8855, 4370, 1610), (4370,
    6601,
    6118), (1610, 6118, -7751)), 4, 5, 0,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0394 : BasePool := (.node gPool8p6_pool6_part_0392
    gPool8p6_pool6_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0395 : BasePool := (.node gPool8p6_pool6_part_0391
    gPool8p6_pool6_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0396 : BasePool := (.node gPool8p6_pool6_part_0388
    gPool8p6_pool6_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0397 : BasePool := (.leaf ⟨((7245, -4140, 5520), (1932,
    8901,
    4140), (-6624, -1932,
    7245)), 0, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0398 : BasePool := (.leaf ⟨((1421, -9628, 2320), (9860,
    1595,
    580), (-928, 2204, 9715)), 2,
    4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0399 : BasePool := (.node gPool8p6_pool6_part_0397
    gPool8p6_pool6_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0400 : BasePool := (.leaf ⟨((-9545, -1058, 2806), (2530,
    2185,
    9430), (-1610, 9706, -1817)),
    1, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0401 : BasePool := (.leaf ⟨((-8855, 322, -4646), (-4370,
    -4025, 8050), (-1610, 9154, 3703)), 1, 6,
    0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0402 : BasePool := (.node gPool8p6_pool6_part_0400
    gPool8p6_pool6_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0403 : BasePool := (.node gPool8p6_pool6_part_0399
    gPool8p6_pool6_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0404 : BasePool := (.leaf ⟨((-4025, 8326, 3818), (5750,
    5543,
    -6026), (-7130, -230,
    -7015)), 2, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0405 : BasePool := (.leaf ⟨((5365, -8120, 2320), (6728,
    5771,
    4640), (-5104, -928, 8555)),
    1, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0406 : BasePool := (.node gPool8p6_pool6_part_0404
    gPool8p6_pool6_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0407 : BasePool := (.leaf ⟨((-2059, 2320, 9512), (-7888,
    5365,
    -3016), (-5800, -8120,
    725)), 3, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0408 : BasePool := (.leaf ⟨((-3451, 4060, 8468), (-8932,
    -4205, -1624), (2900, -8120, 5075)),
    3, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0409 : BasePool := (.node gPool8p6_pool6_part_0407
    gPool8p6_pool6_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0410 : BasePool := (.node gPool8p6_pool6_part_0406
    gPool8p6_pool6_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0411 : BasePool := (.node gPool8p6_pool6_part_0403
    gPool8p6_pool6_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0412 : BasePool := (.node gPool8p6_pool6_part_0396
    gPool8p6_pool6_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0413 : BasePool := (.leaf ⟨((-8555, 4640, 2320), (-928,
    -5771,
    8120), (5104, 6728, 5365)), 3, 4, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0414 : BasePool := (.leaf ⟨((-5365, -8120, 2320), (3016,
    725,
    9512),
    (-7888, 5800, 2059)), 4, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0415 : BasePool := (.node gPool8p6_pool6_part_0413
    gPool8p6_pool6_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0416 : BasePool := (.leaf ⟨((-5655, 7290, 3870), (-7830,
    -3255,
    -5310), (-2610, -6030, 7545)), 0, 0, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0417 : BasePool := (.leaf ⟨((1305, -6090, -7830), (8730,
    4455,
    -2010), (4710, -6570, 5895)), 0, 0, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0418 : BasePool := (.node gPool8p6_pool6_part_0416
    gPool8p6_pool6_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0419 : BasePool := (.node gPool8p6_pool6_part_0415
    gPool8p6_pool6_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0420 : BasePool := (.leaf ⟨((-5911, -7498, 2990),
    (-598, -3289, -9430), (8050, -5750, 1495)), 1, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0421 : BasePool := (.leaf ⟨((7015, -5566, 4462),
    (-6670, -7337, 1334), (2530, -3910, -8855)), 3, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0422 : BasePool := (.node gPool8p6_pool6_part_0420
    gPool8p6_pool6_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0423 : BasePool := (.leaf ⟨((7015, -5842,
    4094), (-6670, -3335, 6670), (-2530, -7406, -6233)), 4, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0424 : BasePool := (.leaf ⟨((-8855, -2530,
    -3910), (-2530, -4439, 8602), (-3910, 8602, 3289)), 4, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0425 : BasePool := (.node gPool8p6_pool6_part_0423
    gPool8p6_pool6_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0426 : BasePool := (.node gPool8p6_pool6_part_0422
    gPool8p6_pool6_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0427 : BasePool := (.node gPool8p6_pool6_part_0419
    gPool8p6_pool6_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0428 : BasePool := (.leaf ⟨((8845, -2320, -4060), (-1856,
    -9715, 1508), (-4292, -580, -9019)), 4, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0429 : BasePool := (.leaf ⟨((6345, -630, 7710), (-2010,
    9495,
    2430), (-7470, -3090, 5895)), 0, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0430 : BasePool := (.node gPool8p6_pool6_part_0428
    gPool8p6_pool6_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0431 : BasePool := (.leaf ⟨((7305, 6390, 2430), (-6570,
    7545,
    -90), (-1890, -1530, 9705)), 0, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0432 : BasePool := (.leaf ⟨((-6345, -5130, -5790), (6090,
    1305, -7830), (4770, -8490, 2295)), 0, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0433 : BasePool := (.node gPool8p6_pool6_part_0431
    gPool8p6_pool6_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0434 : BasePool := (.node gPool8p6_pool6_part_0430
    gPool8p6_pool6_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0435 : BasePool := (.leaf ⟨((-8505, 3510, 3930), (-4470,
    -855,
    -8910), (-2790, -9330, 2295)), 0, 0, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0436 : BasePool := (.leaf ⟨((5655, -2610, -7830), (3870,
    -7545, 5310), (-7290, -6030, -3255)), 0, 0, 16,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0437 : BasePool := (.node gPool8p6_pool6_part_0435
    gPool8p6_pool6_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0438 : BasePool := (.leaf ⟨((7785, -6030, 1770), (3630,
    6615,
    6570), (-5130, -4470, 7335)), 0, 0,
    23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0439 : BasePool := (.leaf ⟨((-4025, -8326, 3818), (-5750,
    5543, 6026), (-7130, 230, -7015)), 4, 6, 0,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0440 : BasePool := (.node gPool8p6_pool6_part_0438
    gPool8p6_pool6_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0441 : BasePool := (.node gPool8p6_pool6_part_0437
    gPool8p6_pool6_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0442 : BasePool := (.node gPool8p6_pool6_part_0434
    gPool8p6_pool6_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0443 : BasePool := (.node gPool8p6_pool6_part_0427
    gPool8p6_pool6_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0444 : BasePool := (.node gPool8p6_pool6_part_0412
    gPool8p6_pool6_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0445 : BasePool := (.leaf ⟨((6061, 2552, -7540), (-5800,
    -5075,
    -6380), (-5452, 8236, -1595)), 4, 4, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0446 : BasePool := (.leaf ⟨((7545, 1530, -6390), (90, 9705,
    2430),
    (6570, -1890, 7305)), 0, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0447 : BasePool := (.node gPool8p6_pool6_part_0445
    gPool8p6_pool6_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0448 : BasePool := (.leaf ⟨((-8855, 1610, 4370), (1610,
    -7751,
    6118), (4370, 6118, 6601)), 4, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0449 : BasePool := (.leaf ⟨((-7065, -1470, -6930), (6930,
    -3465,
    -6330), (-1470, -9270, 3465)), 0, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0450 : BasePool := (.node gPool8p6_pool6_part_0448
    gPool8p6_pool6_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0451 : BasePool := (.node gPool8p6_pool6_part_0447
    gPool8p6_pool6_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0452 : BasePool := (.leaf ⟨((-2745, 8910, 3630),
    (-3630, -4455, 8190), (8910, 930, 4455)), 0, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0453 : BasePool := (.leaf ⟨((4455, -6570, -6090), (2010,
    -5895, 7830), (-8730, -4710, -1305)), 0, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0454 : BasePool := (.node gPool8p6_pool6_part_0452
    gPool8p6_pool6_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0455 : BasePool := (.leaf ⟨((-3465, 6330, 6930),
    (9270, 3465, 1470), (-1470, 6930, -7065)), 0, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0456 : BasePool := (.leaf ⟨((1305, -9570, 2610), (-990,
    -2745, -9570), (9870, 990, -1305)), 0, 0, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0457 : BasePool := (.node gPool8p6_pool6_part_0455
    gPool8p6_pool6_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0458 : BasePool := (.node gPool8p6_pool6_part_0454
    gPool8p6_pool6_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0459 : BasePool := (.node gPool8p6_pool6_part_0451
    gPool8p6_pool6_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0460 : BasePool := (.leaf ⟨((-4025,
    -5750, -7130), (1334, 7337, -6670), (9062, -3634, -2185)), 1, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0461 : BasePool := (.leaf ⟨((3277, 4640,
    -8236), (2320, -8845, -4060), (-9164, -580, -3973)), 4, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0462 : BasePool := (.node gPool8p6_pool6_part_0460
    gPool8p6_pool6_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0463 : BasePool := (.leaf ⟨((-7545,
    -5310, 3870), (6030, -3255, 7290), (-2610, 7830, 5655)), 0, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0464 : BasePool := (.leaf ⟨((1305, 9870,
    990), (-2610, 1305, -9570), (-9570, 990, 2745)), 0, 0, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0465 : BasePool := (.node gPool8p6_pool6_part_0463
    gPool8p6_pool6_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0466 : BasePool := (.node gPool8p6_pool6_part_0462
    gPool8p6_pool6_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0467 : BasePool := (.leaf ⟨((4455,
    -6570, 6090), (2010, -5895, -7830), (8730, 4710, -1305)), 0, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0468 : BasePool := (.leaf ⟨((5895, 2430,
    7710), (3090, -9495, 630), (7470, 2010, -6345)), 0, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0469 : BasePool := (.node gPool8p6_pool6_part_0467
    gPool8p6_pool6_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0470 : BasePool := (.leaf ⟨((-5415,
    -7470, 3870), (4770, 1065, 8730), (-6930, 6570, 2985)), 0, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0471 : BasePool := (.leaf ⟨((9495, 150,
    3150), (-1350, 9225, 3630), (-2850, -3870, 8775)), 0, 0, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0472 : BasePool := (.node gPool8p6_pool6_part_0470
    gPool8p6_pool6_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0473 : BasePool := (.node gPool8p6_pool6_part_0469
    gPool8p6_pool6_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0474 : BasePool := (.node gPool8p6_pool6_part_0466
    gPool8p6_pool6_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0475 : BasePool := (.node gPool8p6_pool6_part_0459
    gPool8p6_pool6_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0476 : BasePool := (.leaf ⟨((6345, -630, -7710), (-2010,
    9495,
    -2430), (7470, 3090, 5895)), 0, 0, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0477 : BasePool := (.leaf ⟨((855, 9810, 1770), (-9570,
    1305,
    -2610), (-2790, -1470, 9495)), 0, 0, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0478 : BasePool := (.node gPool8p6_pool6_part_0476
    gPool8p6_pool6_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0479 : BasePool := (.leaf ⟨((6989, -5452, 4640), (6380,
    7685,
    -580), (-3248, 3364, 8845)), 1, 4, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0480 : BasePool := (.leaf ⟨((-5625, -8250, -630), (-4950,
    2745, 8250), (-6630, 4950, -5625)), 0, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0481 : BasePool := (.node gPool8p6_pool6_part_0479
    gPool8p6_pool6_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0482 : BasePool := (.node gPool8p6_pool6_part_0478
    gPool8p6_pool6_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0483 : BasePool := (.leaf ⟨((-8505, -4470, 2790), (3510,
    -855,
    9330), (-3930, 8910, 2295)), 0, 0,
    2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0484 : BasePool := (.leaf ⟨((-8505, 450, 5250), (5250,
    1575,
    8370), (-450, 9870, -1575)), 0, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0485 : BasePool := (.node gPool8p6_pool6_part_0483
    gPool8p6_pool6_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0486 : BasePool := (.leaf ⟨((4455, -8730, 2010), (6090,
    1305,
    -7830), (6570, 4710, 5895)), 0, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0487 : BasePool := (.leaf ⟨((9225, -1350, -3630), (150,
    9495,
    -3150), (3870, 2850, 8775)), 0, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0488 : BasePool := (.node gPool8p6_pool6_part_0486
    gPool8p6_pool6_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0489 : BasePool := (.node gPool8p6_pool6_part_0485
    gPool8p6_pool6_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0490 : BasePool := (.node gPool8p6_pool6_part_0482
    gPool8p6_pool6_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0491 : BasePool := (.leaf ⟨((1305, 2610, 9570), (-9870,
    1305,
    990), (-990, -9570, 2745)), 0, 0, 19,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0492 : BasePool := (.leaf ⟨((-7575, -4050, -5130), (-4050,
    -3255, 8550), (-5130, 8550, 825)), 0, 0, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0493 : BasePool := (.node gPool8p6_pool6_part_0491
    gPool8p6_pool6_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0494 : BasePool := (.leaf ⟨((5655, 7470, -3510), (-2610,
    5655,
    7830), (7830, -3510, 5145)), 0, 0, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0495 : BasePool := (.leaf ⟨((4455, -8910, -930), (-3630,
    -2745, 8910), (-8190, -3630, -4455)), 0, 0, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0496 : BasePool := (.node gPool8p6_pool6_part_0494
    gPool8p6_pool6_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0497 : BasePool := (.node gPool8p6_pool6_part_0493
    gPool8p6_pool6_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0498 : BasePool := (.leaf ⟨((-9715, -2320, 580), (-2080,
    9395,
    2740), (-1180, 2540, -9605)), 2, 0,
    8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0499 : BasePool := (.leaf ⟨((5751, -7818, -2430), (-5118,
    -5751, 6390), (-6390, -2430, -7305)), 0, 4, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0500 : BasePool := (.node gPool8p6_pool6_part_0498
    gPool8p6_pool6_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0501 : BasePool := (.leaf ⟨((8505, 3510, 3930), (-4914,
    7977,
    3510), (-1902, -4914, 8505)), 0, 4, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0502 : BasePool := (.leaf ⟨((5655, -7830, -2610), (7290,
    3255,
    6030), (-3870, -5310, 7545)), 0, 0, 9,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0503 : BasePool := (.node gPool8p6_pool6_part_0501
    gPool8p6_pool6_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0504 : BasePool := (.node gPool8p6_pool6_part_0500
    gPool8p6_pool6_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0505 : BasePool := (.node gPool8p6_pool6_part_0497
    gPool8p6_pool6_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0506 : BasePool := (.node gPool8p6_pool6_part_0490
    gPool8p6_pool6_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0507 : BasePool := (.node gPool8p6_pool6_part_0475
    gPool8p6_pool6_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0508 : BasePool := (.node gPool8p6_pool6_part_0444
    gPool8p6_pool6_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0509 : BasePool := (.node gPool8p6_pool6_part_0381
    gPool8p6_pool6_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6_part_0510 : BasePool := (.node gPool8p6_pool6_part_0254
    gPool8p6_pool6_part_0509)

/-- Generated certificate root. -/
noncomputable def pool6 : BasePool := gPool8p6_pool6_part_0510

theorem pool6_ok : poolValid 23 29 dirs23 dirs29 pool6 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
