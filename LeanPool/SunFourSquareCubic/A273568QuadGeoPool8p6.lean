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
noncomputable abbrev gPool8p6_pool6Part0000 : BasePool := (.leaf ⟨((-5845, 5128, 6296), (4840,
    8429, -2372), (-6520, 1660, -7405)), 3, 6, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0001 : BasePool := (.leaf ⟨((1301, -32, -9920), (4640,
    8845,
    580), (8768, -4676, 1165)), 4, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0002 : BasePool := (.node gPool8p6_pool6Part0000
    gPool8p6_pool6Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0003 : BasePool := (.leaf ⟨((-6149, 7868, 620), (3380,
    1915,
    9220), (7132, 5876, -3835)), 4, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0004 : BasePool := (.leaf ⟨((6899, 7132, -1280), (1060,
    755,
    9920),
    (7168, -6976, -235)), 4, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0005 : BasePool := (.node gPool8p6_pool6Part0003
    gPool8p6_pool6Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0006 : BasePool := (.node gPool8p6_pool6Part0002
    gPool8p6_pool6Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0007 : BasePool := (.leaf ⟨((-6971, 7172, 260), (-3980,
    -4165, 8180), (5972, 5596, 5755)), 4, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0008 : BasePool := (.leaf ⟨((2171, -9572, -1940), (-9460,
    -2555,
    2020), (-2428, 1396, -9605)), 4, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0009 : BasePool := (.node gPool8p6_pool6Part0007
    gPool8p6_pool6Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0010 : BasePool := (.leaf ⟨((3947, -9104, -1280), (-6896,
    -3853, 6140), (-6080, -1540, -7795)), 4, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0011 : BasePool := (.leaf ⟨((-8173, -764, -5720), (2236,
    8723, -4360), (5320, -4840, -6955)), 4, 1, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0012 : BasePool := (.node gPool8p6_pool6Part0010
    gPool8p6_pool6Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0013 : BasePool := (.node gPool8p6_pool6Part0009
    gPool8p6_pool6Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0014 : BasePool := (.node gPool8p6_pool6Part0006
    gPool8p6_pool6Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0015 : BasePool := (.leaf ⟨((-3451,
    8932, -2900), (-2900, 1925, 9380), (8932, 4076, 1925)), 4, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0016 : BasePool := (.leaf ⟨((8813, -4616,
    1060), (-584, 1163, 9920), (-4700, -8800, 755)), 4, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0017 : BasePool := (.node gPool8p6_pool6Part0015
    gPool8p6_pool6Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0018 : BasePool := (.leaf ⟨((3955, -6160,
    -6820), (-8272, -5621, 280), (-4004, 5528, -7315)), 4, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0019 : BasePool := (.leaf ⟨((6955, -4360,
    5720), (-3752, 4589, 8060), (-6136, -7748, 1555)), 4, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0020 : BasePool := (.node gPool8p6_pool6Part0018
    gPool8p6_pool6Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0021 : BasePool := (.node gPool8p6_pool6Part0017
    gPool8p6_pool6Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0022 : BasePool := (.leaf ⟨((5971, 7028, -3880), (-4940,
    -595,
    -8680), (-6328, 7096, 3115)), 4, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0023 : BasePool := (.leaf ⟨((461, 2848, 9580), (-4640,
    8555,
    -2320), (-8852, -4336, 1715)), 4, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0024 : BasePool := (.node gPool8p6_pool6Part0022
    gPool8p6_pool6Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0025 : BasePool := (.leaf ⟨((9901, -232, -1420), (-1400,
    725,
    -9880), (332, 9976, 685)), 4, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0026 : BasePool := (.leaf ⟨((-9709, -2312, 700), (-1960,
    5845,
    -7880), (1412, -7784, -6125)), 4, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0027 : BasePool := (.node gPool8p6_pool6Part0025
    gPool8p6_pool6Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0028 : BasePool := (.node gPool8p6_pool6Part0024
    gPool8p6_pool6Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0029 : BasePool := (.node gPool8p6_pool6Part0021
    gPool8p6_pool6Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0030 : BasePool := (.node gPool8p6_pool6Part0014
    gPool8p6_pool6Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0031 : BasePool := (.leaf ⟨((-3835, 9220, -620), (-8492,
    -3781, -3700), (-3644, -892,
    9275)), 4, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0032 : BasePool := (.leaf ⟨((7301, 4468, -5180), (-6820,
    4165,
    -6020), (-532, 7924,
    6085)), 4, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0033 : BasePool := (.node gPool8p6_pool6Part0031
    gPool8p6_pool6Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0034 : BasePool := (.leaf ⟨((7157, -6824, -1520), (-1624,
    493,
    -9860), (6800, 7300,
    -755)), 4, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0035 : BasePool := (.leaf ⟨((-7237, 1684, 6700), (5884,
    6587,
    4700), (-3620, 7340,
    -5755)), 4, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0036 : BasePool := (.node gPool8p6_pool6Part0034
    gPool8p6_pool6Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0037 : BasePool := (.node gPool8p6_pool6Part0033
    gPool8p6_pool6Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0038 : BasePool := (.leaf ⟨((-5909, 1088, 8000), (8000,
    2125,
    5620),
    (-1088, 9716, -2125)), 4, 1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0039 : BasePool := (.leaf ⟨((109, 2012, 9800), (-3100,
    9325,
    -1880),
    (-9512, -3016, 725)), 4, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0040 : BasePool := (.node gPool8p6_pool6Part0038
    gPool8p6_pool6Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0041 : BasePool := (.leaf ⟨((-9365, 1280, -3280), (3392,
    781,
    -9380),
    (-944, -9892, -1165)), 4, 1, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0042 : BasePool := (.leaf ⟨((7979, -1928, -5720), (5800,
    5075,
    6380),
    (1672, -8404, 5165)), 4, 1, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0043 : BasePool := (.node gPool8p6_pool6Part0041
    gPool8p6_pool6Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0044 : BasePool := (.node gPool8p6_pool6Part0040
    gPool8p6_pool6Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0045 : BasePool := (.node gPool8p6_pool6Part0037
    gPool8p6_pool6Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0046 : BasePool := (.leaf ⟨((-7669, -2192, 6040),
    (-2320, 9715, 580), (-5992, -956, -7955)), 4, 1, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0047 : BasePool := (.leaf ⟨((-9395, 3440, 20), (3088,
    8459, -4360), (-1516, -4088, -9005)), 4, 1, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0048 : BasePool := (.node gPool8p6_pool6Part0046
    gPool8p6_pool6Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0049 : BasePool := (.leaf ⟨((-7379, 620, 6728),
    (-5228, -6835, -5104), (4280, -7280, 5365)), 4, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0050 : BasePool := (.leaf ⟨((-6989, 4640, -5452),
    (-2048, 6005, 7736), (6860, 6520, -3245)), 4, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0051 : BasePool := (.node gPool8p6_pool6Part0049
    gPool8p6_pool6Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0052 : BasePool := (.node gPool8p6_pool6Part0048
    gPool8p6_pool6Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0053 : BasePool := (.leaf ⟨((-8749,
    4360, -2132), (-568, 3445, 9376), (4820, 8320, -2765)), 4, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0054 : BasePool := (.leaf ⟨((-9589, -1280,
    -2552), (2848, -4915, -8236), (-200, -8620, 5075)), 4, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0055 : BasePool := (.node gPool8p6_pool6Part0053
    gPool8p6_pool6Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0056 : BasePool := (.leaf ⟨((-7819,
    -5240, -3392), (4792, -1555, -8644), (4000, -8380, 3725)), 4, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0057 : BasePool := (.leaf ⟨((5845,
    -6520, -4840), (6296, 7405, -2372), (5128, -1660, 8429)), 4, 2, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0058 : BasePool := (.node gPool8p6_pool6Part0056
    gPool8p6_pool6Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0059 : BasePool := (.node gPool8p6_pool6Part0055
    gPool8p6_pool6Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0060 : BasePool := (.node gPool8p6_pool6Part0052
    gPool8p6_pool6Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0061 : BasePool := (.node gPool8p6_pool6Part0045
    gPool8p6_pool6Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0062 : BasePool := (.node gPool8p6_pool6Part0030
    gPool8p6_pool6Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0063 : BasePool := (.leaf ⟨((-2933, 3080, 9056), (-8120,
    4205,
    -4060), (-5056, -8540,
    1267)), 4, 2, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0064 : BasePool := (.leaf ⟨((5771, -8120, 928), (8072,
    5485,
    -2204), (1280, 2020, 9715)),
    4, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0065 : BasePool := (.node gPool8p6_pool6Part0063
    gPool8p6_pool6Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0066 : BasePool := (.leaf ⟨((-8819, 2180, -4192), (-892,
    -9485, -3056), (-4640, -2320,
    8555)), 4, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0067 : BasePool := (.leaf ⟨((5771, -8120, 928), (1672,
    2285,
    9596), (-8000, -5380, 2675)),
    4, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0068 : BasePool := (.node gPool8p6_pool6Part0066
    gPool8p6_pool6Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0069 : BasePool := (.node gPool8p6_pool6Part0065
    gPool8p6_pool6Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0070 : BasePool := (.leaf ⟨((7795, -5680, 2660), (2416,
    6635,
    7088), (-5788,
    -4880, 6541)), 4, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0071 : BasePool := (.leaf ⟨((2539, 3920, -8848), (8848,
    2765,
    3764), (3920, -8780,
    -2765)), 4, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0072 : BasePool := (.node gPool8p6_pool6Part0070
    gPool8p6_pool6Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0073 : BasePool := (.leaf ⟨((-1285, 9820, 1420), (-9716,
    -955,
    -2188), (-2012,
    -1660, 9659)), 4, 2, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0074 : BasePool := (.leaf ⟨((-3451, -2900, 8932), (-3332,
    9275, 1724), (-8780,
    -2380, -4165)), 4, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0075 : BasePool := (.node gPool8p6_pool6Part0073
    gPool8p6_pool6Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0076 : BasePool := (.node gPool8p6_pool6Part0072
    gPool8p6_pool6Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0077 : BasePool := (.node gPool8p6_pool6Part0069
    gPool8p6_pool6Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0078 : BasePool := (.leaf ⟨((-8891, 20, -4588), (4388,
    -2885, -8516), (-1340, -9580, 2555)), 4, 2, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0079 : BasePool := (.leaf ⟨((5621, -3560, -7472), (7528,
    -1555, 6404), (-3440, -9220, 1805)), 4, 2, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0080 : BasePool := (.node gPool8p6_pool6Part0078
    gPool8p6_pool6Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0081 : BasePool := (.leaf ⟨((5755, -7780, 2540),
    (8044, 4805, -3508), (1508, 4060, 9019)), 4, 2, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0082 : BasePool := (.leaf ⟨((-9083, -4180, 356), (2660,
    -6395, -7220), (3244, -6460, 6917)), 4, 2, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0083 : BasePool := (.node gPool8p6_pool6Part0081
    gPool8p6_pool6Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0084 : BasePool := (.node gPool8p6_pool6Part0080
    gPool8p6_pool6Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0085 : BasePool := (.leaf ⟨((-7493, -1180,
    6524), (2540, -9605, 1180), (6124, 2540, 7493)), 4, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0086 : BasePool := (.leaf ⟨((8341, 1520, 5312),
    (5488, -1165, -8284), (-640, 9820, -1805)), 4, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0087 : BasePool := (.node gPool8p6_pool6Part0085
    gPool8p6_pool6Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0088 : BasePool := (.leaf ⟨((-251, 4220, 9068),
    (-9932, 965, -724), (-1180, -9020, 4165)), 4, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0089 : BasePool := (.leaf ⟨((8635, 2780, 4220), (-4364,
    8315, 3452), (-2548, -4820, 8389)), 4, 3, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0090 : BasePool := (.node gPool8p6_pool6Part0088
    gPool8p6_pool6Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0091 : BasePool := (.node gPool8p6_pool6Part0087
    gPool8p6_pool6Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0092 : BasePool := (.node gPool8p6_pool6Part0084
    gPool8p6_pool6Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0093 : BasePool := (.node gPool8p6_pool6Part0077
    gPool8p6_pool6Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0094 : BasePool := (.leaf ⟨((-8645, 2180, -4540), (-5036,
    -3835, 7748), (-52, 8980, 4411)), 4, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0095 : BasePool := (.leaf ⟨((-3149, 1760, 9332), (832,
    9845,
    -1576), (-9460, 280, -3245)), 4, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0096 : BasePool := (.node gPool8p6_pool6Part0094
    gPool8p6_pool6Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0097 : BasePool := (.leaf ⟨((-6061, -440, 7948), (2552,
    9355,
    2464), (-7540, 3520, -5555)), 4, 3, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0098 : BasePool := (.leaf ⟨((6523, -7540, 836), (580, 1595,
    9860), (-7564, -6380, 1477)), 4, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0099 : BasePool := (.node gPool8p6_pool6Part0097
    gPool8p6_pool6Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0100 : BasePool := (.node gPool8p6_pool6Part0096
    gPool8p6_pool6Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0101 : BasePool := (.leaf ⟨((4165, 6020, -6820), (7924,
    -6085,
    -532), (-4468, -5180, -7301)), 4, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0102 : BasePool := (.leaf ⟨((8429, 1660, 5128), (-2372,
    -7405,
    6296), (4840, -6520, -5845)), 4, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0103 : BasePool := (.node gPool8p6_pool6Part0101
    gPool8p6_pool6Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0104 : BasePool := (.leaf ⟨((-6931, 4540, 5608), (-4292,
    -8845, 1856), (5800, -1120, 8075)), 4, 3, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0105 : BasePool := (.leaf ⟨((-8635, 5020, 580), (-4756,
    -7685,
    -4292), (-1708, -3980, 9019)), 4, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0106 : BasePool := (.node gPool8p6_pool6Part0104
    gPool8p6_pool6Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0107 : BasePool := (.node gPool8p6_pool6Part0103
    gPool8p6_pool6Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0108 : BasePool := (.node gPool8p6_pool6Part0100
    gPool8p6_pool6Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0109 : BasePool := (.leaf ⟨((7301, -4940, 4732), (4732,
    8645,
    1724), (-4940, 980, 8645)), 4,
    3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0110 : BasePool := (.leaf ⟨((-9787, 1420, 1516), (2020,
    4805,
    8540), (484, 8660, -4987)), 4, 3, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0111 : BasePool := (.node gPool8p6_pool6Part0109
    gPool8p6_pool6Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0112 : BasePool := (.leaf ⟨((-5741, 7580, -3112), (4388,
    -365,
    -8984), (-6920, -6520, -3115)), 4, 3,
    13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0113 : BasePool := (.leaf ⟨((4309, -6040, -6712), (-2488,
    6355, -7316), (8680, 4820, 1235)), 4, 3, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0114 : BasePool := (.node gPool8p6_pool6Part0112
    gPool8p6_pool6Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0115 : BasePool := (.node gPool8p6_pool6Part0111
    gPool8p6_pool6Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0116 : BasePool := (.leaf ⟨((5893, -7300, 3476), (2540,
    5755,
    7780), (-7676, -3700, 5243)),
    4, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0117 : BasePool := (.leaf ⟨((-8725, -4880, 400), (3664,
    -5965,
    7148), (-3248, 6380, 6989)), 4, 3,
    14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0118 : BasePool := (.node gPool8p6_pool6Part0116
    gPool8p6_pool6Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0119 : BasePool := (.leaf ⟨((6805, -3280, 6560), (7216,
    4595,
    -5188), (-1312, 8260, 5491)), 4,
    3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0120 : BasePool := (.leaf ⟨((-6139, 4420, -6548), (52,
    8315,
    5564), (7900, 3380, -5125)), 4, 3, 19,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0121 : BasePool := (.node gPool8p6_pool6Part0119
    gPool8p6_pool6Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0122 : BasePool := (.node gPool8p6_pool6Part0118
    gPool8p6_pool6Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0123 : BasePool := (.node gPool8p6_pool6Part0115
    gPool8p6_pool6Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0124 : BasePool := (.node gPool8p6_pool6Part0108
    gPool8p6_pool6Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0125 : BasePool := (.node gPool8p6_pool6Part0093
    gPool8p6_pool6Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0126 : BasePool := (.node gPool8p6_pool6Part0062
    gPool8p6_pool6Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0127 : BasePool := (.leaf ⟨((-9197, 3896, -580), (3704,
    8053, -4640), (-1340, -4480, -8845)), 4, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0128 : BasePool := (.leaf ⟨((5771, -4928, 6520), (-4640,
    4595,
    7580), (-6728, -7396, 365)), 4, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0129 : BasePool := (.node gPool8p6_pool6Part0127
    gPool8p6_pool6Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0130 : BasePool := (.leaf ⟨((-9715, -1280, 2020), (928,
    5771,
    8120), (-2204, 8072, -5485)), 4, 4, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0131 : BasePool := (.leaf ⟨((9677, -2036, -1520), (-1036,
    -8627,
    4960), (-2320, -4640, -8555)), 4, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0132 : BasePool := (.node gPool8p6_pool6Part0130
    gPool8p6_pool6Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0133 : BasePool := (.node gPool8p6_pool6Part0129
    gPool8p6_pool6Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0134 : BasePool := (.leaf ⟨((7829, 928, 6160),
    (2080, -9715, -1180), (5872, 2204, -7795)), 4, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0135 : BasePool := (.leaf ⟨((9779, -1172, -1760),
    (-1900, -8525, -4880), (-928, 5104, -8555)), 4, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0136 : BasePool := (.node gPool8p6_pool6Part0134
    gPool8p6_pool6Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0137 : BasePool := (.leaf ⟨((5125, -1900,
    -8380), (-4292, -9019, -580), (-7444, 3892, -5435)), 4, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0138 : BasePool := (.leaf ⟨((-3269, 7292,
    6020), (6860, -2555, 6820), (6508, 6356, -4165)), 4, 4, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0139 : BasePool := (.node gPool8p6_pool6Part0137
    gPool8p6_pool6Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0140 : BasePool := (.node gPool8p6_pool6Part0136
    gPool8p6_pool6Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0141 : BasePool := (.node gPool8p6_pool6Part0133
    gPool8p6_pool6Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0142 : BasePool := (.leaf ⟨((-1915, 9820, -20), (2828, 571,
    9580), (9404, 1828, -2885)), 4, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0143 : BasePool := (.leaf ⟨((7301,
    4732, -4940), (4940, -8645, -980), (-4732, -1724, -8645)), 4, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0144 : BasePool := (.node gPool8p6_pool6Part0142
    gPool8p6_pool6Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0145 : BasePool := (.leaf ⟨((-9787, 1516, 1420), (-484,
    4987,
    -8660), (-2020, -8540, -4805)), 4, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0146 : BasePool := (.leaf ⟨((7675, -3100, -5620), (-2068,
    7099, -6740), (6076, 6332, 4805)), 4, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0147 : BasePool := (.node gPool8p6_pool6Part0145
    gPool8p6_pool6Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0148 : BasePool := (.node gPool8p6_pool6Part0144
    gPool8p6_pool6Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0149 : BasePool := (.leaf ⟨((2771, -9428, -1880), (2540,
    2605,
    -9320), (9272, 2104, 3115)), 4, 4, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0150 : BasePool := (.leaf ⟨((2677, -8536, -4480), (-7064,
    1427, -6940), (6560, 5020, -5645)), 4, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0151 : BasePool := (.node gPool8p6_pool6Part0149
    gPool8p6_pool6Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0152 : BasePool := (.leaf ⟨((-493, 7624, 6460), (-1624,
    -6443,
    7480), (9860, -680, 1555)), 4, 4, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0153 : BasePool := (.leaf ⟨((-517, 6556, 7540), (-1844,
    -7483,
    6380), (9820, -1060, 1595)), 4, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0154 : BasePool := (.node gPool8p6_pool6Part0152
    gPool8p6_pool6Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0155 : BasePool := (.node gPool8p6_pool6Part0151
    gPool8p6_pool6Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0156 : BasePool := (.node gPool8p6_pool6Part0148
    gPool8p6_pool6Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0157 : BasePool := (.node gPool8p6_pool6Part0141
    gPool8p6_pool6Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0158 : BasePool := (.leaf ⟨((245, 6640, 7480), (-2608,
    -7181,
    6460), (9656, -2108,
    1555)), 4, 4, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0159 : BasePool := (.leaf ⟨((8389, 5348, -1060), (20, 1915,
    9820), (5452, -8236, 1595)),
    4, 4, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0160 : BasePool := (.node gPool8p6_pool6Part0158
    gPool8p6_pool6Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0161 : BasePool := (.leaf ⟨((6203, -6404, 4540), (6196,
    7547,
    2180), (-4820, 1460, 8645)),
    4, 4, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0162 : BasePool := (.leaf ⟨((3307, -9376, -1120), (8224,
    3443,
    -4540), (4640, 580, 8845)), 4, 4,
    24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0163 : BasePool := (.node gPool8p6_pool6Part0161
    gPool8p6_pool6Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0164 : BasePool := (.node gPool8p6_pool6Part0160
    gPool8p6_pool6Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0165 : BasePool := (.leaf ⟨((4997, 4204, -7580), (4796,
    5947,
    6460), (7220, -6860,
    955)), 4, 4, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0166 : BasePool := (.leaf ⟨((-3725, 8228, 4304), (-7900,
    -371,
    -6128), (-4880, -5680,
    6635)), 4, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0167 : BasePool := (.node gPool8p6_pool6Part0165
    gPool8p6_pool6Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0168 : BasePool := (.leaf ⟨((-3205, 9460, 580), (-3940,
    -773,
    -9164), (-8620, -3164,
    3973)), 4, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0169 : BasePool := (.leaf ⟨((205, -9940, -1120), (9940, 77,
    1136), (-1120, -1136, 9877)), 4,
    5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0170 : BasePool := (.node gPool8p6_pool6Part0168
    gPool8p6_pool6Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0171 : BasePool := (.node gPool8p6_pool6Part0167
    gPool8p6_pool6Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0172 : BasePool := (.node gPool8p6_pool6Part0164
    gPool8p6_pool6Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0173 : BasePool := (.leaf ⟨((6035, -4316, 6712), (-2020,
    7315,
    6520), (-7720,
    -5288, 3541)), 4, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0174 : BasePool := (.leaf ⟨((2245, 3500, -9100), (9380,
    -3323,
    1036), (-2660, -8764,
    -4027)), 4, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0175 : BasePool := (.node gPool8p6_pool6Part0173
    gPool8p6_pool6Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0176 : BasePool := (.leaf ⟨((1555, 2684, 9512), (2180,
    -9485,
    2320), (9640, 1712,
    -2059)), 4, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0177 : BasePool := (.leaf ⟨((-1165, 5488, 8284), (1520,
    8341,
    -5312), (-9820, 640, -1805)),
    4, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0178 : BasePool := (.node gPool8p6_pool6Part0176
    gPool8p6_pool6Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0179 : BasePool := (.node gPool8p6_pool6Part0175
    gPool8p6_pool6Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0180 : BasePool := (.leaf ⟨((5075, -6776, 5332), (8120,
    1675,
    -5600), (2900, 7168,
    6349)), 4, 5, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0181 : BasePool := (.leaf ⟨((-3245, 3380, 8840), (9100,
    -1453,
    3896), (2600, 9304,
    -2603)), 4, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0182 : BasePool := (.node gPool8p6_pool6Part0180
    gPool8p6_pool6Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0183 : BasePool := (.leaf ⟨((-4525, 1912, 8716), (8600,
    3541,
    3688), (-2380, 9160,
    -3245)), 4, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0184 : BasePool := (.leaf ⟨((9715, 2192, 956), (2320,
    -7669,
    -5992), (-580, 6040,
    -7955)), 4, 5, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0185 : BasePool := (.node gPool8p6_pool6Part0183
    gPool8p6_pool6Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0186 : BasePool := (.node gPool8p6_pool6Part0182
    gPool8p6_pool6Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0187 : BasePool := (.node gPool8p6_pool6Part0179
    gPool8p6_pool6Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0188 : BasePool := (.node gPool8p6_pool6Part0172
    gPool8p6_pool6Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0189 : BasePool := (.node gPool8p6_pool6Part0157
    gPool8p6_pool6Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0190 : BasePool := (.leaf ⟨((-4205, -4060, 8120),
    (2660, -9107, -3176), (8680, 824, 4907)), 4, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0191 : BasePool := (.leaf ⟨((-8005, -5972, -596), (2660,
    -4421, 8572), (-5380, 6700, 5125)), 4, 5, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0192 : BasePool := (.node gPool8p6_pool6Part0190
    gPool8p6_pool6Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0193 : BasePool := (.leaf ⟨((-7405, -6212, 2584),
    (-6460, 5491, -5312), (1880, -5600, -8075)), 4, 5, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0194 : BasePool := (.leaf ⟨((9715, 2372, -304),
    (-580, 3571, 9328), (2320, -9040, 3605)), 4, 5, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0195 : BasePool := (.node gPool8p6_pool6Part0193
    gPool8p6_pool6Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0196 : BasePool := (.node gPool8p6_pool6Part0192
    gPool8p6_pool6Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0197 : BasePool := (.leaf ⟨((-8555,
    -4960, 1520), (-4640, 8627, 2036), (-2320, 1036, -9677)), 4, 5, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0198 : BasePool := (.leaf ⟨((-245,
    -9544, -2992), (4280, 2605, -8660), (9040, -1492, 4019)), 4, 5, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0199 : BasePool := (.node gPool8p6_pool6Part0197
    gPool8p6_pool6Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0200 : BasePool := (.leaf ⟨((4795, -2980, -8260), (8780,
    1477,
    4564), (-140, -9436, 3323)), 4, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0201 : BasePool := (.leaf ⟨((-8315, -2188, -5116), (5380,
    -5509, -6388), (-1420, -8060, 5755)), 4, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0202 : BasePool := (.node gPool8p6_pool6Part0200
    gPool8p6_pool6Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0203 : BasePool := (.node gPool8p6_pool6Part0199
    gPool8p6_pool6Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0204 : BasePool := (.node gPool8p6_pool6Part0196
    gPool8p6_pool6Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0205 : BasePool := (.leaf ⟨((-9595, 196, -2828), (980,
    9595,
    -2660), (2660, -2828, -9221)), 4, 6,
    7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0206 : BasePool := (.leaf ⟨((8845, -1120, -4540), (4640,
    3307,
    8224), (580, -9376, 3443)), 4, 6, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0207 : BasePool := (.node gPool8p6_pool6Part0205
    gPool8p6_pool6Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0208 : BasePool := (.leaf ⟨((-9605, -2740, -580), (-580,
    3973,
    -9164), (2740, -8764, -3973)), 4, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0209 : BasePool := (.leaf ⟨((-3205, 8620, 3940), (-580,
    3973,
    -9164), (-9460, -3164, -773)), 4, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0210 : BasePool := (.node gPool8p6_pool6Part0208
    gPool8p6_pool6Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0211 : BasePool := (.node gPool8p6_pool6Part0207
    gPool8p6_pool6Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0212 : BasePool := (.leaf ⟨((4165, -4156, -8092), (8780,
    4165,
    2380), (2380, -8092, 5381)), 4, 6,
    8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0213 : BasePool := (.leaf ⟨((8005, 2660, -5380), (1100,
    -9467,
    -3044), (-5900, 1844, -7867)), 4, 6, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0214 : BasePool := (.node gPool8p6_pool6Part0212
    gPool8p6_pool6Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0215 : BasePool := (.leaf ⟨((8645, 2980, 4060), (-4940,
    6587,
    5684), (-980, -6916, 7163)), 4, 6, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0216 : BasePool := (.leaf ⟨((5645, -7952, 2236), (8240,
    5611,
    -848), (-580, 2320, 9715)), 4, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0217 : BasePool := (.node gPool8p6_pool6Part0215
    gPool8p6_pool6Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0218 : BasePool := (.node gPool8p6_pool6Part0214
    gPool8p6_pool6Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0219 : BasePool := (.node gPool8p6_pool6Part0211
    gPool8p6_pool6Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0220 : BasePool := (.node gPool8p6_pool6Part0204
    gPool8p6_pool6Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0221 : BasePool := (.leaf ⟨((8315, -5564, 52), (-3380,
    -5125,
    -7900), (4420, 6548,
    -6139)), 4, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0222 : BasePool := (.leaf ⟨((1235, -8492, -5144), (-4820,
    4019, -7792), (8680, 3440,
    -3595)), 4, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0223 : BasePool := (.node gPool8p6_pool6Part0221
    gPool8p6_pool6Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0224 : BasePool := (.leaf ⟨((8075, 2584, -5312), (1880,
    7405,
    6460), (5600,
    -6212, 5491)), 4, 6, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0225 : BasePool := (.leaf ⟨((-2555, 6356, 7292), (6820,
    -4165,
    6020), (6860, 6508,
    -3269)), 4, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0226 : BasePool := (.node gPool8p6_pool6Part0224
    gPool8p6_pool6Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0227 : BasePool := (.node gPool8p6_pool6Part0223
    gPool8p6_pool6Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0228 : BasePool := (.leaf ⟨((-7955, 4220, -4360), (-5180,
    -8467, 1256),
    (-3160, 3256, 8917)), 4, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0229 : BasePool := (.leaf ⟨((-9205, -560, 3880), (-560,
    -9613,
    -2716), (3880,
    -2716, 8813)), 4, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0230 : BasePool := (.node gPool8p6_pool6Part0228
    gPool8p6_pool6Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0231 : BasePool := (.leaf ⟨((6125, -5288, 5884), (5800,
    -2059,
    -7888),
    (5380, 8240, 1805)), 4, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0232 : BasePool := (.leaf ⟨((-1715, 6272, 7604), (4480,
    -6379,
    6272), (8780,
    4480, -1715)), 4, 6, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0233 : BasePool := (.node gPool8p6_pool6Part0231
    gPool8p6_pool6Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0234 : BasePool := (.node gPool8p6_pool6Part0230
    gPool8p6_pool6Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0235 : BasePool := (.node gPool8p6_pool6Part0227
    gPool8p6_pool6Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0236 : BasePool := (.leaf ⟨((-9515, -2632, -1624), (280,
    4499, -8932), (3080, -8540, -4205)), 4, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0237 : BasePool := (.leaf ⟨((8845, -196, -4672), (580,
    9965,
    680), (4640, -872, 8821)), 4, 6, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0238 : BasePool := (.node gPool8p6_pool6Part0236
    gPool8p6_pool6Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0239 : BasePool := (.leaf ⟨((4915, 428, -8704), (8620,
    1229,
    4928), (1280, -9920, 235)), 4, 6, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0240 : BasePool := (.leaf ⟨((1555, 2180, -9640), (8380,
    4883,
    2456),
    (5240, -8456, -1067)), 4, 6, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0241 : BasePool := (.node gPool8p6_pool6Part0239
    gPool8p6_pool6Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0242 : BasePool := (.node gPool8p6_pool6Part0238
    gPool8p6_pool6Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0243 : BasePool := (.leaf ⟨((-5845, -6296, 5128), (6520,
    -7405, -1660), (4840, 2372, 8429)), 4, 6, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0244 : BasePool := (.leaf ⟨((6003, 0, 8004), (0, -10005,
    0),
    (8004, 0, -6003)), 0, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0245 : BasePool := (.node gPool8p6_pool6Part0243
    gPool8p6_pool6Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0246 : BasePool := (.leaf ⟨((-7337, 6670, -1334), (-1334,
    -3335, -9338),
    (-6670, -6670, 3335)), 1, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0247 : BasePool := (.leaf ⟨((-7337, 1334, -6670), (6670,
    3335,
    -6670), (1334,
    -9338, -3335)), 4, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0248 : BasePool := (.node gPool8p6_pool6Part0246
    gPool8p6_pool6Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0249 : BasePool := (.node gPool8p6_pool6Part0245
    gPool8p6_pool6Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0250 : BasePool := (.node gPool8p6_pool6Part0242
    gPool8p6_pool6Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0251 : BasePool := (.node gPool8p6_pool6Part0235
    gPool8p6_pool6Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0252 : BasePool := (.node gPool8p6_pool6Part0220
    gPool8p6_pool6Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0253 : BasePool := (.node gPool8p6_pool6Part0189
    gPool8p6_pool6Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0254 : BasePool := (.node gPool8p6_pool6Part0126
    gPool8p6_pool6Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0255 : BasePool := (.leaf ⟨((-3795, 4140, 8280), (4140,
    -7245,
    5520), (8280, 5520, 1035)), 0, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0256 : BasePool := (.leaf ⟨((7245,
    -6900, 0), (-6900, -7245, 0), (0, 0, -10005)), 0, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0257 : BasePool := (.node gPool8p6_pool6Part0255
    gPool8p6_pool6Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0258 : BasePool := (.leaf ⟨((-7337, 1334,
    6670), (6670, 3335, 6670), (-1334, 9338, -3335)), 3, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0259 : BasePool := (.leaf ⟨((-7245, 5520, 4140),
    (5520, 1035, 8280), (4140, 8280, -3795)), 0, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0260 : BasePool := (.node gPool8p6_pool6Part0258
    gPool8p6_pool6Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0261 : BasePool := (.node gPool8p6_pool6Part0257
    gPool8p6_pool6Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0262 : BasePool := (.leaf ⟨((-7245,
    -4140, 5520), (-4140, -3795, -8280), (5520, -8280, 1035)), 0, 0, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0263 : BasePool := (.leaf ⟨((10005, 0,
    0), (0, 9867, -1656), (0, 1656, 9867)), 0, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0264 : BasePool := (.node gPool8p6_pool6Part0262
    gPool8p6_pool6Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0265 : BasePool := (.leaf ⟨((1035, 5520, -8280),
    (3312, 7659, 5520), (9384, -3312, -1035)), 0, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0266 : BasePool := (.leaf ⟨((3795, 8280, -4140), (-8280,
    5037, 2484), (4140, 2484, 8763)), 0, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0267 : BasePool := (.node gPool8p6_pool6Part0265
    gPool8p6_pool6Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0268 : BasePool := (.node gPool8p6_pool6Part0264
    gPool8p6_pool6Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0269 : BasePool := (.node gPool8p6_pool6Part0261
    gPool8p6_pool6Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0270 : BasePool := (.leaf ⟨((8855, -3910,
    -2530), (4370, 8855, 1610), (1610, -2530, 9545)), 1, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0271 : BasePool := (.leaf ⟨((9545, 2530, -1610),
    (-1610, 8855, 4370), (2530, -3910, 8855)), 4, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0272 : BasePool := (.node gPool8p6_pool6Part0270
    gPool8p6_pool6Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0273 : BasePool := (.leaf ⟨((1305, -2610,
    -9570), (-9570, -2871, -522), (-2610, 9222, -2871)), 0, 6, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0274 : BasePool := (.leaf ⟨((5655, -7830,
    -2610), (7830, 4089, 4698), (-2610, -4698, 8439)), 0, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0275 : BasePool := (.node gPool8p6_pool6Part0273
    gPool8p6_pool6Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0276 : BasePool := (.node gPool8p6_pool6Part0272
    gPool8p6_pool6Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0277 : BasePool := (.leaf ⟨((-7015, 230, 7130), (-6670,
    3335,
    -6670), (-2530, -9430, -2185)), 1, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0278 : BasePool := (.leaf ⟨((5655, -4698, 6786), (-7830,
    -5655, 2610), (2610, -6786, -6873)), 0, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0279 : BasePool := (.node gPool8p6_pool6Part0277
    gPool8p6_pool6Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0280 : BasePool := (.leaf ⟨((-8439, -4698, -2610), (4698,
    -4089, -7830), (2610, -7830, 5655)), 0, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0281 : BasePool := (.leaf ⟨((7245, 6900, 0), (-4140, 4347,
    -8004), (-5520, 5796, 6003)), 0, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0282 : BasePool := (.node gPool8p6_pool6Part0280
    gPool8p6_pool6Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0283 : BasePool := (.node gPool8p6_pool6Part0279
    gPool8p6_pool6Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0284 : BasePool := (.node gPool8p6_pool6Part0276
    gPool8p6_pool6Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0285 : BasePool := (.node gPool8p6_pool6Part0269
    gPool8p6_pool6Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0286 : BasePool := (.leaf ⟨((1305, 6090, -7830), (7830,
    -5481,
    -2958), (-6090, -5742,
    -5481)), 0, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0287 : BasePool := (.leaf ⟨((-5481, 7830, 2958), (6090,
    1305,
    7830), (5742, 6090, -5481)),
    0, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0288 : BasePool := (.node gPool8p6_pool6Part0286
    gPool8p6_pool6Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0289 : BasePool := (.leaf ⟨((-7015, -7130, 230), (2530,
    -2185,
    9430), (-6670, 6670, 3335)),
    3, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0290 : BasePool := (.leaf ⟨((-9657, -174, -2610), (2610,
    -1305, -9570), (-174, -9918, 1305)), 0, 4,
    15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0291 : BasePool := (.node gPool8p6_pool6Part0289
    gPool8p6_pool6Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0292 : BasePool := (.node gPool8p6_pool6Part0288
    gPool8p6_pool6Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0293 : BasePool := (.leaf ⟨((-8845, 4060, 2320), (-4060,
    -4205, -8120), (-2320, -8120,
    5365)), 4, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0294 : BasePool := (.leaf ⟨((1305, -9918, -174), (9570,
    1305,
    -2610), (2610, 174, 9657)), 0,
    5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0295 : BasePool := (.node gPool8p6_pool6Part0293
    gPool8p6_pool6Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0296 : BasePool := (.leaf ⟨((5655, 4698, 6786), (7830,
    -5655,
    -2610), (2610, 6786, -6873)), 0,
    6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0297 : BasePool := (.leaf ⟨((5655, 2610, -7830), (-2610,
    -8439, -4698), (-7830, 4698, -4089)), 0, 6,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0298 : BasePool := (.node gPool8p6_pool6Part0296
    gPool8p6_pool6Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0299 : BasePool := (.node gPool8p6_pool6Part0295
    gPool8p6_pool6Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0300 : BasePool := (.node gPool8p6_pool6Part0292
    gPool8p6_pool6Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0301 : BasePool := (.leaf ⟨((-5655, 2610, -7830), (-6786,
    -6873, 2610), (-4698,
    6786, 5655)), 0, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0302 : BasePool := (.leaf ⟨((-8845, -2320, -4060), (2320,
    5365, -8120), (4060, -8120,
    -4205)), 1, 0, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0303 : BasePool := (.node gPool8p6_pool6Part0301
    gPool8p6_pool6Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0304 : BasePool := (.leaf ⟨((9715, -580, 2320), (-580,
    8845,
    4640), (-2320, -4640,
    8555)), 3, 0, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0305 : BasePool := (.leaf ⟨((9715, -2320, -580), (2320,
    8555,
    4640), (-580, -4640, 8845)),
    4, 0, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0306 : BasePool := (.node gPool8p6_pool6Part0304
    gPool8p6_pool6Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0307 : BasePool := (.node gPool8p6_pool6Part0303
    gPool8p6_pool6Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0308 : BasePool := (.leaf ⟨((5365, -2320, -8120), (2320,
    -8845, 4060), (-8120,
    -4060, -4205)), 3, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0309 : BasePool := (.leaf ⟨((-5481, -2958, 7830), (-5742,
    -5481, -6090), (6090,
    -7830, 1305)), 0, 1, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0310 : BasePool := (.node gPool8p6_pool6Part0308
    gPool8p6_pool6Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0311 : BasePool := (.leaf ⟨((-8763, -4140, 2484), (-4140,
    3795, -8280),
    (2484, -8280, -5037)), 0, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0312 : BasePool := (.leaf ⟨((4089, -4698, 7830), (4698,
    8439,
    2610), (-7830,
    2610, 5655)), 0, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0313 : BasePool := (.node gPool8p6_pool6Part0311
    gPool8p6_pool6Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0314 : BasePool := (.node gPool8p6_pool6Part0310
    gPool8p6_pool6Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0315 : BasePool := (.node gPool8p6_pool6Part0307
    gPool8p6_pool6Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0316 : BasePool := (.node gPool8p6_pool6Part0300
    gPool8p6_pool6Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0317 : BasePool := (.node gPool8p6_pool6Part0285
    gPool8p6_pool6Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0318 : BasePool := (.leaf ⟨((6873, -6786,
    2610), (2610, 5655, 7830), (-6786, -4698, 5655)), 0, 1, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0319 : BasePool := (.leaf ⟨((5075, -6380, -5800),
    (2900, -5075, 8120), (-8120, -5800, -725)), 3, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0320 : BasePool := (.node gPool8p6_pool6Part0318
    gPool8p6_pool6Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0321 : BasePool := (.leaf ⟨((-6003, 0, 8004),
    (-5520, -7245, -4140), (5796, -6900, 4347)), 0, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0322 : BasePool := (.leaf ⟨((-6003, 8004, 0), (-5796,
    -4347, -6900), (-5520, -4140, 7245)), 0, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0323 : BasePool := (.node gPool8p6_pool6Part0321
    gPool8p6_pool6Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0324 : BasePool := (.node gPool8p6_pool6Part0320
    gPool8p6_pool6Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0325 : BasePool := (.leaf ⟨((-7659, 3312,
    5520), (5520, -1035, 8280), (3312, 9384, -1035)), 0, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0326 : BasePool := (.leaf ⟨((3335, -9430, 230),
    (-6670, -2185, 7130), (-6670, -2530, -7015)), 1, 0, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0327 : BasePool := (.node gPool8p6_pool6Part0325
    gPool8p6_pool6Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0328 : BasePool := (.leaf ⟨((4025, 4370,
    -8050), (-7130, -4025, -5750), (-5750, 8050, 1495)), 1, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0329 : BasePool := (.leaf ⟨((-9545, 230,
    -2990), (-2990, -1495, 9430), (-230, 9890, 1495)), 3, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0330 : BasePool := (.node gPool8p6_pool6Part0328
    gPool8p6_pool6Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0331 : BasePool := (.node gPool8p6_pool6Part0327
    gPool8p6_pool6Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0332 : BasePool := (.node gPool8p6_pool6Part0324
    gPool8p6_pool6Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0333 : BasePool := (.leaf ⟨((5075, 5800, -6380), (8120,
    -725,
    5800), (2900, -8120, -5075)), 4, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0334 : BasePool := (.leaf ⟨((4347, -8004, -4140), (5796,
    6003,
    -5520), (6900, 0, 7245)), 0, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0335 : BasePool := (.node gPool8p6_pool6Part0333
    gPool8p6_pool6Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0336 : BasePool := (.leaf ⟨((4347, 6900, -5796), (-4140,
    7245,
    5520), (8004, 0, 6003)), 0, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0337 : BasePool := (.leaf ⟨((-5589,
    -552, -8280), (-8280, 1035, 5520), (552, 9936, -1035)), 0, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0338 : BasePool := (.node gPool8p6_pool6Part0336
    gPool8p6_pool6Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0339 : BasePool := (.node gPool8p6_pool6Part0335
    gPool8p6_pool6Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0340 : BasePool := (.leaf ⟨((8845, -1856, -4292), (-2320,
    -9715, -580), (-4060, 1508, -9019)), 1, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0341 : BasePool := (.leaf ⟨((8149, 5800, -232), (-232, 725,
    9976), (5800, -8120, 725)), 2, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0342 : BasePool := (.node gPool8p6_pool6Part0340
    gPool8p6_pool6Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0343 : BasePool := (.leaf ⟨((-5075, 1624, 8468), (8120,
    4205,
    4060), (-2900, 8932, -3451)), 2, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0344 : BasePool := (.leaf ⟨((-6931, 4292, -5800), (-580,
    7685,
    6380), (7192, 4756, -5075)), 1, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0345 : BasePool := (.node gPool8p6_pool6Part0343
    gPool8p6_pool6Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0346 : BasePool := (.node gPool8p6_pool6Part0342
    gPool8p6_pool6Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0347 : BasePool := (.node gPool8p6_pool6Part0339
    gPool8p6_pool6Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0348 : BasePool := (.node gPool8p6_pool6Part0332
    gPool8p6_pool6Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0349 : BasePool := (.leaf ⟨((-7163, -5684, -4060), (-5684,
    1363, 8120), (-4060, 8120,
    -4205)), 2, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0350 : BasePool := (.leaf ⟨((-4147, 6380, 6496), (-7540,
    1595,
    -6380), (-5104, -7540,
    4147)), 2, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0351 : BasePool := (.node gPool8p6_pool6Part0349
    gPool8p6_pool6Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0352 : BasePool := (.leaf ⟨((-9715, 1856, -1508), (2320,
    8845,
    -4060), (580, -4292,
    -9019)), 2, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0353 : BasePool := (.leaf ⟨((4025, -322, 9154), (-4370,
    -8855,
    1610), (8050, -4646,
    -3703)), 2, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0354 : BasePool := (.node gPool8p6_pool6Part0352
    gPool8p6_pool6Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0355 : BasePool := (.node gPool8p6_pool6Part0351
    gPool8p6_pool6Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0356 : BasePool := (.leaf ⟨((-3335, 5842, 7406), (6670,
    7015,
    -2530),
    (-6670, 4094, -6233)), 2, 5, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0357 : BasePool := (.leaf ⟨((8149, 232, 5800), (5800, -725,
    -8120), (232,
    9976, -725)), 1, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0358 : BasePool := (.node gPool8p6_pool6Part0356
    gPool8p6_pool6Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0359 : BasePool := (.leaf ⟨((-5365, -2320, 8120), (-7888,
    -2059, -5800),
    (3016, -9512, -725)), 1, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0360 : BasePool := (.leaf ⟨((4205, -4060, -8120), (4060,
    -7163, 5684), (-8120,
    -5684, -1363)), 2, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0361 : BasePool := (.node gPool8p6_pool6Part0359
    gPool8p6_pool6Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0362 : BasePool := (.node gPool8p6_pool6Part0358
    gPool8p6_pool6Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0363 : BasePool := (.node gPool8p6_pool6Part0355
    gPool8p6_pool6Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0364 : BasePool := (.leaf ⟨((-2745, 8910, -3630), (-3630,
    -4455, -8190), (-8910, -930, 4455)), 0, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0365 : BasePool := (.leaf ⟨((8441, -4738, 2530), (4462,
    8809,
    1610), (-2990, -230, 9545)), 2, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0366 : BasePool := (.node gPool8p6_pool6Part0364
    gPool8p6_pool6Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0367 : BasePool := (.leaf ⟨((-6233, -6670, 4094), (7406,
    -3335, 5842), (-2530, 6670, 7015)), 4, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0368 : BasePool := (.leaf ⟨((-7015, -7130, -230), (3818,
    -4025,
    8326), (-6026, 5750, 5543)), 4, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0369 : BasePool := (.node gPool8p6_pool6Part0367
    gPool8p6_pool6Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0370 : BasePool := (.node gPool8p6_pool6Part0366
    gPool8p6_pool6Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0371 : BasePool := (.leaf ⟨((-6647, -2254, 7130),
    (-2990, 9545, 230), (-6854, -1978, -7015)), 4, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0372 : BasePool := (.leaf ⟨((5075, 2900, 8120), (8468,
    -3451, -4060), (1624, 8932, -4205)), 1, 1, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0373 : BasePool := (.node gPool8p6_pool6Part0371
    gPool8p6_pool6Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0374 : BasePool := (.leaf ⟨((6931, 7192, 580), (5800,
    -5075, -6380), (-4292, 4756, -7685)), 1, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0375 : BasePool := (.leaf ⟨((7685, -5452, -3364), (-6380,
    -6989, -3248), (-580, 4640, -8845)), 1, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0376 : BasePool := (.node gPool8p6_pool6Part0374
    gPool8p6_pool6Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0377 : BasePool := (.node gPool8p6_pool6Part0373
    gPool8p6_pool6Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0378 : BasePool := (.node gPool8p6_pool6Part0370
    gPool8p6_pool6Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0379 : BasePool := (.node gPool8p6_pool6Part0363
    gPool8p6_pool6Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0380 : BasePool := (.node gPool8p6_pool6Part0348
    gPool8p6_pool6Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0381 : BasePool := (.node gPool8p6_pool6Part0317
    gPool8p6_pool6Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0382 : BasePool := (.leaf ⟨((7685, -580, -6380), (-3364,
    -8845, -3248), (-5452, 4640, -6989)), 2, 3, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0383 : BasePool := (.leaf ⟨((-5543, -6026, 5750), (230,
    -7015,
    -7130), (8326, -3818, 4025)), 2, 4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0384 : BasePool := (.node gPool8p6_pool6Part0382
    gPool8p6_pool6Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0385 : BasePool := (.leaf ⟨((-9545, 2990, -230), (-2530,
    -8441, -4738), (-1610, -4462, 8809)), 3, 5, 0,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0386 : BasePool := (.leaf ⟨((4205, -8932, -1624), (4060,
    3451,
    -8468), (8120, 2900, 5075)), 1, 6, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0387 : BasePool := (.node gPool8p6_pool6Part0385
    gPool8p6_pool6Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0388 : BasePool := (.node gPool8p6_pool6Part0384
    gPool8p6_pool6Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0389 : BasePool := (.leaf ⟨((-8845, 3248, 3364), (-4640,
    -6989, -5452), (580, -6380, 7685)), 2, 5,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0390 : BasePool := (.leaf ⟨((7337, 3910, -5566), (-1334,
    8855,
    4462), (6670, -2530, 7015)), 3, 3, 0,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0391 : BasePool := (.node gPool8p6_pool6Part0389
    gPool8p6_pool6Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0392 : BasePool := (.leaf ⟨((-5543, 230, -8326), (6026,
    7015,
    -3818), (5750, -7130, -4025)), 4, 3,
    0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0393 : BasePool := (.leaf ⟨((-8855, 4370, 1610), (4370,
    6601,
    6118), (1610, 6118, -7751)), 4, 5, 0,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0394 : BasePool := (.node gPool8p6_pool6Part0392
    gPool8p6_pool6Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0395 : BasePool := (.node gPool8p6_pool6Part0391
    gPool8p6_pool6Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0396 : BasePool := (.node gPool8p6_pool6Part0388
    gPool8p6_pool6Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0397 : BasePool := (.leaf ⟨((7245, -4140, 5520), (1932,
    8901,
    4140), (-6624, -1932,
    7245)), 0, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0398 : BasePool := (.leaf ⟨((1421, -9628, 2320), (9860,
    1595,
    580), (-928, 2204, 9715)), 2,
    4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0399 : BasePool := (.node gPool8p6_pool6Part0397
    gPool8p6_pool6Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0400 : BasePool := (.leaf ⟨((-9545, -1058, 2806), (2530,
    2185,
    9430), (-1610, 9706, -1817)),
    1, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0401 : BasePool := (.leaf ⟨((-8855, 322, -4646), (-4370,
    -4025, 8050), (-1610, 9154, 3703)), 1, 6,
    0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0402 : BasePool := (.node gPool8p6_pool6Part0400
    gPool8p6_pool6Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0403 : BasePool := (.node gPool8p6_pool6Part0399
    gPool8p6_pool6Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0404 : BasePool := (.leaf ⟨((-4025, 8326, 3818), (5750,
    5543,
    -6026), (-7130, -230,
    -7015)), 2, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0405 : BasePool := (.leaf ⟨((5365, -8120, 2320), (6728,
    5771,
    4640), (-5104, -928, 8555)),
    1, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0406 : BasePool := (.node gPool8p6_pool6Part0404
    gPool8p6_pool6Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0407 : BasePool := (.leaf ⟨((-2059, 2320, 9512), (-7888,
    5365,
    -3016), (-5800, -8120,
    725)), 3, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0408 : BasePool := (.leaf ⟨((-3451, 4060, 8468), (-8932,
    -4205, -1624), (2900, -8120, 5075)),
    3, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0409 : BasePool := (.node gPool8p6_pool6Part0407
    gPool8p6_pool6Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0410 : BasePool := (.node gPool8p6_pool6Part0406
    gPool8p6_pool6Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0411 : BasePool := (.node gPool8p6_pool6Part0403
    gPool8p6_pool6Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0412 : BasePool := (.node gPool8p6_pool6Part0396
    gPool8p6_pool6Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0413 : BasePool := (.leaf ⟨((-8555, 4640, 2320), (-928,
    -5771,
    8120), (5104, 6728, 5365)), 3, 4, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0414 : BasePool := (.leaf ⟨((-5365, -8120, 2320), (3016,
    725,
    9512),
    (-7888, 5800, 2059)), 4, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0415 : BasePool := (.node gPool8p6_pool6Part0413
    gPool8p6_pool6Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0416 : BasePool := (.leaf ⟨((-5655, 7290, 3870), (-7830,
    -3255,
    -5310), (-2610, -6030, 7545)), 0, 0, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0417 : BasePool := (.leaf ⟨((1305, -6090, -7830), (8730,
    4455,
    -2010), (4710, -6570, 5895)), 0, 0, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0418 : BasePool := (.node gPool8p6_pool6Part0416
    gPool8p6_pool6Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0419 : BasePool := (.node gPool8p6_pool6Part0415
    gPool8p6_pool6Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0420 : BasePool := (.leaf ⟨((-5911, -7498, 2990),
    (-598, -3289, -9430), (8050, -5750, 1495)), 1, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0421 : BasePool := (.leaf ⟨((7015, -5566, 4462),
    (-6670, -7337, 1334), (2530, -3910, -8855)), 3, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0422 : BasePool := (.node gPool8p6_pool6Part0420
    gPool8p6_pool6Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0423 : BasePool := (.leaf ⟨((7015, -5842,
    4094), (-6670, -3335, 6670), (-2530, -7406, -6233)), 4, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0424 : BasePool := (.leaf ⟨((-8855, -2530,
    -3910), (-2530, -4439, 8602), (-3910, 8602, 3289)), 4, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0425 : BasePool := (.node gPool8p6_pool6Part0423
    gPool8p6_pool6Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0426 : BasePool := (.node gPool8p6_pool6Part0422
    gPool8p6_pool6Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0427 : BasePool := (.node gPool8p6_pool6Part0419
    gPool8p6_pool6Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0428 : BasePool := (.leaf ⟨((8845, -2320, -4060), (-1856,
    -9715, 1508), (-4292, -580, -9019)), 4, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0429 : BasePool := (.leaf ⟨((6345, -630, 7710), (-2010,
    9495,
    2430), (-7470, -3090, 5895)), 0, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0430 : BasePool := (.node gPool8p6_pool6Part0428
    gPool8p6_pool6Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0431 : BasePool := (.leaf ⟨((7305, 6390, 2430), (-6570,
    7545,
    -90), (-1890, -1530, 9705)), 0, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0432 : BasePool := (.leaf ⟨((-6345, -5130, -5790), (6090,
    1305, -7830), (4770, -8490, 2295)), 0, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0433 : BasePool := (.node gPool8p6_pool6Part0431
    gPool8p6_pool6Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0434 : BasePool := (.node gPool8p6_pool6Part0430
    gPool8p6_pool6Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0435 : BasePool := (.leaf ⟨((-8505, 3510, 3930), (-4470,
    -855,
    -8910), (-2790, -9330, 2295)), 0, 0, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0436 : BasePool := (.leaf ⟨((5655, -2610, -7830), (3870,
    -7545, 5310), (-7290, -6030, -3255)), 0, 0, 16,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0437 : BasePool := (.node gPool8p6_pool6Part0435
    gPool8p6_pool6Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0438 : BasePool := (.leaf ⟨((7785, -6030, 1770), (3630,
    6615,
    6570), (-5130, -4470, 7335)), 0, 0,
    23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0439 : BasePool := (.leaf ⟨((-4025, -8326, 3818), (-5750,
    5543, 6026), (-7130, 230, -7015)), 4, 6, 0,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0440 : BasePool := (.node gPool8p6_pool6Part0438
    gPool8p6_pool6Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0441 : BasePool := (.node gPool8p6_pool6Part0437
    gPool8p6_pool6Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0442 : BasePool := (.node gPool8p6_pool6Part0434
    gPool8p6_pool6Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0443 : BasePool := (.node gPool8p6_pool6Part0427
    gPool8p6_pool6Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0444 : BasePool := (.node gPool8p6_pool6Part0412
    gPool8p6_pool6Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0445 : BasePool := (.leaf ⟨((6061, 2552, -7540), (-5800,
    -5075,
    -6380), (-5452, 8236, -1595)), 4, 4, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0446 : BasePool := (.leaf ⟨((7545, 1530, -6390), (90, 9705,
    2430),
    (6570, -1890, 7305)), 0, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0447 : BasePool := (.node gPool8p6_pool6Part0445
    gPool8p6_pool6Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0448 : BasePool := (.leaf ⟨((-8855, 1610, 4370), (1610,
    -7751,
    6118), (4370, 6118, 6601)), 4, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0449 : BasePool := (.leaf ⟨((-7065, -1470, -6930), (6930,
    -3465,
    -6330), (-1470, -9270, 3465)), 0, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0450 : BasePool := (.node gPool8p6_pool6Part0448
    gPool8p6_pool6Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0451 : BasePool := (.node gPool8p6_pool6Part0447
    gPool8p6_pool6Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0452 : BasePool := (.leaf ⟨((-2745, 8910, 3630),
    (-3630, -4455, 8190), (8910, 930, 4455)), 0, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0453 : BasePool := (.leaf ⟨((4455, -6570, -6090), (2010,
    -5895, 7830), (-8730, -4710, -1305)), 0, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0454 : BasePool := (.node gPool8p6_pool6Part0452
    gPool8p6_pool6Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0455 : BasePool := (.leaf ⟨((-3465, 6330, 6930),
    (9270, 3465, 1470), (-1470, 6930, -7065)), 0, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0456 : BasePool := (.leaf ⟨((1305, -9570, 2610), (-990,
    -2745, -9570), (9870, 990, -1305)), 0, 0, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0457 : BasePool := (.node gPool8p6_pool6Part0455
    gPool8p6_pool6Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0458 : BasePool := (.node gPool8p6_pool6Part0454
    gPool8p6_pool6Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0459 : BasePool := (.node gPool8p6_pool6Part0451
    gPool8p6_pool6Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0460 : BasePool := (.leaf ⟨((-4025,
    -5750, -7130), (1334, 7337, -6670), (9062, -3634, -2185)), 1, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0461 : BasePool := (.leaf ⟨((3277, 4640,
    -8236), (2320, -8845, -4060), (-9164, -580, -3973)), 4, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0462 : BasePool := (.node gPool8p6_pool6Part0460
    gPool8p6_pool6Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0463 : BasePool := (.leaf ⟨((-7545,
    -5310, 3870), (6030, -3255, 7290), (-2610, 7830, 5655)), 0, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0464 : BasePool := (.leaf ⟨((1305, 9870,
    990), (-2610, 1305, -9570), (-9570, 990, 2745)), 0, 0, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0465 : BasePool := (.node gPool8p6_pool6Part0463
    gPool8p6_pool6Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0466 : BasePool := (.node gPool8p6_pool6Part0462
    gPool8p6_pool6Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0467 : BasePool := (.leaf ⟨((4455,
    -6570, 6090), (2010, -5895, -7830), (8730, 4710, -1305)), 0, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0468 : BasePool := (.leaf ⟨((5895, 2430,
    7710), (3090, -9495, 630), (7470, 2010, -6345)), 0, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0469 : BasePool := (.node gPool8p6_pool6Part0467
    gPool8p6_pool6Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0470 : BasePool := (.leaf ⟨((-5415,
    -7470, 3870), (4770, 1065, 8730), (-6930, 6570, 2985)), 0, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0471 : BasePool := (.leaf ⟨((9495, 150,
    3150), (-1350, 9225, 3630), (-2850, -3870, 8775)), 0, 0, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0472 : BasePool := (.node gPool8p6_pool6Part0470
    gPool8p6_pool6Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0473 : BasePool := (.node gPool8p6_pool6Part0469
    gPool8p6_pool6Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0474 : BasePool := (.node gPool8p6_pool6Part0466
    gPool8p6_pool6Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0475 : BasePool := (.node gPool8p6_pool6Part0459
    gPool8p6_pool6Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0476 : BasePool := (.leaf ⟨((6345, -630, -7710), (-2010,
    9495,
    -2430), (7470, 3090, 5895)), 0, 0, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0477 : BasePool := (.leaf ⟨((855, 9810, 1770), (-9570,
    1305,
    -2610), (-2790, -1470, 9495)), 0, 0, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0478 : BasePool := (.node gPool8p6_pool6Part0476
    gPool8p6_pool6Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0479 : BasePool := (.leaf ⟨((6989, -5452, 4640), (6380,
    7685,
    -580), (-3248, 3364, 8845)), 1, 4, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0480 : BasePool := (.leaf ⟨((-5625, -8250, -630), (-4950,
    2745, 8250), (-6630, 4950, -5625)), 0, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0481 : BasePool := (.node gPool8p6_pool6Part0479
    gPool8p6_pool6Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0482 : BasePool := (.node gPool8p6_pool6Part0478
    gPool8p6_pool6Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0483 : BasePool := (.leaf ⟨((-8505, -4470, 2790), (3510,
    -855,
    9330), (-3930, 8910, 2295)), 0, 0,
    2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0484 : BasePool := (.leaf ⟨((-8505, 450, 5250), (5250,
    1575,
    8370), (-450, 9870, -1575)), 0, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0485 : BasePool := (.node gPool8p6_pool6Part0483
    gPool8p6_pool6Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0486 : BasePool := (.leaf ⟨((4455, -8730, 2010), (6090,
    1305,
    -7830), (6570, 4710, 5895)), 0, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0487 : BasePool := (.leaf ⟨((9225, -1350, -3630), (150,
    9495,
    -3150), (3870, 2850, 8775)), 0, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0488 : BasePool := (.node gPool8p6_pool6Part0486
    gPool8p6_pool6Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0489 : BasePool := (.node gPool8p6_pool6Part0485
    gPool8p6_pool6Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0490 : BasePool := (.node gPool8p6_pool6Part0482
    gPool8p6_pool6Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0491 : BasePool := (.leaf ⟨((1305, 2610, 9570), (-9870,
    1305,
    990), (-990, -9570, 2745)), 0, 0, 19,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0492 : BasePool := (.leaf ⟨((-7575, -4050, -5130), (-4050,
    -3255, 8550), (-5130, 8550, 825)), 0, 0, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0493 : BasePool := (.node gPool8p6_pool6Part0491
    gPool8p6_pool6Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0494 : BasePool := (.leaf ⟨((5655, 7470, -3510), (-2610,
    5655,
    7830), (7830, -3510, 5145)), 0, 0, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0495 : BasePool := (.leaf ⟨((4455, -8910, -930), (-3630,
    -2745, 8910), (-8190, -3630, -4455)), 0, 0, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0496 : BasePool := (.node gPool8p6_pool6Part0494
    gPool8p6_pool6Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0497 : BasePool := (.node gPool8p6_pool6Part0493
    gPool8p6_pool6Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0498 : BasePool := (.leaf ⟨((-9715, -2320, 580), (-2080,
    9395,
    2740), (-1180, 2540, -9605)), 2, 0,
    8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0499 : BasePool := (.leaf ⟨((5751, -7818, -2430), (-5118,
    -5751, 6390), (-6390, -2430, -7305)), 0, 4, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0500 : BasePool := (.node gPool8p6_pool6Part0498
    gPool8p6_pool6Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0501 : BasePool := (.leaf ⟨((8505, 3510, 3930), (-4914,
    7977,
    3510), (-1902, -4914, 8505)), 0, 4, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0502 : BasePool := (.leaf ⟨((5655, -7830, -2610), (7290,
    3255,
    6030), (-3870, -5310, 7545)), 0, 0, 9,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0503 : BasePool := (.node gPool8p6_pool6Part0501
    gPool8p6_pool6Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0504 : BasePool := (.node gPool8p6_pool6Part0500
    gPool8p6_pool6Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0505 : BasePool := (.node gPool8p6_pool6Part0497
    gPool8p6_pool6Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0506 : BasePool := (.node gPool8p6_pool6Part0490
    gPool8p6_pool6Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0507 : BasePool := (.node gPool8p6_pool6Part0475
    gPool8p6_pool6Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0508 : BasePool := (.node gPool8p6_pool6Part0444
    gPool8p6_pool6Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0509 : BasePool := (.node gPool8p6_pool6Part0381
    gPool8p6_pool6Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p6_pool6Part0510 : BasePool := (.node gPool8p6_pool6Part0254
    gPool8p6_pool6Part0509)

/-- Generated certificate root. -/
noncomputable def pool6 : BasePool := gPool8p6_pool6Part0510

theorem pool6_ok : poolValid 23 29 dirs23 dirs29 pool6 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
