/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p21 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool21` for the quad geo pool8p21 case. -/
noncomputable abbrev gPool8p21_pool21Part0000 : BasePool := (.leaf ⟨((7675, 3100, 5620), (2068,
    7099, -6740), (-6076, 6332, 4805)), 1, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0001 : BasePool := (.leaf ⟨((2771, 9428, 1880), (-2540,
    2605,
    -9320), (-9272, 2104, 3115)), 1, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0002 : BasePool := (.node gPool8p21_pool21Part0000
    gPool8p21_pool21Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0003 : BasePool := (.leaf ⟨((7301, -4732, 4940), (-4940,
    -8645, -980), (4732, -1724, -8645)), 1, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0004 : BasePool := (.leaf ⟨((-9787, -1516, -1420), (484,
    4987, -8660), (2020, -8540, -4805)), 1, 1, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0005 : BasePool := (.node gPool8p21_pool21Part0003
    gPool8p21_pool21Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0006 : BasePool := (.node gPool8p21_pool21Part0002
    gPool8p21_pool21Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0007 : BasePool := (.leaf ⟨((3307, 9376,
    1120), (-8224, 3443, -4540), (-4640, 580, 8845)), 1, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0008 : BasePool := (.leaf ⟨((4997, -4204, 7580),
    (-4796, 5947, 6460), (-7220, -6860, 955)), 1, 1, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0009 : BasePool := (.node gPool8p21_pool21Part0007
    gPool8p21_pool21Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0010 : BasePool := (.leaf ⟨((6203, 6404,
    -4540), (-6196, 7547, 2180), (4820, 1460, 8645)), 1, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0011 : BasePool := (.leaf ⟨((245, -6640, -7480),
    (2608, -7181, 6460), (-9656, -2108, 1555)), 1, 1, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0012 : BasePool := (.node gPool8p21_pool21Part0010
    gPool8p21_pool21Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0013 : BasePool := (.node gPool8p21_pool21Part0009
    gPool8p21_pool21Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0014 : BasePool := (.node gPool8p21_pool21Part0006
    gPool8p21_pool21Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0015 : BasePool := (.leaf ⟨((8389, -5348, 1060), (-20,
    1915,
    9820), (-5452, -8236, 1595)), 1, 1, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0016 : BasePool := (.leaf ⟨((-517, -6556, -7540), (1844,
    -7483, 6380), (-9820, -1060, 1595)), 1, 1, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0017 : BasePool := (.node gPool8p21_pool21Part0015
    gPool8p21_pool21Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0018 : BasePool := (.leaf ⟨((2677, 8536, 4480), (7064,
    1427,
    -6940), (-6560, 5020, -5645)), 1, 1, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0019 : BasePool := (.leaf ⟨((-493, -7624, -6460), (1624,
    -6443, 7480), (-9860, -680, 1555)), 1, 1, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0020 : BasePool := (.node gPool8p21_pool21Part0018
    gPool8p21_pool21Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0021 : BasePool := (.node gPool8p21_pool21Part0017
    gPool8p21_pool21Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0022 : BasePool := (.leaf ⟨((8429, -1660, -5128), (2372,
    -7405, 6296), (-4840, -6520, -5845)), 1, 2, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0023 : BasePool := (.leaf ⟨((6523, 7540, -836), (-580,
    1595,
    9860), (7564, -6380, 1477)), 1, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0024 : BasePool := (.node gPool8p21_pool21Part0022
    gPool8p21_pool21Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0025 : BasePool := (.leaf ⟨((4165, -6020, 6820), (-7924,
    -6085, -532), (4468, -5180, -7301)), 1, 2, 2,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0026 : BasePool := (.leaf ⟨((-3149, -1760, -9332), (-832,
    9845, -1576), (9460, 280, -3245)), 1, 2, 3,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0027 : BasePool := (.node gPool8p21_pool21Part0025
    gPool8p21_pool21Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0028 : BasePool := (.node gPool8p21_pool21Part0024
    gPool8p21_pool21Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0029 : BasePool := (.node gPool8p21_pool21Part0021
    gPool8p21_pool21Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0030 : BasePool := (.node gPool8p21_pool21Part0014
    gPool8p21_pool21Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0031 : BasePool := (.leaf ⟨((-6061, 440, -7948), (-2552,
    9355, 2464), (7540,
    3520, -5555)), 1, 2, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0032 : BasePool := (.leaf ⟨((8635, -2780, -4220), (4364,
    8315, 3452), (2548, -4820,
    8389)), 1, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0033 : BasePool := (.node gPool8p21_pool21Part0031
    gPool8p21_pool21Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0034 : BasePool := (.leaf ⟨((-7493, 1180, -6524), (-2540,
    -9605, 1180), (-6124,
    2540, 7493)), 1, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0035 : BasePool := (.leaf ⟨((8341, -1520, -5312), (-5488,
    -1165, -8284), (640, 9820,
    -1805)), 1, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0036 : BasePool := (.node gPool8p21_pool21Part0034
    gPool8p21_pool21Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0037 : BasePool := (.node gPool8p21_pool21Part0033
    gPool8p21_pool21Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0038 : BasePool := (.leaf ⟨((-251, -4220, -9068), (9932,
    965, -724),
    (1180, -9020, 4165)), 1, 2, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0039 : BasePool := (.leaf ⟨((-9787, -1420, -1516),
    (-2020,
    4805, 8540),
    (-484, 8660, -4987)), 1, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0040 : BasePool := (.node gPool8p21_pool21Part0038
    gPool8p21_pool21Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0041 : BasePool := (.leaf ⟨((-8635, -5020, -580), (4756,
    -7685,
    -4292), (1708, -3980, 9019)), 1, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0042 : BasePool := (.leaf ⟨((-6931, -4540, -5608), (4292,
    -8845,
    1856), (-5800, -1120, 8075)), 1, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0043 : BasePool := (.node gPool8p21_pool21Part0041
    gPool8p21_pool21Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0044 : BasePool := (.node gPool8p21_pool21Part0040
    gPool8p21_pool21Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0045 : BasePool := (.node gPool8p21_pool21Part0037
    gPool8p21_pool21Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0046 : BasePool := (.leaf ⟨((5893, 7300,
    -3476), (-2540, 5755, 7780), (7676, -3700, 5243)), 1, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0047 : BasePool := (.leaf ⟨((-8725, 4880,
    -400), (-3664, -5965, 7148), (3248, 6380, 6989)), 1, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0048 : BasePool := (.node gPool8p21_pool21Part0046
    gPool8p21_pool21Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0049 : BasePool := (.leaf ⟨((4309, 6040,
    6712), (2488, 6355, -7316), (-8680, 4820, 1235)), 1, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0050 : BasePool := (.leaf ⟨((-5741, -7580,
    3112), (-4388, -365, -8984), (6920, -6520, -3115)), 1, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0051 : BasePool := (.node gPool8p21_pool21Part0049
    gPool8p21_pool21Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0052 : BasePool := (.node gPool8p21_pool21Part0048
    gPool8p21_pool21Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0053 : BasePool := (.leaf ⟨((-6139, -4420, 6548), (-52,
    8315, 5564), (-7900, 3380, -5125)), 1, 2, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0054 : BasePool := (.leaf ⟨((6805, 3280, -6560), (-7216,
    4595, -5188), (1312, 8260, 5491)), 1, 2, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0055 : BasePool := (.node gPool8p21_pool21Part0053
    gPool8p21_pool21Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0056 : BasePool := (.leaf ⟨((-6989, -4640, 5452), (2048,
    6005, 7736), (-6860, 6520, -3245)), 1, 3, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0057 : BasePool := (.leaf ⟨((-7379, -620, -6728), (5228,
    -6835, -5104), (-4280, -7280, 5365)), 1, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0058 : BasePool := (.node gPool8p21_pool21Part0056
    gPool8p21_pool21Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0059 : BasePool := (.node gPool8p21_pool21Part0055
    gPool8p21_pool21Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0060 : BasePool := (.node gPool8p21_pool21Part0052
    gPool8p21_pool21Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0061 : BasePool := (.node gPool8p21_pool21Part0045
    gPool8p21_pool21Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0062 : BasePool := (.node gPool8p21_pool21Part0030
    gPool8p21_pool21Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0063 : BasePool := (.leaf ⟨((-8749, -4360, 2132), (568,
    3445, 9376), (-4820, 8320,
    -2765)), 1, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0064 : BasePool := (.leaf ⟨((2539, -3920, 8848), (-8848,
    2765, 3764), (-3920, -8780,
    -2765)), 1, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0065 : BasePool := (.node gPool8p21_pool21Part0063
    gPool8p21_pool21Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0066 : BasePool := (.leaf ⟨((7795, 5680, -2660), (-2416,
    6635, 7088), (5788,
    -4880, 6541)), 1, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0067 : BasePool := (.leaf ⟨((5771, 8120, -928), (-8072,
    5485, -2204), (-1280, 2020,
    9715)), 1, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0068 : BasePool := (.node gPool8p21_pool21Part0066
    gPool8p21_pool21Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0069 : BasePool := (.node gPool8p21_pool21Part0065
    gPool8p21_pool21Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0070 : BasePool := (.leaf ⟨((-8819, -2180, 4192), (892,
    -9485, -3056),
    (4640, -2320, 8555)), 1, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0071 : BasePool := (.leaf ⟨((5771, 8120, -928), (-1672,
    2285, 9596), (8000,
    -5380, 2675)), 1, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0072 : BasePool := (.node gPool8p21_pool21Part0070
    gPool8p21_pool21Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0073 : BasePool := (.leaf ⟨((-9589, 1280, 2552), (-2848,
    -4915, -8236),
    (200, -8620, 5075)), 1, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0074 : BasePool := (.leaf ⟨((-7819, 5240, 3392), (-4792,
    -1555, -8644),
    (-4000, -8380, 3725)), 1, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0075 : BasePool := (.node gPool8p21_pool21Part0073
    gPool8p21_pool21Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0076 : BasePool := (.node gPool8p21_pool21Part0072
    gPool8p21_pool21Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0077 : BasePool := (.node gPool8p21_pool21Part0069
    gPool8p21_pool21Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0078 : BasePool := (.leaf ⟨((-2933, -3080, -9056),
    (8120, 4205, -4060), (5056, -8540, 1267)), 1, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0079 : BasePool := (.leaf ⟨((5845, 6520, 4840), (-6296,
    7405, -2372), (-5128, -1660, 8429)), 1, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0080 : BasePool := (.node gPool8p21_pool21Part0078
    gPool8p21_pool21Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0081 : BasePool := (.leaf ⟨((-9083, 4180, -356),
    (-2660, -6395, -7220), (-3244, -6460, 6917)), 1, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0082 : BasePool := (.leaf ⟨((5755, 7780, -2540),
    (-8044, 4805, -3508), (-1508, 4060, 9019)), 1, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0083 : BasePool := (.node gPool8p21_pool21Part0081
    gPool8p21_pool21Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0084 : BasePool := (.node gPool8p21_pool21Part0080
    gPool8p21_pool21Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0085 : BasePool := (.leaf ⟨((5621,
    3560, 7472), (-7528, -1555, 6404), (3440, -9220, 1805)), 1, 3, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0086 : BasePool := (.leaf ⟨((-8891, -20,
    4588), (-4388, -2885, -8516), (1340, -9580, 2555)), 1, 3, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0087 : BasePool := (.node gPool8p21_pool21Part0085
    gPool8p21_pool21Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0088 : BasePool := (.leaf ⟨((-3451,
    2900, -8932), (3332, 9275, 1724), (8780, -2380, -4165)), 1, 3, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0089 : BasePool := (.leaf ⟨((-1285,
    -9820, -1420), (9716, -955, -2188), (2012, -1660, 9659)), 1, 3, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0090 : BasePool := (.node gPool8p21_pool21Part0088
    gPool8p21_pool21Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0091 : BasePool := (.node gPool8p21_pool21Part0087
    gPool8p21_pool21Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0092 : BasePool := (.node gPool8p21_pool21Part0084
    gPool8p21_pool21Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0093 : BasePool := (.node gPool8p21_pool21Part0077
    gPool8p21_pool21Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0094 : BasePool := (.leaf ⟨((-8173, 764, 5720), (-2236,
    8723, -4360), (-5320, -4840, -6955)), 1, 4,
    1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0095 : BasePool := (.leaf ⟨((-3451, -8932, 2900), (2900,
    1925, 9380), (-8932, 4076, 1925)), 1, 4, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0096 : BasePool := (.node gPool8p21_pool21Part0094
    gPool8p21_pool21Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0097 : BasePool := (.leaf ⟨((2171, 9572, 1940), (9460,
    -2555, 2020), (2428, 1396, -9605)), 1, 4, 2,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0098 : BasePool := (.leaf ⟨((3947, 9104, 1280), (6896,
    -3853, 6140), (6080, -1540, -7795)), 1, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0099 : BasePool := (.node gPool8p21_pool21Part0097
    gPool8p21_pool21Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0100 : BasePool := (.node gPool8p21_pool21Part0096
    gPool8p21_pool21Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0101 : BasePool := (.leaf ⟨((-6971, -7172, -260), (3980,
    -4165, 8180), (-5972, 5596, 5755)), 1, 4,
    4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0102 : BasePool := (.leaf ⟨((6899, -7132, 1280), (-1060,
    755, 9920), (-7168, -6976, -235)), 1, 4, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0103 : BasePool := (.node gPool8p21_pool21Part0101
    gPool8p21_pool21Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0104 : BasePool := (.leaf ⟨((1301, 32, 9920), (-4640,
    8845,
    580), (-8768, -4676, 1165)), 1, 4, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0105 : BasePool := (.leaf ⟨((-6149, -7868, -620), (-3380,
    1915, 9220), (-7132, 5876, -3835)), 1, 4, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0106 : BasePool := (.node gPool8p21_pool21Part0104
    gPool8p21_pool21Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0107 : BasePool := (.node gPool8p21_pool21Part0103
    gPool8p21_pool21Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0108 : BasePool := (.node gPool8p21_pool21Part0100
    gPool8p21_pool21Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0109 : BasePool := (.leaf ⟨((9901, 232, 1420), (1400,
    725,
    -9880), (-332, 9976,
    685)), 1, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0110 : BasePool := (.leaf ⟨((8813, 4616, -1060), (584,
    1163,
    9920), (4700, -8800, 755)), 1,
    4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0111 : BasePool := (.node gPool8p21_pool21Part0109
    gPool8p21_pool21Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0112 : BasePool := (.leaf ⟨((3955, 6160, 6820), (8272,
    -5621, 280), (4004, 5528, -7315)), 1,
    4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0113 : BasePool := (.leaf ⟨((461, -2848, -9580), (4640,
    8555, -2320), (8852, -4336, 1715)), 1, 4, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0114 : BasePool := (.node gPool8p21_pool21Part0112
    gPool8p21_pool21Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0115 : BasePool := (.node gPool8p21_pool21Part0111
    gPool8p21_pool21Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0116 : BasePool := (.leaf ⟨((5971, -7028, 3880), (4940,
    -595, -8680), (6328, 7096, 3115)),
    1, 4, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0117 : BasePool := (.leaf ⟨((6955, 4360, -5720), (3752,
    4589, 8060), (6136, -7748, 1555)), 1, 4,
    11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0118 : BasePool := (.node gPool8p21_pool21Part0116
    gPool8p21_pool21Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0119 : BasePool := (.leaf ⟨((7301, -4468, 5180), (6820,
    4165, -6020), (532, 7924, 6085)), 1, 4,
    13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0120 : BasePool := (.leaf ⟨((7157, 6824, 1520), (1624,
    493,
    -9860), (-6800, 7300, -755)), 1, 4, 13,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0121 : BasePool := (.node gPool8p21_pool21Part0119
    gPool8p21_pool21Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0122 : BasePool := (.node gPool8p21_pool21Part0118
    gPool8p21_pool21Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0123 : BasePool := (.node gPool8p21_pool21Part0115
    gPool8p21_pool21Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0124 : BasePool := (.node gPool8p21_pool21Part0108
    gPool8p21_pool21Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0125 : BasePool := (.node gPool8p21_pool21Part0093
    gPool8p21_pool21Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0126 : BasePool := (.node gPool8p21_pool21Part0062
    gPool8p21_pool21Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0127 : BasePool := (.leaf ⟨((-3835, -9220, 620), (8492,
    -3781, -3700), (3644, -892, 9275)), 1, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0128 : BasePool := (.leaf ⟨((-9709, 2312, -700), (1960,
    5845,
    -7880), (-1412, -7784, -6125)), 1, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0129 : BasePool := (.node gPool8p21_pool21Part0127
    gPool8p21_pool21Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0130 : BasePool := (.leaf ⟨((-9395, -3440, -20), (-3088,
    8459, -4360), (1516, -4088, -9005)), 1, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0131 : BasePool := (.leaf ⟨((7979, 1928, 5720), (-5800,
    5075,
    6380), (-1672, -8404, 5165)), 1, 4, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0132 : BasePool := (.node gPool8p21_pool21Part0130
    gPool8p21_pool21Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0133 : BasePool := (.node gPool8p21_pool21Part0129
    gPool8p21_pool21Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0134 : BasePool := (.leaf ⟨((109, -2012, -9800),
    (3100, 9325, -1880), (9512, -3016, 725)), 1, 4, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0135 : BasePool := (.leaf ⟨((-9365, -1280, 3280), (-3392,
    781, -9380), (944, -9892, -1165)), 1, 4, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0136 : BasePool := (.node gPool8p21_pool21Part0134
    gPool8p21_pool21Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0137 : BasePool := (.leaf ⟨((-7237, -1684, -6700),
    (-5884, 6587, 4700), (3620, 7340, -5755)), 1, 4, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0138 : BasePool := (.leaf ⟨((-5909, -1088, -8000),
    (-8000, 2125, 5620), (1088, 9716, -2125)), 1, 4, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0139 : BasePool := (.node gPool8p21_pool21Part0137
    gPool8p21_pool21Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0140 : BasePool := (.node gPool8p21_pool21Part0136
    gPool8p21_pool21Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0141 : BasePool := (.node gPool8p21_pool21Part0133
    gPool8p21_pool21Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0142 : BasePool := (.leaf ⟨((2245, -3500, 9100), (-9380,
    -3323, 1036), (2660, -8764, -4027)), 1, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0143 : BasePool := (.leaf ⟨((6035, 4316, -6712), (2020,
    7315, 6520), (7720, -5288, 3541)), 1, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0144 : BasePool := (.node gPool8p21_pool21Part0142
    gPool8p21_pool21Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0145 : BasePool := (.leaf ⟨((-3205, -9460, -580), (3940,
    -773, -9164), (8620, -3164, 3973)), 1, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0146 : BasePool := (.leaf ⟨((205,
    9940, 1120), (-9940, 77, 1136), (1120, -1136, 9877)), 1, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0147 : BasePool := (.node gPool8p21_pool21Part0145
    gPool8p21_pool21Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0148 : BasePool := (.node gPool8p21_pool21Part0144
    gPool8p21_pool21Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0149 : BasePool := (.leaf ⟨((-3725, -8228, -4304), (7900,
    -371, -6128), (4880, -5680, 6635)), 1, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0150 : BasePool := (.leaf ⟨((-1165, -5488, -8284),
    (-1520,
    8341, -5312), (9820, 640, -1805)), 1, 5, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0151 : BasePool := (.node gPool8p21_pool21Part0149
    gPool8p21_pool21Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0152 : BasePool := (.leaf ⟨((5075, 6776, -5332), (-8120,
    1675, -5600), (-2900, 7168, 6349)), 1, 5, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0153 : BasePool := (.leaf ⟨((1555, -2684, -9512), (-2180,
    -9485, 2320), (-9640, 1712, -2059)), 1, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0154 : BasePool := (.node gPool8p21_pool21Part0152
    gPool8p21_pool21Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0155 : BasePool := (.node gPool8p21_pool21Part0151
    gPool8p21_pool21Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0156 : BasePool := (.node gPool8p21_pool21Part0148
    gPool8p21_pool21Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0157 : BasePool := (.node gPool8p21_pool21Part0141
    gPool8p21_pool21Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0158 : BasePool := (.leaf ⟨((9715, -2192, -956), (-2320,
    -7669, -5992), (580, 6040,
    -7955)), 1, 5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0159 : BasePool := (.leaf ⟨((-3245, -3380, -8840),
    (-9100,
    -1453, 3896), (-2600, 9304,
    -2603)), 1, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0160 : BasePool := (.node gPool8p21_pool21Part0158
    gPool8p21_pool21Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0161 : BasePool := (.leaf ⟨((-4525, -1912, -8716),
    (-8600,
    3541, 3688), (2380,
    9160, -3245)), 1, 5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0162 : BasePool := (.leaf ⟨((-245, 9544, 2992), (-4280,
    2605, -8660), (-9040,
    -1492, 4019)), 1, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0163 : BasePool := (.node gPool8p21_pool21Part0161
    gPool8p21_pool21Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0164 : BasePool := (.node gPool8p21_pool21Part0160
    gPool8p21_pool21Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0165 : BasePool := (.leaf ⟨((9715, -2372, 304), (580,
    3571,
    9328),
    (-2320, -9040, 3605)), 1, 5, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0166 : BasePool := (.leaf ⟨((-8555, 4960, -1520), (4640,
    8627, 2036),
    (2320, 1036, -9677)), 1, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0167 : BasePool := (.node gPool8p21_pool21Part0165
    gPool8p21_pool21Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0168 : BasePool := (.leaf ⟨((-7405, 6212, -2584), (6460,
    5491,
    -5312), (-1880, -5600, -8075)), 1, 5, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0169 : BasePool := (.leaf ⟨((-8005, 5972, 596), (-2660,
    -4421,
    8572), (5380, 6700, 5125)), 1, 5, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0170 : BasePool := (.node gPool8p21_pool21Part0168
    gPool8p21_pool21Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0171 : BasePool := (.node gPool8p21_pool21Part0167
    gPool8p21_pool21Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0172 : BasePool := (.node gPool8p21_pool21Part0164
    gPool8p21_pool21Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0173 : BasePool := (.leaf ⟨((-4205, 4060,
    -8120), (-2660, -9107, -3176), (-8680, 824, 4907)), 1, 5, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0174 : BasePool := (.leaf ⟨((-9605, 2740,
    580), (580, 3973, -9164), (-2740, -8764, -3973)), 1, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0175 : BasePool := (.node gPool8p21_pool21Part0173
    gPool8p21_pool21Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0176 : BasePool := (.leaf ⟨((4165, 4156,
    8092), (-8780, 4165, 2380), (-2380, -8092, 5381)), 1, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0177 : BasePool := (.leaf ⟨((-3205, -8620,
    -3940), (580, 3973, -9164), (9460, -3164, -773)), 1, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0178 : BasePool := (.node gPool8p21_pool21Part0176
    gPool8p21_pool21Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0179 : BasePool := (.node gPool8p21_pool21Part0175
    gPool8p21_pool21Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0180 : BasePool := (.leaf ⟨((8845, 1120, 4540), (-4640,
    3307, 8224), (-580, -9376, 3443)), 1, 6, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0181 : BasePool := (.leaf ⟨((-8315, 2188, 5116), (-5380,
    -5509, -6388), (1420, -8060, 5755)), 1, 6, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0182 : BasePool := (.node gPool8p21_pool21Part0180
    gPool8p21_pool21Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0183 : BasePool := (.leaf ⟨((4795, 2980, 8260), (-8780,
    1477, 4564), (140, -9436, 3323)), 1, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0184 : BasePool := (.leaf ⟨((5645, 7952, -2236), (-8240,
    5611, -848), (580, 2320, 9715)), 1, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0185 : BasePool := (.node gPool8p21_pool21Part0183
    gPool8p21_pool21Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0186 : BasePool := (.node gPool8p21_pool21Part0182
    gPool8p21_pool21Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0187 : BasePool := (.node gPool8p21_pool21Part0179
    gPool8p21_pool21Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0188 : BasePool := (.node gPool8p21_pool21Part0172
    gPool8p21_pool21Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0189 : BasePool := (.node gPool8p21_pool21Part0157
    gPool8p21_pool21Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0190 : BasePool := (.leaf ⟨((8645, -2980, -4060), (4940,
    6587, 5684), (980, -6916,
    7163)), 1, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0191 : BasePool := (.leaf ⟨((-7955, -4220, 4360), (5180,
    -8467, 1256), (3160, 3256, 8917)),
    1, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0192 : BasePool := (.node gPool8p21_pool21Part0190
    gPool8p21_pool21Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0193 : BasePool := (.leaf ⟨((-2555, -6356, -7292),
    (-6820,
    -4165, 6020), (-6860, 6508,
    -3269)), 1, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0194 : BasePool := (.leaf ⟨((8315, 5564, -52), (3380,
    -5125,
    -7900), (-4420, 6548,
    -6139)), 1, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0195 : BasePool := (.node gPool8p21_pool21Part0193
    gPool8p21_pool21Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0196 : BasePool := (.node gPool8p21_pool21Part0192
    gPool8p21_pool21Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0197 : BasePool := (.leaf ⟨((8075, -2584, 5312), (-1880,
    7405, 6460),
    (-5600, -6212, 5491)), 1, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0198 : BasePool := (.leaf ⟨((1235, 8492, 5144), (4820,
    4019,
    -7792),
    (-8680, 3440, -3595)), 1, 6, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0199 : BasePool := (.node gPool8p21_pool21Part0197
    gPool8p21_pool21Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0200 : BasePool := (.leaf ⟨((4915, -428, 8704), (-8620,
    1229,
    4928), (-1280, -9920, 235)), 1, 6, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0201 : BasePool := (.leaf ⟨((1555, -2180, 9640), (-8380,
    4883, 2456),
    (-5240, -8456, -1067)), 1, 6, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0202 : BasePool := (.node gPool8p21_pool21Part0200
    gPool8p21_pool21Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0203 : BasePool := (.node gPool8p21_pool21Part0199
    gPool8p21_pool21Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0204 : BasePool := (.node gPool8p21_pool21Part0196
    gPool8p21_pool21Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0205 : BasePool := (.leaf ⟨((-5845, 6296, -5128),
    (-6520, -7405, -1660), (-4840, 2372, 8429)), 1, 6, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0206 : BasePool := (.leaf ⟨((-9515, 2632, 1624),
    (-280, 4499, -8932), (-3080, -8540, -4205)), 1, 6, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0207 : BasePool := (.node gPool8p21_pool21Part0205
    gPool8p21_pool21Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0208 : BasePool := (.leaf ⟨((-9205, 560,
    -3880), (560, -9613, -2716), (-3880, -2716, 8813)), 1, 6, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0209 : BasePool := (.leaf ⟨((-1715, -6272,
    -7604), (-4480, -6379, 6272), (-8780, 4480, -1715)), 1, 6, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0210 : BasePool := (.node gPool8p21_pool21Part0208
    gPool8p21_pool21Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0211 : BasePool := (.node gPool8p21_pool21Part0207
    gPool8p21_pool21Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0212 : BasePool := (.leaf ⟨((4147, 6496, 6380), (-8896,
    1397, 4360), (1940, -7480, 6355)), 2, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0213 : BasePool := (.leaf ⟨((4795,
    8260, -2980), (-8468, 3451, -4060), (-2324, 4468, 8645)), 2, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0214 : BasePool := (.node gPool8p21_pool21Part0212
    gPool8p21_pool21Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0215 : BasePool := (.leaf ⟨((-8075, -5600, 1880), (-3968,
    7501, 5300), (-4376, 3532, -8275)), 2, 1, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0216 : BasePool := (.leaf ⟨((-2387, -9716, -40), (5684,
    -1363, -8120), (7880, -1960, 5845)), 2, 1, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0217 : BasePool := (.node gPool8p21_pool21Part0215
    gPool8p21_pool21Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0218 : BasePool := (.node gPool8p21_pool21Part0214
    gPool8p21_pool21Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0219 : BasePool := (.node gPool8p21_pool21Part0211
    gPool8p21_pool21Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0220 : BasePool := (.node gPool8p21_pool21Part0204
    gPool8p21_pool21Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0221 : BasePool := (.leaf ⟨((5075, 200, 8620), (2552,
    -9589,
    -1280), (8236, 2848, -4915)),
    2, 1, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0222 : BasePool := (.leaf ⟨((-7829, -3872, 4880), (1120,
    6835, 7220), (-6128, 6196, -4915)), 2, 1,
    6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0223 : BasePool := (.node gPool8p21_pool21Part0221
    gPool8p21_pool21Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0224 : BasePool := (.leaf ⟨((-3277, -8236, -4640),
    (-8236,
    77, 5680), (-4640, 5680, -6805)), 2, 1,
    10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0225 : BasePool := (.leaf ⟨((-9221, -2828, 2660), (2660,
    -9595, -980), (2828, -196, 9595)), 2, 1, 14,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0226 : BasePool := (.node gPool8p21_pool21Part0224
    gPool8p21_pool21Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0227 : BasePool := (.node gPool8p21_pool21Part0223
    gPool8p21_pool21Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0228 : BasePool := (.leaf ⟨((-1133, -1544, -9820),
    (-9544,
    2933, 640), (2780, 9440, -1805)),
    2, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0229 : BasePool := (.leaf ⟨((-5965, 4880, -6380), (7888,
    2059, -5800), (-1516, -8488, -5075)), 2,
    1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0230 : BasePool := (.node gPool8p21_pool21Part0228
    gPool8p21_pool21Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0231 : BasePool := (.leaf ⟨((5485, 7780, 3080), (7708,
    -6131, 1760), (3256, 1408, -9355)), 2,
    1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0232 : BasePool := (.leaf ⟨((-1805, -8240, -5380), (7888,
    2059, -5800), (5884, -5288, 6125)), 2, 1,
    15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0233 : BasePool := (.node gPool8p21_pool21Part0231
    gPool8p21_pool21Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0234 : BasePool := (.node gPool8p21_pool21Part0230
    gPool8p21_pool21Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0235 : BasePool := (.node gPool8p21_pool21Part0227
    gPool8p21_pool21Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0236 : BasePool := (.leaf ⟨((5971, 6328, 4940), (3880,
    3115,
    -8680), (-7028,
    7096, -595)), 2, 1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0237 : BasePool := (.leaf ⟨((4595, 2960, 8380), (-8848,
    2411, 4000), (-836, -9248,
    3725)), 2, 1, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0238 : BasePool := (.node gPool8p21_pool21Part0236
    gPool8p21_pool21Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0239 : BasePool := (.leaf ⟨((-9613, -784, -2660), (784,
    8437, -5320), (2660,
    -5320, -8045)), 2, 1, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0240 : BasePool := (.leaf ⟨((-3115, -6520, -6920), (472,
    -7379, 6740), (-9496,
    1772, 2605)), 2, 1, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0241 : BasePool := (.node gPool8p21_pool21Part0239
    gPool8p21_pool21Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0242 : BasePool := (.node gPool8p21_pool21Part0238
    gPool8p21_pool21Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0243 : BasePool := (.leaf ⟨((-7021, 3080, -6428), (2072,
    9515,
    2296), (6820, 280, -7315)), 2, 2, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0244 : BasePool := (.leaf ⟨((8389, -4220, 3452), (-2548,
    -8635, -4364),
    (4820, 2780, -8315)), 2, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0245 : BasePool := (.node gPool8p21_pool21Part0243
    gPool8p21_pool21Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0246 : BasePool := (.leaf ⟨((725, 8120, 5800), (7384,
    3475,
    -5788),
    (-6712, 4700, -5741)), 2, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0247 : BasePool := (.leaf ⟨((-5387, 4360, -7216), (-6920,
    2605, 6740),
    (4816, 8620, 1613)), 2, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0248 : BasePool := (.node gPool8p21_pool21Part0246
    gPool8p21_pool21Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0249 : BasePool := (.node gPool8p21_pool21Part0245
    gPool8p21_pool21Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0250 : BasePool := (.node gPool8p21_pool21Part0242
    gPool8p21_pool21Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0251 : BasePool := (.node gPool8p21_pool21Part0235
    gPool8p21_pool21Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0252 : BasePool := (.node gPool8p21_pool21Part0220
    gPool8p21_pool21Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0253 : BasePool := (.node gPool8p21_pool21Part0189
    gPool8p21_pool21Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0254 : BasePool := (.node gPool8p21_pool21Part0126
    gPool8p21_pool21Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0255 : BasePool := (.leaf ⟨((8435, -2980, 4480), (3164,
    9485, 352), (-4352, 1120, 8939)), 2, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0256 : BasePool := (.leaf ⟨((-9293, 1420, -3424), (-3700,
    -2995, 8800), (224, 9440, 3307)), 2, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0257 : BasePool := (.node gPool8p21_pool21Part0255
    gPool8p21_pool21Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0258 : BasePool := (.leaf ⟨((9589, -1760, -2248), (2752,
    7795, 5636), (760, -6020, 7955)), 2, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0259 : BasePool := (.leaf ⟨((-7483, -1060, 6556), (6380,
    1595, 7540), (-1844, 9820, -517)), 2, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0260 : BasePool := (.node gPool8p21_pool21Part0258
    gPool8p21_pool21Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0261 : BasePool := (.node gPool8p21_pool21Part0257
    gPool8p21_pool21Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0262 : BasePool := (.leaf ⟨((6587, -2980, 6916), (4940,
    8645, -980), (-5684, 4060, 7163)), 2, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0263 : BasePool := (.leaf ⟨((-3115, 1880, -9320), (4616,
    -8275, -3212), (-8312, -5300, 1709)), 2, 2, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0264 : BasePool := (.node gPool8p21_pool21Part0262
    gPool8p21_pool21Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0265 : BasePool := (.leaf ⟨((4595, -3280, 8260), (-7216,
    -6805, 1312), (5188, -6560, -5491)), 2, 2, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0266 : BasePool := (.leaf ⟨((2549, 8600, 4432), (-7832,
    4525, -4276), (-5680, -2380, 7885)), 2, 2, 14,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0267 : BasePool := (.node gPool8p21_pool21Part0265
    gPool8p21_pool21Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0268 : BasePool := (.node gPool8p21_pool21Part0264
    gPool8p21_pool21Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0269 : BasePool := (.node gPool8p21_pool21Part0261
    gPool8p21_pool21Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0270 : BasePool := (.leaf ⟨((-7213, -6700, -1784),
    (-4820,
    2995, 8240), (-4984,
    6800, -5387)), 2, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0271 : BasePool := (.leaf ⟨((-3917, 4960, -7756), (8000,
    6005, -200), (4556, -6280,
    -6317)), 2, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0272 : BasePool := (.node gPool8p21_pool21Part0270
    gPool8p21_pool21Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0273 : BasePool := (.leaf ⟨((-5365, -2320, -8120), (944,
    9395, -3308), (8392,
    -2540, -4819)), 2, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0274 : BasePool := (.leaf ⟨((-9787, -2020, 484), (-1420,
    4805, -8660), (1516,
    -8540, -4987)), 2, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0275 : BasePool := (.node gPool8p21_pool21Part0273
    gPool8p21_pool21Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0276 : BasePool := (.node gPool8p21_pool21Part0272
    gPool8p21_pool21Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0277 : BasePool := (.leaf ⟨((-7237, -6700, 1684), (3620,
    -5755,
    -7340), (5884, -4700, 6587)), 2, 2, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0278 : BasePool := (.leaf ⟨((3245, 5720, 7540), (-9464,
    2005, 2552),
    (-52, -7960, 6061)), 2, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0279 : BasePool := (.node gPool8p21_pool21Part0277
    gPool8p21_pool21Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0280 : BasePool := (.leaf ⟨((4309, 6280, 6488), (-8488,
    365,
    5284),
    (3080, -7780, 5485)), 2, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0281 : BasePool := (.leaf ⟨((9779, 1760, -1172), (-928,
    8555, 5104), (1900,
    -4880, 8525)), 2, 3, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0282 : BasePool := (.node gPool8p21_pool21Part0280
    gPool8p21_pool21Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0283 : BasePool := (.node gPool8p21_pool21Part0279
    gPool8p21_pool21Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0284 : BasePool := (.node gPool8p21_pool21Part0276
    gPool8p21_pool21Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0285 : BasePool := (.node gPool8p21_pool21Part0269
    gPool8p21_pool21Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0286 : BasePool := (.leaf ⟨((-9197, 580, 3896),
    (-1340, 8845, -4480), (-3704, -4640, -8053)), 2, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0287 : BasePool := (.leaf ⟨((6061, 3700, -7048),
    (-5452, -4525, -7064), (-5800, 8120, -725)), 2, 3, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0288 : BasePool := (.node gPool8p21_pool21Part0286
    gPool8p21_pool21Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0289 : BasePool := (.leaf ⟨((-4525, -2380,
    -8600), (8716, -3245, -3688), (-1912, -9160, 3541)), 2, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0290 : BasePool := (.leaf ⟨((6283, -4040,
    6656), (6520, 7405, -1660), (-4256, 5380, 7283)), 2, 3, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0291 : BasePool := (.node gPool8p21_pool21Part0289
    gPool8p21_pool21Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0292 : BasePool := (.node gPool8p21_pool21Part0288
    gPool8p21_pool21Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0293 : BasePool := (.leaf ⟨((-5965, 6380, -4880), (-1516,
    5075, 8488), (7888, 5800, -2059)), 2, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0294 : BasePool := (.leaf ⟨((-1715, -8780, -4480),
    (-7604,
    -1715, 6272), (-6272, 4480, -6379)), 2, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0295 : BasePool := (.node gPool8p21_pool21Part0293
    gPool8p21_pool21Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0296 : BasePool := (.leaf ⟨((5165, -4180, 7480), (3476,
    9005, 2632), (-7832, 1240, 6101)), 2, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0297 : BasePool := (.leaf ⟨((-6835, -1120, -7220), (4864,
    -8075, -3352), (-5452, -5800, 6061)), 2, 3, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0298 : BasePool := (.node gPool8p21_pool21Part0296
    gPool8p21_pool21Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0299 : BasePool := (.node gPool8p21_pool21Part0295
    gPool8p21_pool21Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0300 : BasePool := (.node gPool8p21_pool21Part0292
    gPool8p21_pool21Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0301 : BasePool := (.leaf ⟨((3091, -260, 9512), (9412,
    1555,
    -3016), (-1400, 9880, 725)), 2, 3, 12,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0302 : BasePool := (.leaf ⟨((6157, -2660, 7424), (7580,
    4595, -4640), (-2176, 8480, 4843)), 2, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0303 : BasePool := (.node gPool8p21_pool21Part0301
    gPool8p21_pool21Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0304 : BasePool := (.leaf ⟨((8845, 4480, 1340), (1856,
    -5995, 7792), (4292, -6640, -6131)), 2, 3, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0305 : BasePool := (.leaf ⟨((-5165, 7480, -4180), (1144,
    -4235, -8992), (-8492, -5120, 1331)), 2, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0306 : BasePool := (.node gPool8p21_pool21Part0304
    gPool8p21_pool21Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0307 : BasePool := (.node gPool8p21_pool21Part0303
    gPool8p21_pool21Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0308 : BasePool := (.leaf ⟨((4027, 9100, -1036), (2660,
    -2245, -9380), (-8764, 3500, -3323)), 2, 3,
    16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0309 : BasePool := (.leaf ⟨((-9845, -1280, -1240), (-224,
    7795, -6268), (1768, -6140, -7699)), 2, 3, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0310 : BasePool := (.node gPool8p21_pool21Part0308
    gPool8p21_pool21Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0311 : BasePool := (.leaf ⟨((-9211, 1100, 3748), (1252,
    9925, 164), (-3700, 620, -9275)), 2, 3, 18,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0312 : BasePool := (.leaf ⟨((7955, 6020, 760), (5636,
    -7795,
    2752), (2248, -1760, -9589)), 2, 3, 19,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0313 : BasePool := (.node gPool8p21_pool21Part0311
    gPool8p21_pool21Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0314 : BasePool := (.node gPool8p21_pool21Part0310
    gPool8p21_pool21Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0315 : BasePool := (.node gPool8p21_pool21Part0307
    gPool8p21_pool21Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0316 : BasePool := (.node gPool8p21_pool21Part0300
    gPool8p21_pool21Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0317 : BasePool := (.node gPool8p21_pool21Part0285
    gPool8p21_pool21Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0318 : BasePool := (.leaf ⟨((-3269, -6860, -6508),
    (-7292,
    -2555,
    6356), (-6020, 6820, -4165)), 2, 3, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0319 : BasePool := (.leaf ⟨((6931, 1240, -7108), (-7192,
    395,
    -6944), (-580, 9920, 1165)), 2, 3, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0320 : BasePool := (.node gPool8p21_pool21Part0318
    gPool8p21_pool21Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0321 : BasePool := (.leaf ⟨((5755, 1420, 8060), (5116,
    -8315,
    -2188), (6388, 5380, -5509)), 2, 3, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0322 : BasePool := (.leaf ⟨((7163, -4060, -5684), (-6860,
    -2555,
    -6820), (1316, 8780, -4613)), 2, 3, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0323 : BasePool := (.node gPool8p21_pool21Part0321
    gPool8p21_pool21Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0324 : BasePool := (.node gPool8p21_pool21Part0320
    gPool8p21_pool21Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0325 : BasePool := (.leaf ⟨((10003, -200, -4),
    (-200, -9995, -400), (4, 400, -9997)), 2, 3, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0326 : BasePool := (.leaf ⟨((4211, 7652, -4880), (2020,
    -6035, -7720), (-8848, 2264, -4085)), 2, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0327 : BasePool := (.node gPool8p21_pool21Part0325
    gPool8p21_pool21Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0328 : BasePool := (.leaf ⟨((-5683, 5744, -5900),
    (944, -6667, -7400), (-8180, -4760, 3245)), 2, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0329 : BasePool := (.leaf ⟨((-9019, 4292, 580), (1900,
    5125, -8380), (-3892, -7444, -5435)), 2, 4, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0330 : BasePool := (.node gPool8p21_pool21Part0328
    gPool8p21_pool21Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0331 : BasePool := (.node gPool8p21_pool21Part0327
    gPool8p21_pool21Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0332 : BasePool := (.node gPool8p21_pool21Part0324
    gPool8p21_pool21Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0333 : BasePool := (.leaf ⟨((-9995,
    -440, 80), (328, -8429, -5380), (304, -5372, 8435)), 2, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0334 : BasePool := (.leaf ⟨((-9787, -484,
    2020), (-1516, -4987, -8540), (1420, -8660, 4805)), 2, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0335 : BasePool := (.node gPool8p21_pool21Part0333
    gPool8p21_pool21Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0336 : BasePool := (.leaf ⟨((8525,
    -5200, -620), (2192, 4619, -8600), (4756, 7192, 5075)), 2, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0337 : BasePool := (.leaf ⟨((-6413, -6416,
    4220), (-2384, -3563, -9040), (7300, -6800, 755)), 2, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0338 : BasePool := (.node gPool8p21_pool21Part0336
    gPool8p21_pool21Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0339 : BasePool := (.node gPool8p21_pool21Part0335
    gPool8p21_pool21Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0340 : BasePool := (.leaf ⟨((-5381, 1708, -8260), (-6020,
    6085, 5180), (5908, 7756, -2245)), 2, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0341 : BasePool := (.leaf ⟨((-3475, 4700, -8120), (-5468,
    -8051, -2320), (-7624, 3632, 5365)), 2, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0342 : BasePool := (.node gPool8p21_pool21Part0340
    gPool8p21_pool21Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0343 : BasePool := (.leaf ⟨((-8525, -1100, 5120), (-4532,
    6451, -6160), (-2624, -7568, -5995)), 2, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0344 : BasePool := (.leaf ⟨((4027, 8764, 2660), (1036,
    -3323, 9380), (9100, -3500, -2245)), 2, 4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0345 : BasePool := (.node gPool8p21_pool21Part0343
    gPool8p21_pool21Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0346 : BasePool := (.node gPool8p21_pool21Part0342
    gPool8p21_pool21Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0347 : BasePool := (.node gPool8p21_pool21Part0339
    gPool8p21_pool21Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0348 : BasePool := (.node gPool8p21_pool21Part0332
    gPool8p21_pool21Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0349 : BasePool := (.leaf ⟨((-7483, 1844, -6380), (-6556,
    -517, 7540), (1060, 9820,
    1595)), 2, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0350 : BasePool := (.leaf ⟨((6587, -6916, 2980), (5684,
    7163, 4060), (-4940, -980, 8645)),
    2, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0351 : BasePool := (.node gPool8p21_pool21Part0349
    gPool8p21_pool21Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0352 : BasePool := (.leaf ⟨((-7685, -4220, 4820), (5452,
    -8261, 1460), (3364, 3748,
    8645)), 2, 4, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0353 : BasePool := (.leaf ⟨((-5387, 7216, -4360), (-4816,
    1613, 8620), (6920, 6740,
    2605)), 2, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0354 : BasePool := (.node gPool8p21_pool21Part0352
    gPool8p21_pool21Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0355 : BasePool := (.node gPool8p21_pool21Part0351
    gPool8p21_pool21Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0356 : BasePool := (.leaf ⟨((-5075, -7700, -3880), (8468,
    -5299, -560),
    (-1624, -3568, 9205)), 2, 4, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0357 : BasePool := (.leaf ⟨((-13, 7484, 6640), (-316,
    -6637,
    7480), (10000,
    -200, 245)), 2, 4, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0358 : BasePool := (.node gPool8p21_pool21Part0356
    gPool8p21_pool21Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0359 : BasePool := (.leaf ⟨((-8275, 200, 5620), (-5368,
    2699, -8000), (-1676,
    -9632, -2125)), 2, 4, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0360 : BasePool := (.leaf ⟨((9995, 200, 400), (-440,
    2797,
    9596), (80, -9604,
    2803)), 2, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0361 : BasePool := (.node gPool8p21_pool21Part0359
    gPool8p21_pool21Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0362 : BasePool := (.node gPool8p21_pool21Part0358
    gPool8p21_pool21Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0363 : BasePool := (.node gPool8p21_pool21Part0355
    gPool8p21_pool21Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0364 : BasePool := (.leaf ⟨((3595, -2072, 9104), (-7960,
    -5779,
    1828), (4880, -7900, -3725)), 2, 5, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0365 : BasePool := (.leaf ⟨((-9275, -3644, -892), (-620,
    3835,
    -9220), (3700, -8492, -3781)), 2, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0366 : BasePool := (.node gPool8p21_pool21Part0364
    gPool8p21_pool21Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0367 : BasePool := (.leaf ⟨((3595, 8680, 3440), (6040,
    -4973, 6236), (7120, -164, -7027)), 2, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0368 : BasePool := (.leaf ⟨((8555, -5104, 928), (-4880,
    -8525,
    -1900), (1760, 1172, -9779)), 2, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0369 : BasePool := (.node gPool8p21_pool21Part0367
    gPool8p21_pool21Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0370 : BasePool := (.node gPool8p21_pool21Part0366
    gPool8p21_pool21Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0371 : BasePool := (.leaf ⟨((4595, -5188, 7216),
    (8260, 5491, -1312), (-3280, 6560, 6805)), 2, 5, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0372 : BasePool := (.leaf ⟨((-8645, 3364, -3748), (4820,
    7685, -4220), (1460, -5452, -8261)), 2, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0373 : BasePool := (.node gPool8p21_pool21Part0371
    gPool8p21_pool21Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0374 : BasePool := (.leaf ⟨((-5435, -1652, -8236),
    (-8380, 389, 5452), (-580, 9860, -1595)), 2, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0375 : BasePool := (.leaf ⟨((-3445, -3832, -8576),
    (-4040,
    8851, -2332), (8480, 2660, -4595)), 2, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0376 : BasePool := (.node gPool8p21_pool21Part0374
    gPool8p21_pool21Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0377 : BasePool := (.node gPool8p21_pool21Part0373
    gPool8p21_pool21Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0378 : BasePool := (.node gPool8p21_pool21Part0370
    gPool8p21_pool21Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0379 : BasePool := (.node gPool8p21_pool21Part0363
    gPool8p21_pool21Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0380 : BasePool := (.node gPool8p21_pool21Part0348
    gPool8p21_pool21Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0381 : BasePool := (.node gPool8p21_pool21Part0317
    gPool8p21_pool21Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0382 : BasePool := (.leaf ⟨((-3205, -2020, -9260),
    (-7220,
    6853, 1004), (6140, 7004, -3653)), 2, 5, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0383 : BasePool := (.leaf ⟨((-1595, -6380, -7540), (1060,
    7483, -6556), (9820, -1844, -517)), 2, 5, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0384 : BasePool := (.node gPool8p21_pool21Part0382
    gPool8p21_pool21Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0385 : BasePool := (.leaf ⟨((395, 6944, 7192), (-9920,
    1165,
    -580), (-1240, -7108, 6931)), 2, 5, 15,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0386 : BasePool := (.leaf ⟨((595, 7096, 7028), (-8680,
    -3115, 3880), (4940, -6328, 5971)), 2, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0387 : BasePool := (.node gPool8p21_pool21Part0385
    gPool8p21_pool21Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0388 : BasePool := (.node gPool8p21_pool21Part0384
    gPool8p21_pool21Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0389 : BasePool := (.leaf ⟨((-4165, -8452, 3364), (-8180,
    1861, -5452), (3980, -5020, -7685)), 2,
    5, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0390 : BasePool := (.leaf ⟨((-8525, 5104, 1172), (-4880,
    -8555, 1760), (1900, 928, 9779)), 2, 5, 21,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0391 : BasePool := (.node gPool8p21_pool21Part0389
    gPool8p21_pool21Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0392 : BasePool := (.leaf ⟨((7315, -4004, 5528), (-6820,
    -3955, 6160), (-280, -8272, -5621)), 2, 5,
    22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0393 : BasePool := (.leaf ⟨((-3725, -9248, 836), (4000,
    -2411, -8848), (8380, -2960, 4595)), 2, 5, 22,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0394 : BasePool := (.node gPool8p21_pool21Part0392
    gPool8p21_pool21Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0395 : BasePool := (.node gPool8p21_pool21Part0391
    gPool8p21_pool21Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0396 : BasePool := (.node gPool8p21_pool21Part0388
    gPool8p21_pool21Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0397 : BasePool := (.leaf ⟨((8525, -5044, 1408), (-3380,
    -3245, 8840), (-4000,
    -8008, -4469)), 2, 5, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0398 : BasePool := (.leaf ⟨((-8555, -1520, -4960), (2320,
    -9677, -1036), (-4640,
    -2036, 8627)), 2, 5, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0399 : BasePool := (.node gPool8p21_pool21Part0397
    gPool8p21_pool21Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0400 : BasePool := (.leaf ⟨((2125, -1676, 9632), (5620,
    8275, 200), (-8000,
    5368, 2699)), 2, 5, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0401 : BasePool := (.leaf ⟨((8645, 1724, 4732), (980,
    8645,
    -4940), (-4940, 4732,
    7301)), 2, 5, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0402 : BasePool := (.node gPool8p21_pool21Part0400
    gPool8p21_pool21Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0403 : BasePool := (.node gPool8p21_pool21Part0399
    gPool8p21_pool21Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0404 : BasePool := (.leaf ⟨((6835, 3436, -6448), (620,
    8525,
    5200), (7280,
    -3952, 5611)), 2, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0405 : BasePool := (.leaf ⟨((9005, 3500, -2600), (20,
    5933,
    8056), (4360, -7256,
    5333)), 2, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0406 : BasePool := (.node gPool8p21_pool21Part0404
    gPool8p21_pool21Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0407 : BasePool := (.leaf ⟨((2555, 1340, 9580), (9460,
    1723,
    -2764), (-2020, 9764,
    -827)), 2, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0408 : BasePool := (.leaf ⟨((8645, 980, -4940), (-4060,
    7163, -5684), (2980, 6916, 6587)),
    2, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0409 : BasePool := (.node gPool8p21_pool21Part0407
    gPool8p21_pool21Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0410 : BasePool := (.node gPool8p21_pool21Part0406
    gPool8p21_pool21Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0411 : BasePool := (.node gPool8p21_pool21Part0403
    gPool8p21_pool21Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0412 : BasePool := (.node gPool8p21_pool21Part0396
    gPool8p21_pool21Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0413 : BasePool := (.leaf ⟨((1165, 5536, 8252), (8480,
    -4885,
    2080), (5180, 6752, -5261)), 2, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0414 : BasePool := (.leaf ⟨((9205, -3920, -40), (3920,
    9203,
    196),
    (-40, -196, 10003)), 2, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0415 : BasePool := (.node gPool8p21_pool21Part0413
    gPool8p21_pool21Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0416 : BasePool := (.leaf ⟨((-2995, -6016, -7412),
    (-1280,
    -7445,
    6560), (-9460, 2912, 1459)), 2, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0417 : BasePool := (.leaf ⟨((5435, 7052, 4564), (-3620,
    -2939, 8852),
    (7580, -6460, 955)), 2, 6, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0418 : BasePool := (.node gPool8p21_pool21Part0416
    gPool8p21_pool21Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0419 : BasePool := (.node gPool8p21_pool21Part0415
    gPool8p21_pool21Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0420 : BasePool := (.leaf ⟨((-6085, -7756, 1708), (-5180,
    2245, -8260), (6020, -5908, -5381)), 2, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0421 : BasePool := (.leaf ⟨((9355, -2552, -2464), (440,
    -6061,
    7948), (-3520, -7540, -5555)), 2, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0422 : BasePool := (.node gPool8p21_pool21Part0420
    gPool8p21_pool21Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0423 : BasePool := (.leaf ⟨((-5995, -400, -8000), (6640,
    -5837, -4684), (-4480, -8116, 3763)), 2, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0424 : BasePool := (.leaf ⟨((-3595, -7792, -5144), (3440,
    4019, -8492), (8680, -4820, 1235)), 2, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0425 : BasePool := (.node gPool8p21_pool21Part0423
    gPool8p21_pool21Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0426 : BasePool := (.node gPool8p21_pool21Part0422
    gPool8p21_pool21Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0427 : BasePool := (.node gPool8p21_pool21Part0419
    gPool8p21_pool21Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0428 : BasePool := (.leaf ⟨((-7405,
    5240, -4220), (-1880, -7637, -6184), (-6460, -3784, 6637)), 2, 6, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0429 : BasePool := (.leaf ⟨((-8845,
    1616, -4388), (2320, -6635, -7120), (-4060, -7312, 5491)), 2, 6, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0430 : BasePool := (.node gPool8p21_pool21Part0428
    gPool8p21_pool21Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0431 : BasePool := (.leaf ⟨((4165, 8932, 1724), (-8780,
    3451, 3332), (2380, -2900, 9275)), 2, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0432 : BasePool := (.leaf ⟨((-3205, -6196, -7172), (580,
    -7685, 6380), (-9460, 1628, 2821)), 2, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0433 : BasePool := (.node gPool8p21_pool21Part0431
    gPool8p21_pool21Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0434 : BasePool := (.node gPool8p21_pool21Part0430
    gPool8p21_pool21Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0435 : BasePool := (.leaf ⟨((-8525, 304, 5228), (-4880,
    -4085, -7720), (1900, -9128, 3629)), 2, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0436 : BasePool := (.leaf ⟨((-5845, -5128, -6296),
    (-4840,
    8429, -2372), (6520, 1660, -7405)), 2, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0437 : BasePool := (.node gPool8p21_pool21Part0435
    gPool8p21_pool21Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0438 : BasePool := (.leaf ⟨((2995, 6700, 6800), (-4820,
    7213, -4984), (-8240, -1784, 5387)), 2, 6, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0439 : BasePool := (.leaf ⟨((8005, -2708, -5356), (4060,
    9019, 1508), (4420, -3380, 8315)), 2, 6, 20,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0440 : BasePool := (.node gPool8p21_pool21Part0438
    gPool8p21_pool21Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0441 : BasePool := (.node gPool8p21_pool21Part0437
    gPool8p21_pool21Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0442 : BasePool := (.node gPool8p21_pool21Part0434
    gPool8p21_pool21Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0443 : BasePool := (.node gPool8p21_pool21Part0427
    gPool8p21_pool21Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0444 : BasePool := (.node gPool8p21_pool21Part0412
    gPool8p21_pool21Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0445 : BasePool := (.leaf ⟨((5555, 7340, -3920), (-6740,
    6733,
    3056), (4880, 944, 8683)), 2, 6, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0446 : BasePool := (.leaf ⟨((-755, -4700, -8800), (9820,
    -1907, 176),
    (-1760, -8624, 4757)), 2, 6, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0447 : BasePool := (.node gPool8p21_pool21Part0445
    gPool8p21_pool21Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0448 : BasePool := (.leaf ⟨((9395, -2764, -2048), (-3380,
    -8525,
    -4000), (-640, 4448, -8939)), 2, 6, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0449 : BasePool := (.leaf ⟨((-9395, -3308, 944), (2540,
    -4819,
    8392), (-2320, 8120, 5365)), 2, 6, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0450 : BasePool := (.node gPool8p21_pool21Part0448
    gPool8p21_pool21Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0451 : BasePool := (.node gPool8p21_pool21Part0447
    gPool8p21_pool21Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0452 : BasePool := (.leaf ⟨((5837, 3916, -7120),
    (-3916, 9037, 1760), (7120, 1760, 6805)), 3, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0453 : BasePool := (.leaf ⟨((5947, 4796, 6460), (4204,
    4997, -7580), (-6860, 7220, 955)), 3, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0454 : BasePool := (.node gPool8p21_pool21Part0452
    gPool8p21_pool21Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0455 : BasePool := (.leaf ⟨((-9965, 680, 580), (872,
    8821, 4640), (-196, 4672, -8845)), 3, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0456 : BasePool := (.leaf ⟨((-8435, -2980, 4480), (3292,
    3731,
    8680), (-4256, 8792, -2165)), 3, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0457 : BasePool := (.node gPool8p21_pool21Part0455
    gPool8p21_pool21Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0458 : BasePool := (.node gPool8p21_pool21Part0454
    gPool8p21_pool21Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0459 : BasePool := (.node gPool8p21_pool21Part0451
    gPool8p21_pool21Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0460 : BasePool := (.leaf ⟨((9613, -2716,
    -560), (2716, 8813, 3880), (-560, -3880, 9205)), 3, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0461 : BasePool := (.leaf ⟨((3115, 6920, 6520),
    (-3112, -5741, 7580), (8984, -4388, 365)), 3, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0462 : BasePool := (.node gPool8p21_pool21Part0460
    gPool8p21_pool21Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0463 : BasePool := (.leaf ⟨((9331, -2992, 2020),
    (-3280, -9365, 1280), (1508, -1856, -9715)), 3, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0464 : BasePool := (.leaf ⟨((-5365, -8120, -2320),
    (-1352, 3539, -9260), (8336, -4652, -2995)), 3, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0465 : BasePool := (.node gPool8p21_pool21Part0463
    gPool8p21_pool21Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0466 : BasePool := (.node gPool8p21_pool21Part0462
    gPool8p21_pool21Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0467 : BasePool := (.leaf ⟨((-5491,
    1312, -8260), (6560, 6805, -3280), (5188, -7216, -4595)), 3, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0468 : BasePool := (.leaf ⟨((-9709,
    -2312, -700), (-1960, 5845, 7880), (-1412, 7784, -6125)), 3, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0469 : BasePool := (.node gPool8p21_pool21Part0467
    gPool8p21_pool21Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0470 : BasePool := (.leaf ⟨((7405, 5240, -4220), (6728,
    -5771, 4640), (-4, -6272, -7795)), 3, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0471 : BasePool := (.leaf ⟨((8627, 1036, -4960), (2036,
    -9677, 1520), (-4640, -2320, -8555)), 3, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0472 : BasePool := (.node gPool8p21_pool21Part0470
    gPool8p21_pool21Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0473 : BasePool := (.node gPool8p21_pool21Part0469
    gPool8p21_pool21Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0474 : BasePool := (.node gPool8p21_pool21Part0466
    gPool8p21_pool21Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0475 : BasePool := (.node gPool8p21_pool21Part0459
    gPool8p21_pool21Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0476 : BasePool := (.leaf ⟨((-6149, -2332, 7540), (7700,
    325, 6380), (-1732, 9724, 1595)),
    3, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0477 : BasePool := (.leaf ⟨((-9589, -2552, 1280), (-200,
    5075, 8620), (-2848, 8236, -4915)), 3, 1,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0478 : BasePool := (.node gPool8p21_pool21Part0476
    gPool8p21_pool21Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0479 : BasePool := (.leaf ⟨((-4885, -8480, -2080),
    (-8032,
    5299, -2740), (3424, 332, -9395)), 3,
    1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0480 : BasePool := (.leaf ⟨((-5387, -4816, -6920), (7216,
    1613, -6740), (4360, -8620, 2605)), 3, 1,
    15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0481 : BasePool := (.node gPool8p21_pool21Part0479
    gPool8p21_pool21Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0482 : BasePool := (.node gPool8p21_pool21Part0478
    gPool8p21_pool21Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0483 : BasePool := (.leaf ⟨((7829, 5872, -2080), (6160,
    -7795, 1180), (-928, -2204,
    -9715)), 3, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0484 : BasePool := (.leaf ⟨((-979, -6572, -7480), (-7340,
    5555, -3920), (6728, 5104,
    -5365)), 3, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0485 : BasePool := (.node gPool8p21_pool21Part0483
    gPool8p21_pool21Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0486 : BasePool := (.leaf ⟨((7531, -592, -6560), (-3760,
    7795, -5020), (5408,
    6244, 5645)), 3, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0487 : BasePool := (.leaf ⟨((5971, 7028, 3880), (-4940,
    -595, 8680), (6328, -7096,
    3115)), 3, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0488 : BasePool := (.node gPool8p21_pool21Part0486
    gPool8p21_pool21Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0489 : BasePool := (.node gPool8p21_pool21Part0485
    gPool8p21_pool21Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0490 : BasePool := (.node gPool8p21_pool21Part0482
    gPool8p21_pool21Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0491 : BasePool := (.leaf ⟨((-7403, -1504, -6560),
    (-6496,
    4147,
    6380), (1760, 8980, -4045)), 3, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0492 : BasePool := (.leaf ⟨((-8683, -944, 4880), (3056,
    6733, 6740),
    (-3920, 7340, -5555)), 3, 1, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0493 : BasePool := (.node gPool8p21_pool21Part0491
    gPool8p21_pool21Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0494 : BasePool := (.leaf ⟨((-6125, -5800, 5380), (5288,
    2059,
    8240), (-5884, 7888, 1805)), 3, 1, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0495 : BasePool := (.leaf ⟨((1555, 8840, 4420), (-1768,
    4651, -8680),
    (-9724, 568, 2285)), 3, 1, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0496 : BasePool := (.node gPool8p21_pool21Part0494
    gPool8p21_pool21Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0497 : BasePool := (.node gPool8p21_pool21Part0493
    gPool8p21_pool21Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0498 : BasePool := (.leaf ⟨((7795, 1760, -6020), (-2752,
    9589, -760), (5636, 2248, 7955)), 3, 1, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0499 : BasePool := (.leaf ⟨((8275, 5300, -1880), (-3212,
    1709,
    -9320), (-4616, 8312, 3115)), 3, 1, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0500 : BasePool := (.node gPool8p21_pool21Part0498
    gPool8p21_pool21Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0501 : BasePool := (.leaf ⟨((-8917, -1256, -4360), (3256,
    -8467, -4220), (-3160, -5180, 7955)), 3, 1, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0502 : BasePool := (.leaf ⟨((-6061, 5452, -5800), (-7220,
    -6835, 1120), (-3352, 4864, 8075)), 3, 1, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0503 : BasePool := (.node gPool8p21_pool21Part0501
    gPool8p21_pool21Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0504 : BasePool := (.node gPool8p21_pool21Part0500
    gPool8p21_pool21Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0505 : BasePool := (.node gPool8p21_pool21Part0497
    gPool8p21_pool21Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0506 : BasePool := (.node gPool8p21_pool21Part0490
    gPool8p21_pool21Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0507 : BasePool := (.node gPool8p21_pool21Part0475
    gPool8p21_pool21Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0508 : BasePool := (.node gPool8p21_pool21Part0444
    gPool8p21_pool21Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0509 : BasePool := (.node gPool8p21_pool21Part0381
    gPool8p21_pool21Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p21_pool21Part0510 : BasePool := (.node gPool8p21_pool21Part0254
    gPool8p21_pool21Part0509)

/-- Generated certificate root. -/
noncomputable def pool21 : BasePool := gPool8p21_pool21Part0510

theorem pool21_ok : poolValid 23 29 dirs23 dirs29 pool21 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
