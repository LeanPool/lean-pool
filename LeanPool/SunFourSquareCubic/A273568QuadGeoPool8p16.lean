/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p16 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool16` for the quad geo pool8p16 case. -/
noncomputable abbrev gPool8p16_pool16Part0000 : BasePool := (.leaf ⟨((903, -9270, -3654), (-1746,
    3465, -9222), (9810, 1470, -1305)), 0, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0001 : BasePool := (.leaf ⟨((-1305, 5130, 8490), (-9918,
    -825,
    -1026), (174, -8550, 5193)), 0, 3, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0002 : BasePool := (.node gPool8p16_pool16Part0000
    gPool8p16_pool16Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0003 : BasePool := (.leaf ⟨((-1305, -9870, 990), (9222,
    -1575, -3546), (3654, 450, 9303)), 0, 3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0004 : BasePool := (.leaf ⟨((5481, -7710, -3258), (6090,
    6345,
    -4770), (5742, 630, 8169)), 0, 3, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0005 : BasePool := (.node gPool8p16_pool16Part0003
    gPool8p16_pool16Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0006 : BasePool := (.node gPool8p16_pool16Part0002
    gPool8p16_pool16Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0007 : BasePool := (.leaf ⟨((-3753, 6570, -6546),
    (-9054, -1065, 4122), (2010, 7470, 6345)), 0, 3, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0008 : BasePool := (.leaf ⟨((-855, 2790, -9570),
    (-6786, 6873, 2610), (7302, 6714, 1305)), 0, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0009 : BasePool := (.node gPool8p16_pool16Part0007
    gPool8p16_pool16Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0010 : BasePool := (.leaf ⟨((-7335, -6570,
    -1770), (-6786, 6873, 2610), (-498, 3114, -9495)), 0, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0011 : BasePool := (.leaf ⟨((-729, -9678,
    2430), (-9978, 729, -90), (-90, -2430, -9705)), 0, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0012 : BasePool := (.node gPool8p16_pool16Part0010
    gPool8p16_pool16Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0013 : BasePool := (.node gPool8p16_pool16Part0009
    gPool8p16_pool16Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0014 : BasePool := (.node gPool8p16_pool16Part0006
    gPool8p16_pool16Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0015 : BasePool := (.leaf ⟨((5145, -1890, -8370), (-3510,
    -9369, -42), (-7830, 2958, -5481)), 0, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0016 : BasePool := (.leaf ⟨((-3255, -9450, -450), (-5310,
    1431, 8358), (-7830, 2958, -5481)), 0, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0017 : BasePool := (.node gPool8p16_pool16Part0015
    gPool8p16_pool16Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0018 : BasePool := (.leaf ⟨((-1305, 9918, 174), (8730,
    1065,
    4770), (4710, 774, -8793)), 0, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0019 : BasePool := (.leaf ⟨((-5895, -2682, -7626), (7470,
    -5415, -3870), (-3090, -7974, 5193)), 0, 5, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0020 : BasePool := (.node gPool8p16_pool16Part0018
    gPool8p16_pool16Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0021 : BasePool := (.node gPool8p16_pool16Part0017
    gPool8p16_pool16Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0022 : BasePool := (.leaf ⟨((1305, 9198, 3714), (7830,
    -3255, 5310), (6090, 2214, -7623)), 0, 5, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0023 : BasePool := (.leaf ⟨((-1305, -6714, 7302), (-2610,
    -6873, -6786), (9570, -2790, -855)), 0, 6, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0024 : BasePool := (.node gPool8p16_pool16Part0022
    gPool8p16_pool16Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0025 : BasePool := (.leaf ⟨((-5655, -6786, 4698), (-7290,
    6777, 1014), (-3870, -2850, -8775)), 0, 6, 8,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0026 : BasePool := (.leaf ⟨((-9225, -2094, -3258), (150,
    8217, -5706), (3870, -5310, -7545)), 0, 6, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0027 : BasePool := (.node gPool8p16_pool16Part0025
    gPool8p16_pool16Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0028 : BasePool := (.node gPool8p16_pool16Part0024
    gPool8p16_pool16Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0029 : BasePool := (.node gPool8p16_pool16Part0021
    gPool8p16_pool16Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0030 : BasePool := (.node gPool8p16_pool16Part0014
    gPool8p16_pool16Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0031 : BasePool := (.leaf ⟨((2995, -1280, 9460), (-6016,
    7445, 2912),
    (-7412, -6560, 1459)), 1, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0032 : BasePool := (.leaf ⟨((365, 3620, 9320), (-356,
    9325,
    -3608), (-9992,
    -200, 469)), 1, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0033 : BasePool := (.node gPool8p16_pool16Part0031
    gPool8p16_pool16Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0034 : BasePool := (.leaf ⟨((4915, -7220, -4880), (6196,
    6835, -3872), (6128,
    -1120, 7829)), 1, 2, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0035 : BasePool := (.leaf ⟨((-5645, -80, 8260), (2864,
    9365,
    2048), (-7748, 3520,
    -5261)), 1, 3, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0036 : BasePool := (.node gPool8p16_pool16Part0034
    gPool8p16_pool16Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0037 : BasePool := (.node gPool8p16_pool16Part0033
    gPool8p16_pool16Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0038 : BasePool := (.leaf ⟨((-1421, 8320, -5372), (-928,
    -5515, -8296),
    (-9860, -680, 1555)), 1, 3, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0039 : BasePool := (.leaf ⟨((5435, -580, -8380), (-3892,
    -9019, -1900),
    (-7444, 4292, -5125)), 1, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0040 : BasePool := (.node gPool8p16_pool16Part0038
    gPool8p16_pool16Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0041 : BasePool := (.leaf ⟨((-7379, -5228, -4280), (-620,
    6835,
    -7280), (6728, -5104, -5365)), 1, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0042 : BasePool := (.leaf ⟨((-4595, -4928, 7396), (-4640,
    -5771,
    -6728), (7580, -6520, 365)), 1, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0043 : BasePool := (.node gPool8p16_pool16Part0041
    gPool8p16_pool16Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0044 : BasePool := (.node gPool8p16_pool16Part0040
    gPool8p16_pool16Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0045 : BasePool := (.node gPool8p16_pool16Part0037
    gPool8p16_pool16Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0046 : BasePool := (.leaf ⟨((245, 7880,
    -6160), (-9800, -1043, -1724), (-2000, 6076, 7693)), 1, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0047 : BasePool := (.leaf ⟨((2125, -9632,
    -1676), (8000, 2699, -5368), (5620, -200, 8275)), 1, 5, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0048 : BasePool := (.node gPool8p16_pool16Part0046
    gPool8p16_pool16Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0049 : BasePool := (.leaf ⟨((1901, -9800,
    668), (-232, -725, -9976), (9820, 1880, -365)), 3, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0050 : BasePool := (.leaf ⟨((1267, -4060, -9056),
    (-8540, 4205, -3080), (5056, 8120, -2933)), 3, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0051 : BasePool := (.node gPool8p16_pool16Part0049
    gPool8p16_pool16Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0052 : BasePool := (.node gPool8p16_pool16Part0048
    gPool8p16_pool16Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0053 : BasePool := (.leaf ⟨((2677, 9320,
    2464), (9640, -2605, -620), (64, 2540, -9677)), 3, 3, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0054 : BasePool := (.leaf ⟨((-7885, 1504, 5972),
    (-6080, -3445, -7160), (980, -9272, 3629)), 3, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0055 : BasePool := (.node gPool8p16_pool16Part0053
    gPool8p16_pool16Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0056 : BasePool := (.leaf ⟨((755, -9860, 1520),
    (-7300, 493, 6824), (-6800, -1624, -7157)), 3, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0057 : BasePool := (.leaf ⟨((2005, 200, -9800), (-5720,
    8147, -1004), (7960, 5804, 1747)), 3, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0058 : BasePool := (.node gPool8p16_pool16Part0056
    gPool8p16_pool16Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0059 : BasePool := (.node gPool8p16_pool16Part0055
    gPool8p16_pool16Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0060 : BasePool := (.node gPool8p16_pool16Part0052
    gPool8p16_pool16Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0061 : BasePool := (.node gPool8p16_pool16Part0045
    gPool8p16_pool16Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0062 : BasePool := (.node gPool8p16_pool16Part0030
    gPool8p16_pool16Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0063 : BasePool := (.leaf ⟨((-3835, -7748, 5036), (-8980,
    4411, -52), (-2180, -4540, -8645)), 3, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0064 : BasePool := (.leaf ⟨((3605, -5840, 7280), (7280,
    6643, 1724), (-5840, 4676, 6643)), 3, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0065 : BasePool := (.node gPool8p16_pool16Part0063
    gPool8p16_pool16Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0066 : BasePool := (.leaf ⟨((2675, -9104, -3172), (-7120,
    -4085, 5720), (-6500, 728, -7571)), 3, 5, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0067 : BasePool := (.leaf ⟨((-685, 1420, 9880), (-9484,
    2995, -1088), (-3112, -9440, 1141)), 4, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0068 : BasePool := (.node gPool8p16_pool16Part0066
    gPool8p16_pool16Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0069 : BasePool := (.node gPool8p16_pool16Part0065
    gPool8p16_pool16Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0070 : BasePool := (.leaf ⟨((7795, 1280, 6140), (224,
    -9845,
    1768), (6268, -1240, -7699)), 4, 3,
    13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0071 : BasePool := (.leaf ⟨((-1715, -9580, -2320), (8852,
    -461, -4640), (4336, -2848, 8555)), 4, 4, 1,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0072 : BasePool := (.node gPool8p16_pool16Part0070
    gPool8p16_pool16Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0073 : BasePool := (.leaf ⟨((5075, -7700, 3880), (812,
    4909,
    8680), (-8584, -4088, 3115)), 4, 4, 1,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0074 : BasePool := (.leaf ⟨((3851, 8632, 3280), (-200,
    -3475, 9380), (9232, -3676, -1165)), 4, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0075 : BasePool := (.node gPool8p16_pool16Part0073
    gPool8p16_pool16Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0076 : BasePool := (.node gPool8p16_pool16Part0072
    gPool8p16_pool16Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0077 : BasePool := (.node gPool8p16_pool16Part0069
    gPool8p16_pool16Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0078 : BasePool := (.leaf ⟨((-6349, 5332, -5600), (-2900,
    5075, 8120), (7168, 6776, -1675)),
    4, 4, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0079 : BasePool := (.leaf ⟨((-8845, -4292, -1856), (4540,
    -6931, -5608), (1120, -5800, 8075)), 4,
    5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0080 : BasePool := (.node gPool8p16_pool16Part0078
    gPool8p16_pool16Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0081 : BasePool := (.leaf ⟨((-9395, -1516, -3088), (20,
    -9005, 4360), (-3440, 4088, 8459)), 4,
    5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0082 : BasePool := (.leaf ⟨((4805, 2020, -8540), (1420,
    -9787, -1516), (-8660, -484, -4987)), 4, 5,
    19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0083 : BasePool := (.node gPool8p16_pool16Part0081
    gPool8p16_pool16Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0084 : BasePool := (.node gPool8p16_pool16Part0080
    gPool8p16_pool16Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0085 : BasePool := (.leaf ⟨((-725, -7384, -6712), (8120,
    3475, -4700), (5800, -5788,
    5741)), 4, 5, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0086 : BasePool := (.leaf ⟨((-595, -9908, -1256), (-1460,
    1331, -9808), (9880, -400,
    -1525)), 4, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0087 : BasePool := (.node gPool8p16_pool16Part0085
    gPool8p16_pool16Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0088 : BasePool := (.leaf ⟨((9715, 2384, 188), (2320,
    -9205,
    -3160), (-580, 3112,
    -9491)), 4, 6, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0089 : BasePool := (.leaf ⟨((-755, -8572, -5104), (9860,
    -1421, 928), (-1520, -4960,
    8555)), 4, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0090 : BasePool := (.node gPool8p16_pool16Part0088
    gPool8p16_pool16Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0091 : BasePool := (.node gPool8p16_pool16Part0087
    gPool8p16_pool16Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0092 : BasePool := (.node gPool8p16_pool16Part0084
    gPool8p16_pool16Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0093 : BasePool := (.node gPool8p16_pool16Part0077
    gPool8p16_pool16Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0094 : BasePool := (.leaf ⟨((3335, -1334, 9338), (6670,
    7337, -1334), (-6670, 6670, 3335)), 3, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0095 : BasePool := (.leaf ⟨((-7245, 5520, -4140), (0,
    -6003,
    -8004), (-6900, -5796, 4347)), 0, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0096 : BasePool := (.node gPool8p16_pool16Part0094
    gPool8p16_pool16Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0097 : BasePool := (.leaf ⟨((7245, 0, 6900), (-5520,
    -6003,
    5796), (4140, -8004, -4347)), 0, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0098 : BasePool := (.leaf ⟨((725, 8120, -5800), (-3016,
    -5365, -7888),
    (-9512, 2320, 2059)), 1, 2, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0099 : BasePool := (.node gPool8p16_pool16Part0097
    gPool8p16_pool16Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0100 : BasePool := (.node gPool8p16_pool16Part0096
    gPool8p16_pool16Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0101 : BasePool := (.leaf ⟨((5037, 8280, -2484), (-8280,
    3795, -4140), (-2484, 4140, 8763)), 0, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0102 : BasePool := (.leaf ⟨((7337, -3910, -5566), (1334,
    8855,
    -4462), (6670, 2530, 7015)), 1, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0103 : BasePool := (.node gPool8p16_pool16Part0101
    gPool8p16_pool16Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0104 : BasePool := (.leaf ⟨((3445, 2080, 9160), (8480,
    -4885,
    -2080), (4040, 8480, -3445)), 1, 0, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0105 : BasePool := (.leaf ⟨((-2995, -1420, 9440), (4820,
    8315,
    2780), (-8240, 5380, -1805)), 1, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0106 : BasePool := (.node gPool8p16_pool16Part0104
    gPool8p16_pool16Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0107 : BasePool := (.node gPool8p16_pool16Part0103
    gPool8p16_pool16Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0108 : BasePool := (.node gPool8p16_pool16Part0100
    gPool8p16_pool16Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0109 : BasePool := (.leaf ⟨((-4165, 1180,
    9020), (-6020, -7795, -1760), (6820, -6160, 3955)), 3, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0110 : BasePool := (.leaf ⟨((725, 5800, -8120),
    (1880, -8075, -5600), (-9800, -1120, -1675)), 4, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0111 : BasePool := (.node gPool8p16_pool16Part0109
    gPool8p16_pool16Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0112 : BasePool := (.leaf ⟨((2985, 3870,
    -8730), (-6930, -5415, -4770), (-6570, 7470, 1065)), 0, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0113 : BasePool := (.leaf ⟨((-6355, 4360,
    -6380), (6040, 7955, -580), (4820, -4220, -7685)), 4, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0114 : BasePool := (.node gPool8p16_pool16Part0112
    gPool8p16_pool16Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0115 : BasePool := (.node gPool8p16_pool16Part0111
    gPool8p16_pool16Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0116 : BasePool := (.leaf ⟨((6805, 1760, -7120), (4640,
    -8555, 2320), (-5680, -4880, -6635)), 4, 0, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0117 : BasePool := (.leaf ⟨((-6955, -680, -7160), (-5720,
    -5515, 6080), (-4360, 8320, 3445)), 4, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0118 : BasePool := (.node gPool8p16_pool16Part0116
    gPool8p16_pool16Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0119 : BasePool := (.leaf ⟨((-1805, -5380, 8240), (-2780,
    8315, 4820), (-9440, -1420, -2995)), 4, 0, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0120 : BasePool := (.leaf ⟨((5817, 3150, 7506), (4806,
    -8775, -42), (6570, 3630, -6615)), 0, 2, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0121 : BasePool := (.node gPool8p16_pool16Part0119
    gPool8p16_pool16Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0122 : BasePool := (.node gPool8p16_pool16Part0118
    gPool8p16_pool16Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0123 : BasePool := (.node gPool8p16_pool16Part0115
    gPool8p16_pool16Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0124 : BasePool := (.node gPool8p16_pool16Part0108
    gPool8p16_pool16Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0125 : BasePool := (.node gPool8p16_pool16Part0093
    gPool8p16_pool16Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0126 : BasePool := (.node gPool8p16_pool16Part0062
    gPool8p16_pool16Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0127 : BasePool := (.leaf ⟨((-7143, 2790, 6426), (1026,
    9495, -2982),
    (-6930, -1470, -7065)), 0, 2, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0128 : BasePool := (.leaf ⟨((231, 8190, 5742), (6570,
    -4455,
    6090), (7542,
    3630, -5481)), 0, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0129 : BasePool := (.node gPool8p16_pool16Part0127
    gPool8p16_pool16Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0130 : BasePool := (.leaf ⟨((-3177, -3714, -8730), (-150,
    9225, -3870),
    (9486, -1098, -2985)), 0, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0131 : BasePool := (.leaf ⟨((7047, 1554, -6930), (-6090,
    6345, -4770),
    (3654, 7578, 5415)), 0, 4, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0132 : BasePool := (.node gPool8p16_pool16Part0130
    gPool8p16_pool16Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0133 : BasePool := (.node gPool8p16_pool16Part0129
    gPool8p16_pool16Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0134 : BasePool := (.leaf ⟨((-2745, -990, 9570), (4950,
    -8679, 522), (8250, 4878, 2871)), 0, 6, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0135 : BasePool := (.leaf ⟨((6395, -532, 7676), (-6460,
    5051,
    5732), (-4180, -8620, 2885)), 1, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0136 : BasePool := (.node gPool8p16_pool16Part0134
    gPool8p16_pool16Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0137 : BasePool := (.leaf ⟨((-8845, 2960, 3620), (2320,
    -3947, 8896), (4060, 8704, 2803)), 1, 6, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0138 : BasePool := (.leaf ⟨((3595, -560, -9320), (-4880,
    -8627,
    -1364), (-7960, 5036, -3373)), 1, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0139 : BasePool := (.node gPool8p16_pool16Part0137
    gPool8p16_pool16Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0140 : BasePool := (.node gPool8p16_pool16Part0136
    gPool8p16_pool16Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0141 : BasePool := (.node gPool8p16_pool16Part0133
    gPool8p16_pool16Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0142 : BasePool := (.leaf ⟨((-9491, -580,
    3112), (188, 9715, 2384), (-3160, 2320, -9205)), 3, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0143 : BasePool := (.leaf ⟨((8075, 1120, -5800),
    (-4864, 6835, -5452), (3352, 7220, 6061)), 3, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0144 : BasePool := (.node gPool8p16_pool16Part0142
    gPool8p16_pool16Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0145 : BasePool := (.leaf ⟨((-1453, -3380,
    -9304), (9100, 3245, -2600), (3896, -8840, 2603)), 3, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0146 : BasePool := (.leaf ⟨((-2165, -4480, 8680),
    (4256, -8435, -3292), (8792, 2980, 3731)), 3, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0147 : BasePool := (.node gPool8p16_pool16Part0145
    gPool8p16_pool16Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0148 : BasePool := (.node gPool8p16_pool16Part0144
    gPool8p16_pool16Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0149 : BasePool := (.leaf ⟨((5075,
    -7880, -3500), (1624, -3115, 9368), (-8468, -5320, -301)), 4, 3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0150 : BasePool := (.leaf ⟨((-3795,
    -8280, -4140), (-8280, 1035, 5520), (-4140, 5520, -7245)), 0, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0151 : BasePool := (.node gPool8p16_pool16Part0149
    gPool8p16_pool16Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0152 : BasePool := (.leaf ⟨((8809, -230, 4738), (-1610,
    -9545, 2530), (4462, -2990, -8441)), 1, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0153 : BasePool := (.leaf ⟨((-5625, 630, -8250), (-18,
    9975,
    774), (8274, 450, -5607)), 0, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0154 : BasePool := (.node gPool8p16_pool16Part0152
    gPool8p16_pool16Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0155 : BasePool := (.node gPool8p16_pool16Part0151
    gPool8p16_pool16Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0156 : BasePool := (.node gPool8p16_pool16Part0148
    gPool8p16_pool16Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0157 : BasePool := (.node gPool8p16_pool16Part0141
    gPool8p16_pool16Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0158 : BasePool := (.leaf ⟨((-873, -9870, -1386), (-9786,
    585, 1998), (-1890, 1530, -9705)), 0, 3,
    7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0159 : BasePool := (.leaf ⟨((1575, -8370, -5250), (-6282,
    3255, -7074), (7626, 4410, -4743)), 0, 3, 10,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0160 : BasePool := (.node gPool8p16_pool16Part0158
    gPool8p16_pool16Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0161 : BasePool := (.leaf ⟨((-297, -9654, 2610), (5790,
    -2295, -7830), (8154, 1278, 5655)), 0, 4,
    24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0162 : BasePool := (.leaf ⟨((3335, 9338, -1334), (-6670,
    3335, 6670), (6670, -1334, 7337)), 2, 6, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0163 : BasePool := (.node gPool8p16_pool16Part0161
    gPool8p16_pool16Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0164 : BasePool := (.node gPool8p16_pool16Part0160
    gPool8p16_pool16Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0165 : BasePool := (.leaf ⟨((-8901, -4140, -1932),
    (-1932,
    7245, -6624), (4140, -5520,
    -7245)), 0, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0166 : BasePool := (.leaf ⟨((9715, -2320, 580), (2320,
    8555,
    -4640), (580, 4640, 8845)),
    3, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0167 : BasePool := (.node gPool8p16_pool16Part0165
    gPool8p16_pool16Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0168 : BasePool := (.leaf ⟨((-4025, -7130, 5750), (4370,
    4025, 8050), (-8050, 5750, 1495)),
    2, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0169 : BasePool := (.leaf ⟨((-7015, -230, -7130), (6670,
    3335, -6670), (2530, -9430, -2185)), 4, 0,
    0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0170 : BasePool := (.node gPool8p16_pool16Part0168
    gPool8p16_pool16Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0171 : BasePool := (.node gPool8p16_pool16Part0167
    gPool8p16_pool16Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0172 : BasePool := (.node gPool8p16_pool16Part0164
    gPool8p16_pool16Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0173 : BasePool := (.leaf ⟨((-8845, -4640, -580), (-3248,
    6989, -6380), (3364,
    -5452, -7685)), 3, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0174 : BasePool := (.leaf ⟨((493, 9976, 580), (-1624,
    -493,
    9860), (9860, -580,
    1595)), 1, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0175 : BasePool := (.node gPool8p16_pool16Part0173
    gPool8p16_pool16Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0176 : BasePool := (.leaf ⟨((9225, -1350, 3630), (150,
    9495,
    3150), (-3870, -2850,
    8775)), 0, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0177 : BasePool := (.leaf ⟨((2985, 6570, -6930), (8730,
    1065, 4770), (3870, -7470,
    -5415)), 0, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0178 : BasePool := (.node gPool8p16_pool16Part0176
    gPool8p16_pool16Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0179 : BasePool := (.node gPool8p16_pool16Part0175
    gPool8p16_pool16Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0180 : BasePool := (.leaf ⟨((-9995, 80, -440), (-80,
    9365,
    3520), (440,
    3520, -9355)), 3, 0, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0181 : BasePool := (.leaf ⟨((-4887, -8490, -2034), (-66,
    -2295, 9738), (-8730, 4770,
    1065)), 0, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0182 : BasePool := (.node gPool8p16_pool16Part0180
    gPool8p16_pool16Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0183 : BasePool := (.leaf ⟨((-6345, 5130, -5790), (162,
    7575, 6534), (7734, 4050,
    -4887)), 0, 3, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0184 : BasePool := (.leaf ⟨((8361, -4698, 2850), (-5202,
    -8439, 1350), (1770, -2610,
    -9495)), 0, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0185 : BasePool := (.node gPool8p16_pool16Part0183
    gPool8p16_pool16Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0186 : BasePool := (.node gPool8p16_pool16Part0182
    gPool8p16_pool16Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0187 : BasePool := (.node gPool8p16_pool16Part0179
    gPool8p16_pool16Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0188 : BasePool := (.node gPool8p16_pool16Part0172
    gPool8p16_pool16Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0189 : BasePool := (.node gPool8p16_pool16Part0157
    gPool8p16_pool16Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0190 : BasePool := (.leaf ⟨((-7445, -6560, -1280),
    (6560, -6805, -3280), (1280, -3280, 9365)), 1, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0191 : BasePool := (.leaf ⟨((-5755, -3700, 7300),
    (-6700, -2995, -6800), (4700, -8800, -755)), 2, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0192 : BasePool := (.node gPool8p16_pool16Part0190
    gPool8p16_pool16Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0193 : BasePool := (.leaf ⟨((-4795, -6940,
    5380), (8260, -5645, 80), (2980, 4480, 8435)), 2, 0, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0194 : BasePool := (.leaf ⟨((9275, 620, 3700),
    (2900, 5075, -8120), (-2380, 8600, 4525)), 2, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0195 : BasePool := (.node gPool8p16_pool16Part0193
    gPool8p16_pool16Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0196 : BasePool := (.node gPool8p16_pool16Part0192
    gPool8p16_pool16Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0197 : BasePool := (.leaf ⟨((-6355,
    -340, 7720), (1940, 9605, 2020), (-7480, 2780, -6035)), 2, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0198 : BasePool := (.leaf ⟨((-4805, -2020,
    -8540), (7780, -5485, -3080), (-4060, -8120, 4205)), 3, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0199 : BasePool := (.node gPool8p16_pool16Part0197
    gPool8p16_pool16Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0200 : BasePool := (.leaf ⟨((-7435,
    6280, -2320), (6520, 6005, -4640), (-1520, -4960, -8555)), 3, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0201 : BasePool := (.leaf ⟨((4045, 6560,
    6380), (-8240, 5645, -580), (-3980, -5020, 7685)), 4, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0202 : BasePool := (.node gPool8p16_pool16Part0200
    gPool8p16_pool16Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0203 : BasePool := (.node gPool8p16_pool16Part0199
    gPool8p16_pool16Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0204 : BasePool := (.node gPool8p16_pool16Part0196
    gPool8p16_pool16Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0205 : BasePool := (.leaf ⟨((6615, -6570, 3630), (2142,
    -2985, -9306), (7194, 6930, -567)), 0, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0206 : BasePool := (.leaf ⟨((1929, 8910, -4122), (4950,
    2745, 8250), (8478, -3630, -3879)), 0, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0207 : BasePool := (.node gPool8p16_pool16Part0205
    gPool8p16_pool16Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0208 : BasePool := (.leaf ⟨((3753, -2010, -9054), (6546,
    -6345, 4122), (-6570, -7470, -1065)), 0, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0209 : BasePool := (.leaf ⟨((-6201, 7830, -582), (7470,
    5655, -3510), (-2418, -2610, -9351)), 0, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0210 : BasePool := (.node gPool8p16_pool16Part0208
    gPool8p16_pool16Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0211 : BasePool := (.node gPool8p16_pool16Part0207
    gPool8p16_pool16Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0212 : BasePool := (.leaf ⟨((-7911, 3930, 4698), (-5790,
    -2295, -7830), (-1998, -8910, 4089)), 0, 3, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0213 : BasePool := (.leaf ⟨((9495, 630, 3090), (-738,
    9975,
    234), (-3066, -450, 9513)), 0, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0214 : BasePool := (.node gPool8p16_pool16Part0212
    gPool8p16_pool16Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0215 : BasePool := (.leaf ⟨((4887, 7734, -4050), (-5790,
    6345, 5130), (6534, -162, 7575)), 0, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0216 : BasePool := (.leaf ⟨((-6345, -6546, -4122), (2010,
    3753, -9054), (7470, -6570, -1065)), 0, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0217 : BasePool := (.node gPool8p16_pool16Part0215
    gPool8p16_pool16Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0218 : BasePool := (.node gPool8p16_pool16Part0214
    gPool8p16_pool16Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0219 : BasePool := (.node gPool8p16_pool16Part0211
    gPool8p16_pool16Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0220 : BasePool := (.node gPool8p16_pool16Part0204
    gPool8p16_pool16Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0221 : BasePool := (.leaf ⟨((-6345, -5130, 5790), (-7470,
    6009, -2862), (-2010,
    -6138, -7641)), 0, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0222 : BasePool := (.leaf ⟨((-5995, -4480, 6640), (-5120,
    -4235, -7480), (6160,
    -7880, 245)), 2, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0223 : BasePool := (.node gPool8p16_pool16Part0221
    gPool8p16_pool16Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0224 : BasePool := (.leaf ⟨((1555, -260, -9880), (-8060,
    5755, -1420), (5720,
    8180, 685)), 2, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0225 : BasePool := (.leaf ⟨((-8525, -4880, -1900),
    (-4000,
    3725, 8380), (-3380, 7900,
    -5125)), 2, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0226 : BasePool := (.node gPool8p16_pool16Part0224
    gPool8p16_pool16Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0227 : BasePool := (.node gPool8p16_pool16Part0223
    gPool8p16_pool16Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0228 : BasePool := (.leaf ⟨((-595, -1460, -9880), (-4940,
    8645, -980),
    (8680, 4820, -1235)), 3, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0229 : BasePool := (.leaf ⟨((-5755, 3700, -7300), (6700,
    -2995, -6800),
    (-4700, -8800, -755)), 3, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0230 : BasePool := (.node gPool8p16_pool16Part0228
    gPool8p16_pool16Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0231 : BasePool := (.leaf ⟨((1805, 9820, 640), (9220,
    -1915,
    3380),
    (3440, -20, -9395)), 4, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0232 : BasePool := (.leaf ⟨((4165, 8780, -2380), (-3980,
    -595, -9160), (-8180,
    4760, 3245)), 4, 0, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0233 : BasePool := (.node gPool8p16_pool16Part0231
    gPool8p16_pool16Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0234 : BasePool := (.node gPool8p16_pool16Part0230
    gPool8p16_pool16Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0235 : BasePool := (.node gPool8p16_pool16Part0227
    gPool8p16_pool16Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0236 : BasePool := (.leaf ⟨((-5645, 80, -8260), (4480,
    8435,
    -2980), (6940, -5380, -4795)), 4, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0237 : BasePool := (.leaf ⟨((6805, 4640, -5680), (-1760,
    8555,
    4880), (7120, -2320, 6635)), 4, 0, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0238 : BasePool := (.node gPool8p16_pool16Part0236
    gPool8p16_pool16Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0239 : BasePool := (.leaf ⟨((6009, 7470, -2862), (5130,
    -6345,
    -5790), (-6138, 2010, -7641)), 0, 3, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0240 : BasePool := (.leaf ⟨((5463, 8166, 1890), (5250,
    -1575,
    -8370), (-6534, 5562, -5145)), 0, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0241 : BasePool := (.node gPool8p16_pool16Part0239
    gPool8p16_pool16Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0242 : BasePool := (.node gPool8p16_pool16Part0238
    gPool8p16_pool16Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0243 : BasePool := (.leaf ⟨((7929, 378, 6090),
    (5922, 1929, -7830), (-1470, 9810, 1305)), 0, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0244 : BasePool := (.leaf ⟨((9225, -1350, -3630), (-3186,
    -7977, -5130), (-2202, 5886, -7785)), 0, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0245 : BasePool := (.node gPool8p16_pool16Part0243
    gPool8p16_pool16Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0246 : BasePool := (.leaf ⟨((3609, -162, -9330),
    (9162, 1959, 3510), (1770, -9810, 855)), 0, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0247 : BasePool := (.leaf ⟨((-3225, 7182, 6174), (630,
    -6345, 7710), (9450, 2874, 1593)), 0, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0248 : BasePool := (.node gPool8p16_pool16Part0246
    gPool8p16_pool16Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0249 : BasePool := (.node gPool8p16_pool16Part0245
    gPool8p16_pool16Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0250 : BasePool := (.node gPool8p16_pool16Part0242
    gPool8p16_pool16Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0251 : BasePool := (.node gPool8p16_pool16Part0235
    gPool8p16_pool16Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0252 : BasePool := (.node gPool8p16_pool16Part0220
    gPool8p16_pool16Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0253 : BasePool := (.node gPool8p16_pool16Part0189
    gPool8p16_pool16Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0254 : BasePool := (.node gPool8p16_pool16Part0126
    gPool8p16_pool16Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0255 : BasePool := (.leaf ⟨((7065, 6426, 2982), (6930,
    -7143, -1026), (1470, 2790, -9495)), 0, 6,
    1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0256 : BasePool := (.leaf ⟨((-7335, 2754, -6222), (-1530,
    8247, 5454), (6630, 4950, -5625)), 0, 6, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0257 : BasePool := (.node gPool8p16_pool16Part0255
    gPool8p16_pool16Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0258 : BasePool := (.leaf ⟨((8505, 5250, 450), (3930,
    -5751,
    -7182), (-3510, 6282, -6951)), 0, 6,
    23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0259 : BasePool := (.leaf ⟨((-755, -1520, -9860), (5104,
    -8555, 928), (-8572, -4960, 1421)), 1, 3, 9,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0260 : BasePool := (.node gPool8p16_pool16Part0258
    gPool8p16_pool16Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0261 : BasePool := (.node gPool8p16_pool16Part0257
    gPool8p16_pool16Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0262 : BasePool := (.leaf ⟨((-9293, 3424, 1420), (-224,
    3307, -9440), (-3700, -8800, -2995)),
    1, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0263 : BasePool := (.leaf ⟨((6587, -6916, -2980), (5684,
    7163, -4060), (4940, 980, 8645)), 1, 4, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0264 : BasePool := (.node gPool8p16_pool16Part0262
    gPool8p16_pool16Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0265 : BasePool := (.leaf ⟨((7405, 1660, 6520), (2372,
    8429,
    -4840), (-6296, 5128, 5845)), 1, 4, 10,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0266 : BasePool := (.leaf ⟨((8005, -2660, 5380), (-1100,
    -9467, -3044), (5900, 1844, -7867)), 1, 6, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0267 : BasePool := (.node gPool8p16_pool16Part0265
    gPool8p16_pool16Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0268 : BasePool := (.node gPool8p16_pool16Part0264
    gPool8p16_pool16Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0269 : BasePool := (.node gPool8p16_pool16Part0261
    gPool8p16_pool16Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0270 : BasePool := (.leaf ⟨((5645, -8260, 80), (580, 493,
    9976), (-8240, -5624,
    757)), 1, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0271 : BasePool := (.leaf ⟨((5965, -7148, 3664), (6380,
    6989, 3248), (-4880, 400, 8725)), 1,
    6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0272 : BasePool := (.node gPool8p16_pool16Part0270
    gPool8p16_pool16Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0273 : BasePool := (.leaf ⟨((-7795, 4220, -4640), (-4,
    -7405, -6728), (-6272, -5240, 5771)),
    2, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0274 : BasePool := (.leaf ⟨((7085, 4280, 5620), (3016,
    5365,
    -7888), (-6388, 7280, 2509)), 2, 3, 5,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0275 : BasePool := (.node gPool8p16_pool16Part0273
    gPool8p16_pool16Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0276 : BasePool := (.node gPool8p16_pool16Part0272
    gPool8p16_pool16Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0277 : BasePool := (.leaf ⟨((-6293, 2320, 7424), (6800,
    -2995, 6700), (3776, 9260, 307)), 2,
    3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0278 : BasePool := (.leaf ⟨((77, -9940, -1136), (9940,
    205,
    -1120), (1136, -1120, 9877)), 2, 3, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0279 : BasePool := (.node gPool8p16_pool16Part0277
    gPool8p16_pool16Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0280 : BasePool := (.leaf ⟨((133, -980, 9956), (2660,
    -9595,
    -980), (9644, 2660, 133)), 2, 3, 14,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0281 : BasePool := (.leaf ⟨((6085, -5180, 6020), (7756,
    2245, -5908), (1708, 8260, 5381)), 2, 3, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0282 : BasePool := (.node gPool8p16_pool16Part0280
    gPool8p16_pool16Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0283 : BasePool := (.node gPool8p16_pool16Part0279
    gPool8p16_pool16Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0284 : BasePool := (.node gPool8p16_pool16Part0276
    gPool8p16_pool16Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0285 : BasePool := (.node gPool8p16_pool16Part0269
    gPool8p16_pool16Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0286 : BasePool := (.leaf ⟨((-5491, 6560, 5188), (1312,
    6805, -7216),
    (-8260, -3280, -4595)), 2, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0287 : BasePool := (.leaf ⟨((-7675, -5380, -3500), (5524,
    -8315, 668),
    (-3268, -1420, 9349)), 2, 3, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0288 : BasePool := (.node gPool8p16_pool16Part0286
    gPool8p16_pool16Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0289 : BasePool := (.leaf ⟨((7435, 6520, 1520), (5624,
    -7315,
    3868), (3632, -2020, -9101)), 2, 3, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0290 : BasePool := (.leaf ⟨((-1715, 2320, -9580), (-9712,
    -2059,
    1240), (-1684, 9512, 2605)), 2, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0291 : BasePool := (.node gPool8p16_pool16Part0289
    gPool8p16_pool16Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0292 : BasePool := (.node gPool8p16_pool16Part0288
    gPool8p16_pool16Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0293 : BasePool := (.leaf ⟨((1069, -392, -9940),
    (-9800, 1675, -1120), (1708, 9856, -205)), 2, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0294 : BasePool := (.leaf ⟨((5075, 3500, -7880), (-812,
    -8909, -4480), (-8584, 2912, -4235)), 2, 4, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0295 : BasePool := (.node gPool8p16_pool16Part0293
    gPool8p16_pool16Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0296 : BasePool := (.leaf ⟨((4973, 6236, 6040), (164,
    -7027, 7120), (8680, -3440, -3595)), 2, 4, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0297 : BasePool := (.leaf ⟨((4411, -7748, -4540), (8980,
    3835, 2180), (52, -5036, 8645)), 2, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0298 : BasePool := (.node gPool8p16_pool16Part0296
    gPool8p16_pool16Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0299 : BasePool := (.node gPool8p16_pool16Part0295
    gPool8p16_pool16Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0300 : BasePool := (.node gPool8p16_pool16Part0292
    gPool8p16_pool16Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0301 : BasePool := (.leaf ⟨((9211, 1252,
    -3700), (-1100, 9925, 620), (3748, -164, 9275)), 2, 4, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0302 : BasePool := (.leaf ⟨((8275, 1880, -5300),
    (4616, 3115, 8312), (3212, -9320, 1709)), 3, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0303 : BasePool := (.node gPool8p16_pool16Part0301
    gPool8p16_pool16Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0304 : BasePool := (.leaf ⟨((4819, 8600, 1708),
    (5608, -1525, -8144), (-6740, 4880, -5555)), 3, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0305 : BasePool := (.leaf ⟨((5933, 8056, 20), (7256,
    -5333, -4360), (-3500, 2600, -9005)), 3, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0306 : BasePool := (.node gPool8p16_pool16Part0304
    gPool8p16_pool16Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0307 : BasePool := (.node gPool8p16_pool16Part0303
    gPool8p16_pool16Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0308 : BasePool := (.leaf ⟨((7685, -3980,
    -5020), (-4292, -9019, 580), (-4756, 1708, -8635)), 3, 4, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0309 : BasePool := (.leaf ⟨((3245, 7540,
    5720), (52, -6061, 7960), (9464, -2552, -2005)), 3, 4, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0310 : BasePool := (.node gPool8p16_pool16Part0308
    gPool8p16_pool16Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0311 : BasePool := (.leaf ⟨((5069, 8308,
    -2320), (3700, -4525, -8120), (-7792, 3256, -5365)), 3, 4, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0312 : BasePool := (.leaf ⟨((-6587, -1684,
    -7340), (-5884, 7237, 3620), (4700, 6700, -5755)), 3, 4, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0313 : BasePool := (.node gPool8p16_pool16Part0311
    gPool8p16_pool16Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0314 : BasePool := (.node gPool8p16_pool16Part0310
    gPool8p16_pool16Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0315 : BasePool := (.node gPool8p16_pool16Part0307
    gPool8p16_pool16Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0316 : BasePool := (.node gPool8p16_pool16Part0300
    gPool8p16_pool16Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0317 : BasePool := (.node gPool8p16_pool16Part0285
    gPool8p16_pool16Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0318 : BasePool := (.leaf ⟨((8845, -3760, -2780), (-3248,
    -661, -9440), (3364, 9248, -1805)), 3, 4,
    23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0319 : BasePool := (.leaf ⟨((-9005, -4180, 1240), (-3500,
    8627, 3664), (-2600, 2864, -9227)), 3, 6, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0320 : BasePool := (.node gPool8p16_pool16Part0318
    gPool8p16_pool16Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0321 : BasePool := (.leaf ⟨((-9365, 1856, 2992), (-1280,
    -9715, 2020), (3280, 1508, 9331)), 3, 6, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0322 : BasePool := (.leaf ⟨((-7637, 1880, -6184), (-5240,
    -7405, 4220), (-3784, 6460, 6637)), 4, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0323 : BasePool := (.node gPool8p16_pool16Part0321
    gPool8p16_pool16Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0324 : BasePool := (.node gPool8p16_pool16Part0320
    gPool8p16_pool16Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0325 : BasePool := (.leaf ⟨((-4651, -8840, 568), (1768,
    -1555, -9724), (8680, -4420, 2285)), 4, 3,
    17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0326 : BasePool := (.leaf ⟨((9715, -304, 2372), (2320,
    3605,
    -9040), (-580, 9328, 3571)), 4, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0327 : BasePool := (.node gPool8p16_pool16Part0325
    gPool8p16_pool16Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0328 : BasePool := (.leaf ⟨((9995, -200, 400), (440,
    2797,
    -9596), (80, 9604, 2803)), 4, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0329 : BasePool := (.leaf ⟨((-1595, -9860, 580), (-7540,
    1595, 6380), (-6380, 580, -7685)), 1, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0330 : BasePool := (.node gPool8p16_pool16Part0328
    gPool8p16_pool16Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0331 : BasePool := (.node gPool8p16_pool16Part0327
    gPool8p16_pool16Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0332 : BasePool := (.node gPool8p16_pool16Part0324
    gPool8p16_pool16Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0333 : BasePool := (.leaf ⟨((-1305, 6090, 7830), (-3654,
    7047, -6090), (-9222, -3654,
    1305)), 0, 4, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0334 : BasePool := (.leaf ⟨((5037, 2484, -8280), (2484,
    8763, 4140), (8280, -4140, 3795)),
    0, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0335 : BasePool := (.node gPool8p16_pool16Part0333
    gPool8p16_pool16Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0336 : BasePool := (.leaf ⟨((-5365, 3016, -7888), (-8120,
    725, 5800), (2320, 9512, 2059)),
    3, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0337 : BasePool := (.leaf ⟨((-8901, -1932, 4140), (4140,
    -7245, 5520), (1932, 6624, 7245)), 0, 4, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0338 : BasePool := (.node gPool8p16_pool16Part0336
    gPool8p16_pool16Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0339 : BasePool := (.node gPool8p16_pool16Part0335
    gPool8p16_pool16Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0340 : BasePool := (.leaf ⟨((-3335, -6670, 6670), (-5474,
    -4393, -7130), (7682, -6026,
    -2185)), 3, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0341 : BasePool := (.leaf ⟨((3795, 9108, 1656), (-4140,
    69,
    9108), (8280, -4140, 3795)),
    0, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0342 : BasePool := (.node gPool8p16_pool16Part0340
    gPool8p16_pool16Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0343 : BasePool := (.leaf ⟨((-1495, -7774, -6118), (2990,
    5543, -7774), (9430, -2990,
    1495)), 1, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0344 : BasePool := (.leaf ⟨((-4147, -5104, -7540),
    (-6496,
    -4147, 6380), (-6380, 7540,
    -1595)), 1, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0345 : BasePool := (.node gPool8p16_pool16Part0343
    gPool8p16_pool16Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0346 : BasePool := (.node gPool8p16_pool16Part0342
    gPool8p16_pool16Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0347 : BasePool := (.node gPool8p16_pool16Part0339
    gPool8p16_pool16Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0348 : BasePool := (.node gPool8p16_pool16Part0332
    gPool8p16_pool16Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0349 : BasePool := (.leaf ⟨((-8845, -4060, -2320), (-580,
    -3973, 9164), (-4640, 8236, 3277)), 1, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0350 : BasePool := (.leaf ⟨((6615, 6570, -3630), (-4470,
    7335,
    5130), (6030, -1770, 7785)), 0, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0351 : BasePool := (.node gPool8p16_pool16Part0349
    gPool8p16_pool16Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0352 : BasePool := (.leaf ⟨((-5655, -7290, 3870), (7830,
    -3255,
    5310), (-2610, 6030, 7545)), 0, 0, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0353 : BasePool := (.leaf ⟨((-6395, -7220, -2660),
    (-7220,
    4435,
    5320), (-2660, 5320, -8045)), 1, 0, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0354 : BasePool := (.node gPool8p16_pool16Part0352
    gPool8p16_pool16Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0355 : BasePool := (.node gPool8p16_pool16Part0351
    gPool8p16_pool16Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0356 : BasePool := (.leaf ⟨((-1235, 9880, -980),
    (8680, 595, -4940), (-4820, -1460, -8645)), 1, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0357 : BasePool := (.leaf ⟨((-3605, 7280, -5840),
    (2320, -5365, -8120), (-9040, -4280, 245)), 3, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0358 : BasePool := (.node gPool8p16_pool16Part0356
    gPool8p16_pool16Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0359 : BasePool := (.leaf ⟨((-7335, -4470,
    5130), (5358, 855, 8406), (-4194, 8910, 1767)), 0, 3, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0360 : BasePool := (.leaf ⟨((-9495, 630, -3090),
    (2010, -6345, -7470), (-2430, -7710, 5895)), 0, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0361 : BasePool := (.node gPool8p16_pool16Part0359
    gPool8p16_pool16Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0362 : BasePool := (.node gPool8p16_pool16Part0358
    gPool8p16_pool16Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0363 : BasePool := (.node gPool8p16_pool16Part0355
    gPool8p16_pool16Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0364 : BasePool := (.leaf ⟨((-7575, -5130, -4050),
    (-5130,
    825, 8550), (-4050, 8550, -3255)), 0, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0365 : BasePool := (.leaf ⟨((-3255, 8370, -4410), (1890,
    5145, 8370), (9270, 1890, -3255)), 0, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0366 : BasePool := (.node gPool8p16_pool16Part0364
    gPool8p16_pool16Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0367 : BasePool := (.leaf ⟨((-8505, -3930, -3510), (2790,
    2295, -9330), (4470, -8910, -855)), 0, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0368 : BasePool := (.leaf ⟨((-7575, 5130, -4050), (5130,
    825, -8550), (-4050, -8550, -3255)), 0, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0369 : BasePool := (.node gPool8p16_pool16Part0367
    gPool8p16_pool16Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0370 : BasePool := (.node gPool8p16_pool16Part0366
    gPool8p16_pool16Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0371 : BasePool := (.leaf ⟨((-5125, -5620, 6500), (-6700,
    -2125, -7120), (5380, -8000, -2675)), 1,
    0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0372 : BasePool := (.leaf ⟨((-3595, -7120, -6040), (4880,
    4085, -7720), (7960, -5720, 2005)), 1, 0, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0373 : BasePool := (.node gPool8p16_pool16Part0371
    gPool8p16_pool16Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0374 : BasePool := (.leaf ⟨((5645, 8240, 580), (-6560,
    4045,
    6380), (5020, -3980, 7685)), 2, 0, 10,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0375 : BasePool := (.leaf ⟨((-7885, 980, -6080), (2380,
    9595, -1540), (5680, -2660, -7795)), 2, 0, 18,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0376 : BasePool := (.node gPool8p16_pool16Part0374
    gPool8p16_pool16Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0377 : BasePool := (.node gPool8p16_pool16Part0373
    gPool8p16_pool16Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0378 : BasePool := (.node gPool8p16_pool16Part0370
    gPool8p16_pool16Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0379 : BasePool := (.node gPool8p16_pool16Part0363
    gPool8p16_pool16Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0380 : BasePool := (.node gPool8p16_pool16Part0348
    gPool8p16_pool16Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0381 : BasePool := (.node gPool8p16_pool16Part0317
    gPool8p16_pool16Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0382 : BasePool := (.leaf ⟨((1595, 9860, 580), (-9860,
    1555,
    680), (580, -680, 9965)), 2, 0, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0383 : BasePool := (.leaf ⟨((4205, 2660, 8680), (4060,
    8005,
    -4420),
    (-8120, 5380, 2285)), 2, 0, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0384 : BasePool := (.node gPool8p16_pool16Part0382
    gPool8p16_pool16Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0385 : BasePool := (.leaf ⟨((7685, 3980, 5020), (-6380,
    4045, 6560),
    (580, -8240, 5645)), 2, 0, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0386 : BasePool := (.leaf ⟨((1165, 9920, 580), (-1520,
    755,
    -9860), (-9820,
    1060, 1595)), 3, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0387 : BasePool := (.node gPool8p16_pool16Part0385
    gPool8p16_pool16Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0388 : BasePool := (.node gPool8p16_pool16Part0384
    gPool8p16_pool16Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0389 : BasePool := (.leaf ⟨((4525, 8120, 3700), (-8600,
    5075, -620),
    (-2380, -2900, 9275)), 3, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0390 : BasePool := (.leaf ⟨((825, -5130, -8550), (3762,
    -7785, 5034),
    (-9234, -3630, 1287)), 0, 3, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0391 : BasePool := (.node gPool8p16_pool16Part0389
    gPool8p16_pool16Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0392 : BasePool := (.leaf ⟨((6951, 450, 7182), (3510,
    8505,
    -3930),
    (-6282, 5250, 5751)), 0, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0393 : BasePool := (.leaf ⟨((1575, -8370, 5250), (-5562,
    -5145, -6534), (8166,
    -1890, -5463)), 0, 3, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0394 : BasePool := (.node gPool8p16_pool16Part0392
    gPool8p16_pool16Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0395 : BasePool := (.node gPool8p16_pool16Part0391
    gPool8p16_pool16Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0396 : BasePool := (.node gPool8p16_pool16Part0388
    gPool8p16_pool16Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0397 : BasePool := (.leaf ⟨((9495, -2010, -2430), (-2094,
    -9783, -90), (-2358, 594, -9705)), 0, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0398 : BasePool := (.leaf ⟨((-2583, -9006, 3510), (-6090,
    -1305,
    -7830), (7506, -4158, -5145)), 0, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0399 : BasePool := (.node gPool8p16_pool16Part0397
    gPool8p16_pool16Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0400 : BasePool := (.leaf ⟨((2295, -8910, 3930), (-7830,
    -4089, -4698), (5790, -1998, -7911)), 0, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0401 : BasePool := (.leaf ⟨((-7335, -4194, -5358),
    (-5130,
    -1767, 8406), (-4470, 8910, -855)), 0, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0402 : BasePool := (.node gPool8p16_pool16Part0400
    gPool8p16_pool16Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0403 : BasePool := (.node gPool8p16_pool16Part0399
    gPool8p16_pool16Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0404 : BasePool := (.leaf ⟨((-5655, 3870,
    7290), (-7830, 279, -6222), (-2610, -9222, 2871)), 0, 6, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0405 : BasePool := (.leaf ⟨((5415, 8406, 342),
    (7470, -4617, -4794), (-3870, 2850, -8775)), 0, 6, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0406 : BasePool := (.node gPool8p16_pool16Part0404
    gPool8p16_pool16Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0407 : BasePool := (.leaf ⟨((1229, 1760,
    -9772), (-7328, 6805, 304), (6700, 7120, 2125)), 1, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0408 : BasePool := (.leaf ⟨((-6955, 680, 7160),
    (6920, 3347, 6404), (-1960, 9404, -2797)), 1, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0409 : BasePool := (.node gPool8p16_pool16Part0407
    gPool8p16_pool16Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0410 : BasePool := (.node gPool8p16_pool16Part0406
    gPool8p16_pool16Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0411 : BasePool := (.node gPool8p16_pool16Part0403
    gPool8p16_pool16Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0412 : BasePool := (.node gPool8p16_pool16Part0396
    gPool8p16_pool16Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0413 : BasePool := (.leaf ⟨((-1595, 8236, 5452), (9820,
    1915, -20), (-1060, 5348, -8389)), 1, 6, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0414 : BasePool := (.leaf ⟨((-9605, -2780, 340), (340,
    -2363, -9716), (2780, -9316, 2363)), 1, 6, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0415 : BasePool := (.node gPool8p16_pool16Part0413
    gPool8p16_pool16Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0416 : BasePool := (.leaf ⟨((6835, 1120, 7220), (-3872,
    -7829, 4880), (6196, -6128, -4915)), 2, 4, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0417 : BasePool := (.leaf ⟨((-9019, -3508, -2540),
    (-4060,
    4805, 7780), (-1508, 8044, -5755)), 2, 4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0418 : BasePool := (.node gPool8p16_pool16Part0416
    gPool8p16_pool16Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0419 : BasePool := (.node gPool8p16_pool16Part0415
    gPool8p16_pool16Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0420 : BasePool := (.leaf ⟨((-2803, -8896, -3620),
    (-8704,
    3947, -2960), (4060, 2320, -8845)), 2,
    4, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0421 : BasePool := (.leaf ⟨((-301, 9368, -3500), (5320,
    3115, 7880), (8468, -1624, -5075)), 2, 4, 23,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0422 : BasePool := (.node gPool8p16_pool16Part0420
    gPool8p16_pool16Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0423 : BasePool := (.leaf ⟨((389, -1652, 9860), (8380,
    5435,
    580), (-5452, 8236, 1595)), 3, 4, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0424 : BasePool := (.leaf ⟨((2185, 9430, -2530), (-6670,
    3335, 6670), (7130, 230, 7015)), 2, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0425 : BasePool := (.node gPool8p16_pool16Part0423
    gPool8p16_pool16Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0426 : BasePool := (.node gPool8p16_pool16Part0422
    gPool8p16_pool16Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0427 : BasePool := (.node gPool8p16_pool16Part0419
    gPool8p16_pool16Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0428 : BasePool := (.leaf ⟨((6061, 5800, 5452), (-2552,
    -5075, 8236), (7540, -6380, -1595)),
    1, 3, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0429 : BasePool := (.leaf ⟨((-2005, 200, 9800), (9800,
    245,
    2000), (-200, 10000, -245)), 1, 0, 16,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0430 : BasePool := (.node gPool8p16_pool16Part0428
    gPool8p16_pool16Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0431 : BasePool := (.leaf ⟨((-2885, 4180, -8620), (-20,
    -9005, -4360), (-9580, -1240, 2605)), 2, 0,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0432 : BasePool := (.leaf ⟨((-7977, -3510, -4914),
    (-4914,
    8505, 1902), (3510, 3930, -8505)), 0, 3, 23,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0433 : BasePool := (.node gPool8p16_pool16Part0431
    gPool8p16_pool16Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0434 : BasePool := (.node gPool8p16_pool16Part0430
    gPool8p16_pool16Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0435 : BasePool := (.leaf ⟨((-8439, 1602, -5130), (-4698,
    2439, 8490), (2610, 9570, -1305)),
    0, 4, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0436 : BasePool := (.leaf ⟨((1575, -450, 9870), (3546,
    -9303, -990), (9222, 3654, -1305)), 0, 4,
    24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0437 : BasePool := (.node gPool8p16_pool16Part0435
    gPool8p16_pool16Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0438 : BasePool := (.leaf ⟨((-4165, 9020, -1180), (724,
    -965, -9932), (-9068, -4220, -251)), 1,
    3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0439 : BasePool := (.leaf ⟨((-6971, -260, -7172), (-5972,
    5755, 5596), (3980, 8180, -4165)), 1, 3, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0440 : BasePool := (.node gPool8p16_pool16Part0438
    gPool8p16_pool16Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0441 : BasePool := (.node gPool8p16_pool16Part0437
    gPool8p16_pool16Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0442 : BasePool := (.node gPool8p16_pool16Part0434
    gPool8p16_pool16Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0443 : BasePool := (.node gPool8p16_pool16Part0427
    gPool8p16_pool16Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0444 : BasePool := (.node gPool8p16_pool16Part0412
    gPool8p16_pool16Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0445 : BasePool := (.leaf ⟨((8005, 4060, -4420), (2708,
    -9019,
    -3380), (-5356, 1508, -8315)), 2, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0446 : BasePool := (.leaf ⟨((-5491, -3920, 7388), (7888,
    -5365,
    3016), (2780, 7480, 6035)), 3, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0447 : BasePool := (.node gPool8p16_pool16Part0445
    gPool8p16_pool16Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0448 : BasePool := (.leaf ⟨((-1715, -9580, 2320), (-1684,
    2605,
    9512), (-9712, 1240, -2059)), 3, 3, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0449 : BasePool := (.leaf ⟨((-6469, 2092, 7340), (-2780,
    8315,
    -4820), (-7108, -5156, -4795)), 3, 4, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0450 : BasePool := (.node gPool8p16_pool16Part0448
    gPool8p16_pool16Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0451 : BasePool := (.node gPool8p16_pool16Part0447
    gPool8p16_pool16Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0452 : BasePool := (.leaf ⟨((-6035, 2780, 7480),
    (7388, 5491, 3920), (-3016, 7888, -5365)), 3, 4, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0453 : BasePool := (.leaf ⟨((-9605, -2020, 1940),
    (1396, 2555, 9572), (-2428, 9460, -2171)), 4, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0454 : BasePool := (.node gPool8p16_pool16Part0452
    gPool8p16_pool16Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0455 : BasePool := (.leaf ⟨((8845, 4060, 2320),
    (4540, -8645, -2180), (1120, 2980, -9485)), 1, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0456 : BasePool := (.leaf ⟨((5655, 3870, -7290), (4698,
    -8775, -1014), (-6786, -2850, -6777)), 0, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0457 : BasePool := (.node gPool8p16_pool16Part0455
    gPool8p16_pool16Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0458 : BasePool := (.node gPool8p16_pool16Part0454
    gPool8p16_pool16Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0459 : BasePool := (.node gPool8p16_pool16Part0451
    gPool8p16_pool16Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0460 : BasePool := (.leaf ⟨((1305,
    9198, -3714), (7830, -3255, -5310), (-6090, -2214, -7623)), 0, 6, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0461 : BasePool := (.leaf ⟨((-4819,
    6740, -5608), (1708, -5555, -8144), (-8600, -4880, 1525)), 1, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0462 : BasePool := (.node gPool8p16_pool16Part0460
    gPool8p16_pool16Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0463 : BasePool := (.leaf ⟨((-1019, 9892, -1100), (9940,
    955, -620), (-508, -1156, -9925)), 1, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0464 : BasePool := (.leaf ⟨((2605, 620, 9640), (2540,
    -9677,
    -64), (9320, 2464, -2677)), 3, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0465 : BasePool := (.node gPool8p16_pool16Part0463
    gPool8p16_pool16Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0466 : BasePool := (.node gPool8p16_pool16Part0462
    gPool8p16_pool16Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0467 : BasePool := (.leaf ⟨((-9797, 1940, 596), (2020,
    9605,
    1940), (-196, 2020, -9797)), 4, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0468 : BasePool := (.leaf ⟨((8845, -4640, -580), (4640,
    8555, 2320), (-580, -2320, 9715)), 2, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0469 : BasePool := (.node gPool8p16_pool16Part0467
    gPool8p16_pool16Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0470 : BasePool := (.leaf ⟨((3451, -2900, 8932), (8468,
    5075, -1624), (-4060, 8120, 4205)), 1, 3, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0471 : BasePool := (.leaf ⟨((-7015, 7130, -230), (-2530,
    -2185, 9430), (6670, 6670, 3335)), 2, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0472 : BasePool := (.node gPool8p16_pool16Part0470
    gPool8p16_pool16Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0473 : BasePool := (.node gPool8p16_pool16Part0469
    gPool8p16_pool16Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0474 : BasePool := (.node gPool8p16_pool16Part0466
    gPool8p16_pool16Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0475 : BasePool := (.node gPool8p16_pool16Part0459
    gPool8p16_pool16Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0476 : BasePool := (.leaf ⟨((8855, -4370, 1610), (-322,
    -4025, -9154), (4646, 8050, -3703)),
    3, 3, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0477 : BasePool := (.leaf ⟨((9005, 2600, 3500), (2600,
    3245,
    -9100), (-3500, 9100, 2245)), 1, 0, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0478 : BasePool := (.node gPool8p16_pool16Part0476
    gPool8p16_pool16Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0479 : BasePool := (.leaf ⟨((245, 2000, 9800), (10000,
    -245,
    -200), (200, 9800, -2005)), 1, 0, 24,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0480 : BasePool := (.leaf ⟨((5415, 3654, 7578), (-6930,
    7047, 1554), (-4770, -6090, 6345)), 0, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0481 : BasePool := (.node gPool8p16_pool16Part0479
    gPool8p16_pool16Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0482 : BasePool := (.node gPool8p16_pool16Part0478
    gPool8p16_pool16Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0483 : BasePool := (.leaf ⟨((2985, -6930, 6570), (3870,
    -5415, -7470), (8730, 4770, 1065)), 0, 0,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0484 : BasePool := (.leaf ⟨((-8845, -3760, -2780),
    (-4640,
    7795, 4220), (580, 5020, -8635)), 2, 0, 18,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0485 : BasePool := (.node gPool8p16_pool16Part0483
    gPool8p16_pool16Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0486 : BasePool := (.leaf ⟨((-6443, 6280, -4376), (3560,
    -2605, -8980), (-6776, -7340, -557)), 1, 3,
    8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0487 : BasePool := (.leaf ⟨((-5621, -3440, 7528), (7472,
    1805, 6404), (-3560, 9220, 1555)), 1, 3, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0488 : BasePool := (.node gPool8p16_pool16Part0486
    gPool8p16_pool16Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0489 : BasePool := (.node gPool8p16_pool16Part0485
    gPool8p16_pool16Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0490 : BasePool := (.node gPool8p16_pool16Part0482
    gPool8p16_pool16Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0491 : BasePool := (.leaf ⟨((1555, -9020, -4040), (-9220,
    -2797, 2696), (-3560, 3304,
    -8747)), 1, 6, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0492 : BasePool := (.leaf ⟨((-8203, 4904, -2960), (-4696,
    -2797, 8380), (3280, 8260,
    4595)), 2, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0493 : BasePool := (.node gPool8p16_pool16Part0491
    gPool8p16_pool16Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0494 : BasePool := (.leaf ⟨((-3221, 4528, -8320), (-8240,
    2995, 4820), (4672, 8404,
    2765)), 2, 4, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0495 : BasePool := (.leaf ⟨((3115, -6520, -6920), (-8984,
    365, -4388), (3112, 7580,
    -5741)), 3, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0496 : BasePool := (.node gPool8p16_pool16Part0494
    gPool8p16_pool16Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0497 : BasePool := (.node gPool8p16_pool16Part0493
    gPool8p16_pool16Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0498 : BasePool := (.leaf ⟨((7301, 2740, -6268), (2468,
    -9605, -1324),
    (-6380, -580, -7685)), 3, 3, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0499 : BasePool := (.leaf ⟨((-2555, 4676, -8468), (8780,
    -2555, -4060),
    (-4060, -8468, -3451)), 3, 6, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0500 : BasePool := (.node gPool8p16_pool16Part0498
    gPool8p16_pool16Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0501 : BasePool := (.leaf ⟨((6003, -8004, 0), (-8004,
    -6003,
    0),
    (0, 0, -10005)), 0, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0502 : BasePool := (.leaf ⟨((-1305, -7830, -6090),
    (-2610,
    -5655, 7830), (-9570,
    2610, -1305)), 0, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0503 : BasePool := (.node gPool8p16_pool16Part0501
    gPool8p16_pool16Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0504 : BasePool := (.node gPool8p16_pool16Part0500
    gPool8p16_pool16Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0505 : BasePool := (.node gPool8p16_pool16Part0497
    gPool8p16_pool16Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0506 : BasePool := (.node gPool8p16_pool16Part0490
    gPool8p16_pool16Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0507 : BasePool := (.node gPool8p16_pool16Part0475
    gPool8p16_pool16Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0508 : BasePool := (.node gPool8p16_pool16Part0444
    gPool8p16_pool16Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0509 : BasePool := (.node gPool8p16_pool16Part0381
    gPool8p16_pool16Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p16_pool16Part0510 : BasePool := (.node gPool8p16_pool16Part0254
    gPool8p16_pool16Part0509)

/-- Generated certificate root. -/
noncomputable def pool16 : BasePool := gPool8p16_pool16Part0510

theorem pool16_ok : poolValid 23 29 dirs23 dirs29 pool16 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
