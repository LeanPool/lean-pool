/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p29 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool29` for the quad geo pool8p29 case. -/
noncomputable abbrev gPool8p29_pool29_part_0000 : BasePool := (.leaf ⟨((-3245, 7540, -5720), (-9100,
    -4147, -304), (-2600, 5104, 8203)), 1, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0001 : BasePool := (.leaf ⟨((8555, 4640, -2320), (1760,
    1613,
    9716), (4880, -8716, 563)), 1, 6, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0002 : BasePool := (.node gPool8p29_pool29_part_0000
    gPool8p29_pool29_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0003 : BasePool := (.leaf ⟨((2125, -9296, 3028), (7120,
    3595,
    6040), (-6700, 872, 7379)), 1, 6, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0004 : BasePool := (.leaf ⟨((7795, 5536, -2948), (-6080,
    5515, -5720),
    (-1540, 6248, 7661)), 1, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0005 : BasePool := (.node gPool8p29_pool29_part_0003
    gPool8p29_pool29_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0006 : BasePool := (.node gPool8p29_pool29_part_0002
    gPool8p29_pool29_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0007 : BasePool := (.leaf ⟨((-1675, 6776, -7168), (-8120,
    -5075, -2900), (-5600, 5332, 6349)), 1, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0008 : BasePool := (.leaf ⟨((-1285, -8764, 4652), (1420,
    -4805, -8660), (9820, -452, 1861)), 1, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0009 : BasePool := (.node gPool8p29_pool29_part_0007
    gPool8p29_pool29_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0010 : BasePool := (.leaf ⟨((5645, -5020, 6560), (6940,
    -1427, -7064), (4480, 8536, 2677)), 1, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0011 : BasePool := (.leaf ⟨((9715, -1508, -1856), (1180,
    -3731, 9208), (-2080, -9160, -3445)), 1, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0012 : BasePool := (.node gPool8p29_pool29_part_0010
    gPool8p29_pool29_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0013 : BasePool := (.node gPool8p29_pool29_part_0009
    gPool8p29_pool29_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0014 : BasePool := (.node gPool8p29_pool29_part_0006
    gPool8p29_pool29_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0015 : BasePool := (.leaf ⟨((9395,
    2048, -2764), (640, -8939, -4448), (-3380, 4000, -8525)), 1, 6, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0016 : BasePool := (.leaf ⟨((9715, 2236,
    -848), (580, -5645, -8240), (-2320, 7952, -5611)), 1, 6, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0017 : BasePool := (.node gPool8p29_pool29_part_0015
    gPool8p29_pool29_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0018 : BasePool := (.leaf ⟨((-9485,
    2320, 2180), (-1712, 2059, -9640), (-2684, -9512, -1555)), 2, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0019 : BasePool := (.leaf ⟨((-365, 6280,
    -7780), (8488, 4309, 3080), (5284, -6488, -5485)), 2, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0020 : BasePool := (.node gPool8p29_pool29_part_0018
    gPool8p29_pool29_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0021 : BasePool := (.node gPool8p29_pool29_part_0017
    gPool8p29_pool29_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0022 : BasePool := (.leaf ⟨((6707, -5524, 4960), (-3476,
    -8243, -4480), (6560, 1280, -7445)), 2, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0023 : BasePool := (.leaf ⟨((-2803, 9596, 400), (-9604,
    -2797, -200), (-80, -440, 9995)), 2, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0024 : BasePool := (.node gPool8p29_pool29_part_0022
    gPool8p29_pool29_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0025 : BasePool := (.leaf ⟨((-517, -6556, 7540), (1844,
    -7483, -6380), (9820, 1060, 1595)), 2, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0026 : BasePool := (.leaf ⟨((9715,
    2320, -580), (2192, -7669, 6040), (956, -5992, -7955)), 2, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0027 : BasePool := (.node gPool8p29_pool29_part_0025
    gPool8p29_pool29_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0028 : BasePool := (.node gPool8p29_pool29_part_0024
    gPool8p29_pool29_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0029 : BasePool := (.node gPool8p29_pool29_part_0021
    gPool8p29_pool29_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0030 : BasePool := (.node gPool8p29_pool29_part_0014
    gPool8p29_pool29_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0031 : BasePool := (.leaf ⟨((-8555, 4960, 1520), (-928,
    1421, -9860), (-5104, -8572, -755)), 2, 1, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0032 : BasePool := (.leaf ⟨((7955, -4360, -4220), (4088,
    -1291, 9040), (-4484, -8912, 755)), 2, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0033 : BasePool := (.node gPool8p29_pool29_part_0031
    gPool8p29_pool29_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0034 : BasePool := (.leaf ⟨((-5741, 3112, 7580), (-6920,
    3115, -6520), (-4388, -8984, 365)), 2, 1, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0035 : BasePool := (.leaf ⟨((-661, 9440, -3248), (-9248,
    -1805, -3364), (-3760, 2780, 8845)), 2, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0036 : BasePool := (.node gPool8p29_pool29_part_0034
    gPool8p29_pool29_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0037 : BasePool := (.node gPool8p29_pool29_part_0033
    gPool8p29_pool29_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0038 : BasePool := (.leaf ⟨((-8851, 2660, 3832), (2332,
    -4595, 8576), (4040, 8480, 3445)), 2, 2, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0039 : BasePool := (.leaf ⟨((5299, -7700, -3568), (-8468,
    -5075, -1624), (-560, 3880, -9205)), 2, 2, 4,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0040 : BasePool := (.node gPool8p29_pool29_part_0038
    gPool8p29_pool29_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0041 : BasePool := (.leaf ⟨((7379, 1940, 6472), (5972,
    -6355, -4904), (3160, 7480, -5845)), 2, 2, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0042 : BasePool := (.leaf ⟨((-7885, 6080, -980), (1504,
    3445, 9272), (5972, 7160, -3629)), 2, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0043 : BasePool := (.node gPool8p29_pool29_part_0041
    gPool8p29_pool29_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0044 : BasePool := (.node gPool8p29_pool29_part_0040
    gPool8p29_pool29_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0045 : BasePool := (.node gPool8p29_pool29_part_0037
    gPool8p29_pool29_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0046 : BasePool := (.leaf ⟨((-5701, 6140, -5468), (-4532,
    3205, 8324), (6860, 7220, 955)),
    2, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0047 : BasePool := (.leaf ⟨((8627, -4960, 1036), (-4640,
    -8555, -2320), (2036, 1520, -9677)), 2, 2,
    13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0048 : BasePool := (.node gPool8p29_pool29_part_0046
    gPool8p29_pool29_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0049 : BasePool := (.leaf ⟨((6707, 2540, 6976), (-20,
    -9395,
    3440), (7424, -2320, -6293)), 2, 2,
    13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0050 : BasePool := (.leaf ⟨((-6061, 7220, 3352), (-5452,
    -6835, 4864), (5800, 1120, 8075)), 2, 2, 13,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0051 : BasePool := (.node gPool8p29_pool29_part_0049
    gPool8p29_pool29_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0052 : BasePool := (.node gPool8p29_pool29_part_0048
    gPool8p29_pool29_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0053 : BasePool := (.leaf ⟨((9107, -4060, -824), (-2660,
    -4205, -8680), (3176, 8120,
    -4907)), 2, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0054 : BasePool := (.leaf ⟨((-5333, 4360, 7256), (-2600,
    -9005, 3500), (8056, -20, 5933)),
    2, 2, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0055 : BasePool := (.node gPool8p29_pool29_part_0053
    gPool8p29_pool29_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0056 : BasePool := (.leaf ⟨((-9709, -700, -2312), (-1412,
    -6125, 7784), (-1960, 7880,
    5845)), 2, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0057 : BasePool := (.leaf ⟨((6131, -6640, -4292), (7792,
    5995, 1856), (1340, -4480,
    8845)), 2, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0058 : BasePool := (.node gPool8p29_pool29_part_0056
    gPool8p29_pool29_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0059 : BasePool := (.node gPool8p29_pool29_part_0055
    gPool8p29_pool29_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0060 : BasePool := (.node gPool8p29_pool29_part_0052
    gPool8p29_pool29_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0061 : BasePool := (.node gPool8p29_pool29_part_0045
    gPool8p29_pool29_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0062 : BasePool := (.node gPool8p29_pool29_part_0030
    gPool8p29_pool29_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0063 : BasePool := (.leaf ⟨((-4843, 8480, 2176),
    (-4640, -4595, 7580), (7424, 2660, 6157)), 2, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0064 : BasePool := (.leaf ⟨((3947, -2320, 8896),
    (-2960, 8845, 3620), (-8704, -4060, 2803)), 2, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0065 : BasePool := (.node gPool8p29_pool29_part_0063
    gPool8p29_pool29_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0066 : BasePool := (.leaf ⟨((9019, -3980,
    -1708), (4292, 7685, 4756), (-580, -5020, 8635)), 2, 2, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0067 : BasePool := (.leaf ⟨((-5485, 8120, 2020),
    (4376, 725, 8968), (7132, 5800, -3949)), 2, 2, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0068 : BasePool := (.node gPool8p29_pool29_part_0066
    gPool8p29_pool29_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0069 : BasePool := (.node gPool8p29_pool29_part_0065
    gPool8p29_pool29_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0070 : BasePool := (.leaf ⟨((-9925, 620,
    -1100), (-1156, -955, 9892), (508, 9940, 1019)), 2, 2, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0071 : BasePool := (.leaf ⟨((-4213, 1280, -8984),
    (8800, 2995, -3700), (2216, -9460, -2387)), 2, 2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0072 : BasePool := (.node gPool8p29_pool29_part_0070
    gPool8p29_pool29_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0073 : BasePool := (.leaf ⟨((-6989, -4640,
    -5452), (-6752, 6805, 2864), (2380, 5680, -7885)), 2, 2, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0074 : BasePool := (.leaf ⟨((-3539, 340,
    -9352), (7148, -6355, -2936), (-6040, -7720, 2005)), 2, 2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0075 : BasePool := (.node gPool8p29_pool29_part_0073
    gPool8p29_pool29_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0076 : BasePool := (.node gPool8p29_pool29_part_0072
    gPool8p29_pool29_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0077 : BasePool := (.node gPool8p29_pool29_part_0069
    gPool8p29_pool29_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0078 : BasePool := (.leaf ⟨((-8389, 4820, 2548), (-3452,
    -8315, 4364), (4220, 2780, 8635)), 2, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0079 : BasePool := (.leaf ⟨((-7661, -5720, 2948), (-6248,
    5515, -5536), (1540, -6080, -7795)), 2, 3, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0080 : BasePool := (.node gPool8p29_pool29_part_0078
    gPool8p29_pool29_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0081 : BasePool := (.leaf ⟨((-8149, -5800, 232), (-4168,
    6125, 6724), (-4040, 5380, -7405)), 2, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0082 : BasePool := (.leaf ⟨((-3829, 6920, -6128), (-1928,
    -7085, -6796), (-9040, -1420, 4045)), 2, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0083 : BasePool := (.node gPool8p29_pool29_part_0081
    gPool8p29_pool29_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0084 : BasePool := (.node gPool8p29_pool29_part_0080
    gPool8p29_pool29_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0085 : BasePool := (.leaf ⟨((-7021, -6820, -2072),
    (-6428,
    7315, -2296), (3080, -280, -9515)), 2, 3, 5,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0086 : BasePool := (.leaf ⟨((9611, 1880, -2048), (-2152,
    365, -9764), (-1760, 9820, 755)), 2, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0087 : BasePool := (.node gPool8p29_pool29_part_0085
    gPool8p29_pool29_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0088 : BasePool := (.leaf ⟨((-8819, 400, -4708), (2608,
    8725, -4144), (3940, -4880, -7795)), 2, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0089 : BasePool := (.leaf ⟨((781, -9380, 3392), (9892,
    1165,
    944), (-1280, 3280, 9365)), 2, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0090 : BasePool := (.node gPool8p29_pool29_part_0088
    gPool8p29_pool29_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0091 : BasePool := (.node gPool8p29_pool29_part_0087
    gPool8p29_pool29_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0092 : BasePool := (.node gPool8p29_pool29_part_0084
    gPool8p29_pool29_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0093 : BasePool := (.node gPool8p29_pool29_part_0077
    gPool8p29_pool29_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0094 : BasePool := (.leaf ⟨((5365, -8120, -2320), (-7624,
    -3475, -5468), (3632, 4700,
    -8051)), 2, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0095 : BasePool := (.leaf ⟨((7955, 4220, 4360), (-4484,
    -755, 8912), (4088, -9040,
    1291)), 2, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0096 : BasePool := (.node gPool8p29_pool29_part_0094
    gPool8p29_pool29_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0097 : BasePool := (.leaf ⟨((9677, 620, 2464), (-2540,
    2605,
    9320), (-64, -9640,
    2677)), 2, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0098 : BasePool := (.leaf ⟨((6931, 5800, 4292), (-4808,
    -725, 8744), (5380, -8120, 2285)),
    2, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0099 : BasePool := (.node gPool8p29_pool29_part_0097
    gPool8p29_pool29_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0100 : BasePool := (.node gPool8p29_pool29_part_0096
    gPool8p29_pool29_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0101 : BasePool := (.leaf ⟨((9275, -2380, -2900), (-2716,
    -9595, -812), (-2588,
    1540, -9541)), 2, 3, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0102 : BasePool := (.leaf ⟨((-6779, -4220, -6028),
    (-7028,
    1285, 7004), (-2180,
    8980, -3835)), 2, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0103 : BasePool := (.node gPool8p29_pool29_part_0101
    gPool8p29_pool29_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0104 : BasePool := (.leaf ⟨((4795, -4820, 7340), (5156,
    8315, 2092),
    (-7108, 2780, 6469)), 2, 3, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0105 : BasePool := (.leaf ⟨((-757, 8240, -5624), (-80,
    -5645, -8260),
    (-9976, -580, 493)), 2, 3, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0106 : BasePool := (.node gPool8p29_pool29_part_0104
    gPool8p29_pool29_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0107 : BasePool := (.node gPool8p29_pool29_part_0103
    gPool8p29_pool29_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0108 : BasePool := (.node gPool8p29_pool29_part_0100
    gPool8p29_pool29_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0109 : BasePool := (.leaf ⟨((-9515, 2632, -1624),
    (-280, 4499, 8932), (3080, 8540, -4205)), 2, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0110 : BasePool := (.leaf ⟨((-9365, 2176, 2768), (3520,
    5965, 7220), (-80, 7732, -6349)), 2, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0111 : BasePool := (.node gPool8p29_pool29_part_0109
    gPool8p29_pool29_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0112 : BasePool := (.leaf ⟨((5555, -2464, 7948), (-3520,
    -9355, -440), (7540, -2552, -6061)), 2, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0113 : BasePool := (.leaf ⟨((2675, -9628, 496), (-6500,
    -1421,
    7472), (-7120, -2320, -6635)), 2, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0114 : BasePool := (.node gPool8p29_pool29_part_0112
    gPool8p29_pool29_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0115 : BasePool := (.node gPool8p29_pool29_part_0111
    gPool8p29_pool29_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0116 : BasePool := (.leaf ⟨((6805, 7216, -1312),
    (3280, -4595, -8260), (-6560, 5188, -5491)), 2, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0117 : BasePool := (.leaf ⟨((9715, 928, 2204), (1280,
    5771, -8072), (-2020, 8120, 5485)), 2, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0118 : BasePool := (.node gPool8p29_pool29_part_0116
    gPool8p29_pool29_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0119 : BasePool := (.leaf ⟨((-2605, 4280, -8660),
    (-1240, 8747, 4696), (9580, 2296, -1747)), 2, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0120 : BasePool := (.leaf ⟨((-7685, 5452, -3364), (-4220,
    -8261, -3748), (-4820, -1460, 8645)), 2, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0121 : BasePool := (.node gPool8p29_pool29_part_0119
    gPool8p29_pool29_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0122 : BasePool := (.node gPool8p29_pool29_part_0118
    gPool8p29_pool29_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0123 : BasePool := (.node gPool8p29_pool29_part_0115
    gPool8p29_pool29_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0124 : BasePool := (.node gPool8p29_pool29_part_0108
    gPool8p29_pool29_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0125 : BasePool := (.node gPool8p29_pool29_part_0093
    gPool8p29_pool29_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0126 : BasePool := (.node gPool8p29_pool29_part_0062
    gPool8p29_pool29_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0127 : BasePool := (.leaf ⟨((9715, -1508, 1856), (1180,
    -3731, -9208), (2080, 9160, -3445)), 2, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0128 : BasePool := (.leaf ⟨((5485, -6488, -5284), (3080,
    -4309, 8488), (-7780, -6280, -365)), 2, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0129 : BasePool := (.node gPool8p29_pool29_part_0127
    gPool8p29_pool29_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0130 : BasePool := (.leaf ⟨((3595, -560, 9320), (-4880,
    -8627, 1364), (7960, -5036, -3373)), 2, 5, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0131 : BasePool := (.leaf ⟨((-755, 8572, -5104), (-9860,
    -1421, -928), (-1520, 4960, 8555)), 2, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0132 : BasePool := (.node gPool8p29_pool29_part_0130
    gPool8p29_pool29_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0133 : BasePool := (.node gPool8p29_pool29_part_0129
    gPool8p29_pool29_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0134 : BasePool := (.leaf ⟨((4795, -140, 8780), (-8260,
    3323, 4564), (-2980, -9436, 1477)), 2, 5,
    13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0135 : BasePool := (.leaf ⟨((6355, -7148, 2936), (-340,
    3539, 9352), (-7720, -6040, 2005)), 2, 5, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0136 : BasePool := (.node gPool8p29_pool29_part_0134
    gPool8p29_pool29_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0137 : BasePool := (.leaf ⟨((1595, -9628, -2204), (7540,
    2629, -6028), (6380, -700, 7675)), 2, 5,
    13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0138 : BasePool := (.leaf ⟨((9845, -1576, 832), (280,
    -3245,
    -9460), (1760, 9332, -3149)), 2, 5, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0139 : BasePool := (.node gPool8p29_pool29_part_0137
    gPool8p29_pool29_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0140 : BasePool := (.node gPool8p29_pool29_part_0136
    gPool8p29_pool29_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0141 : BasePool := (.node gPool8p29_pool29_part_0133
    gPool8p29_pool29_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0142 : BasePool := (.leaf ⟨((-6805, -5680, -4640),
    (-5680,
    77, 8236), (-4640, 8236,
    -3277)), 2, 5, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0143 : BasePool := (.leaf ⟨((8725, -3248, -3664), (400,
    -6989, 7148), (-4880, -6380,
    -5965)), 2, 5, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0144 : BasePool := (.node gPool8p29_pool29_part_0142
    gPool8p29_pool29_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0145 : BasePool := (.leaf ⟨((-725, 6712, -7384), (-5800,
    5741, 5788), (8120, 4700,
    3475)), 2, 5, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0146 : BasePool := (.leaf ⟨((235, 7168, -6976), (-1280,
    -6899, -7132), (-9920, 1060,
    755)), 2, 5, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0147 : BasePool := (.node gPool8p29_pool29_part_0145
    gPool8p29_pool29_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0148 : BasePool := (.node gPool8p29_pool29_part_0144
    gPool8p29_pool29_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0149 : BasePool := (.leaf ⟨((-755, -8912, 4484), (9040,
    1291, 4088),
    (-4220, 4360, 7955)), 2, 5, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0150 : BasePool := (.leaf ⟨((5755, -8060, -1420), (6700,
    3643, 6476),
    (-4700, -4676, 7493)), 2, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0151 : BasePool := (.node gPool8p29_pool29_part_0149
    gPool8p29_pool29_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0152 : BasePool := (.leaf ⟨((-5075, 7528, -4204), (-5800,
    629,
    8128), (6380, 6560, 4045)), 2, 6, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0153 : BasePool := (.leaf ⟨((-7405, 6212, 2584), (6460,
    5491, 5312),
    (1880, 5600, -8075)), 2, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0154 : BasePool := (.node gPool8p29_pool29_part_0152
    gPool8p29_pool29_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0155 : BasePool := (.node gPool8p29_pool29_part_0151
    gPool8p29_pool29_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0156 : BasePool := (.node gPool8p29_pool29_part_0148
    gPool8p29_pool29_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0157 : BasePool := (.node gPool8p29_pool29_part_0141
    gPool8p29_pool29_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0158 : BasePool := (.leaf ⟨((7685, -6388,
    484), (580, -59, -9988), (6380, 7700, 325)), 2, 6, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0159 : BasePool := (.leaf ⟨((-8845, 2780, 3760),
    (4060, 8557, 3224), (-2320, 4376, -8693)), 2, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0160 : BasePool := (.node gPool8p29_pool29_part_0158
    gPool8p29_pool29_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0161 : BasePool := (.leaf ⟨((-4805, 4060,
    -7780), (6740, -3973, -6236), (-5620, -8236, -827)), 2, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0162 : BasePool := (.leaf ⟨((2605, -2540,
    9320), (620, 9677, 2464), (-9640, -64, 2677)), 2, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0163 : BasePool := (.node gPool8p29_pool29_part_0161
    gPool8p29_pool29_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0164 : BasePool := (.node gPool8p29_pool29_part_0160
    gPool8p29_pool29_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0165 : BasePool := (.leaf ⟨((7795,
    -1280, 6140), (-6080, -3947, 6896), (1540, -9104, -3853)), 2, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0166 : BasePool := (.leaf ⟨((8845,
    3364, 3248), (2780, 1805, -9440), (-3760, 9248, 661)), 2, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0167 : BasePool := (.node gPool8p29_pool29_part_0165
    gPool8p29_pool29_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0168 : BasePool := (.leaf ⟨((9205,
    2320, -3160), (2320, 3277, 9164), (3160, -9164, 2477)), 2, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0169 : BasePool := (.leaf ⟨((-6955, -4360,
    -5720), (4840, -8723, 764), (-5320, -2236, 8173)), 2, 6, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0170 : BasePool := (.node gPool8p29_pool29_part_0168
    gPool8p29_pool29_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0171 : BasePool := (.node gPool8p29_pool29_part_0167
    gPool8p29_pool29_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0172 : BasePool := (.node gPool8p29_pool29_part_0164
    gPool8p29_pool29_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0173 : BasePool := (.leaf ⟨((8275, 4684, -3112), (5620,
    -7085, 4280), (-200, -5288, -8491)), 2, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0174 : BasePool := (.leaf ⟨((-1595, 5452, -8236), (9860,
    389, -1652), (-580, -8380, -5435)), 2, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0175 : BasePool := (.node gPool8p29_pool29_part_0173
    gPool8p29_pool29_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0176 : BasePool := (.leaf ⟨((-4205, 1624, -8932), (3080,
    9515, 280), (8540, -2632, -4499)), 2, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0177 : BasePool := (.leaf ⟨((9715, -848, -2236), (-2320,
    -5611, -7952), (-580, 8240, -5645)), 2, 6, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0178 : BasePool := (.node gPool8p29_pool29_part_0176
    gPool8p29_pool29_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0179 : BasePool := (.node gPool8p29_pool29_part_0175
    gPool8p29_pool29_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0180 : BasePool := (.leaf ⟨((-205, 6860, -7280), (-6860,
    5203, 5096), (7280, 5096, 4597)), 2, 6,
    24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0181 : BasePool := (.leaf ⟨((5515, -6248, -5536), (-5720,
    -7661, 2948), (-6080, 1540, -7795)), 2, 6, 24,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0182 : BasePool := (.node gPool8p29_pool29_part_0180
    gPool8p29_pool29_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0183 : BasePool := (.leaf ⟨((9197, -3704, 1340), (3896,
    8053, -4480), (580, 4640, 8845)), 3, 1, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0184 : BasePool := (.leaf ⟨((-2629, 6028, -7540), (-700,
    7675, 6380), (9628, 2204, -1595)), 3, 1, 2,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0185 : BasePool := (.node gPool8p29_pool29_part_0183
    gPool8p29_pool29_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0186 : BasePool := (.node gPool8p29_pool29_part_0182
    gPool8p29_pool29_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0187 : BasePool := (.node gPool8p29_pool29_part_0179
    gPool8p29_pool29_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0188 : BasePool := (.node gPool8p29_pool29_part_0172
    gPool8p29_pool29_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0189 : BasePool := (.node gPool8p29_pool29_part_0157
    gPool8p29_pool29_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0190 : BasePool := (.leaf ⟨((-6931, 7192, -580), (-7160,
    -6955,
    -680), (-892, -56, 9965)), 3, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0191 : BasePool := (.leaf ⟨((7699, -6268, 1240), (6140,
    7795, 1280),
    (-1768, -224, 9845)), 3, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0192 : BasePool := (.node gPool8p29_pool29_part_0190
    gPool8p29_pool29_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0193 : BasePool := (.leaf ⟨((6379, 6272, 4480), (-4480,
    -1715, 8780),
    (6272, -7604, 1715)), 3, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0194 : BasePool := (.leaf ⟨((-9365, 1280, 3280), (3392,
    781,
    9380), (944,
    9892, -1165)), 3, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0195 : BasePool := (.node gPool8p29_pool29_part_0193
    gPool8p29_pool29_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0196 : BasePool := (.node gPool8p29_pool29_part_0192
    gPool8p29_pool29_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0197 : BasePool := (.leaf ⟨((9365, 3520, 80), (-2048,
    5261,
    8260),
    (2864, -7748, 5645)), 3, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0198 : BasePool := (.leaf ⟨((-493, 9976, -580), (7976,
    43,
    -6040), (-6020,
    -760, -7955)), 3, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0199 : BasePool := (.node gPool8p29_pool29_part_0197
    gPool8p29_pool29_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0200 : BasePool := (.leaf ⟨((-9715, 2080, -1180), (928,
    7829, 6160), (2204,
    5872, -7795)), 3, 1, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0201 : BasePool := (.leaf ⟨((2509, -7888, 5620), (-7280,
    -5365, -4280), (6388,
    -3016, -7085)), 3, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0202 : BasePool := (.node gPool8p29_pool29_part_0200
    gPool8p29_pool29_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0203 : BasePool := (.node gPool8p29_pool29_part_0199
    gPool8p29_pool29_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0204 : BasePool := (.node gPool8p29_pool29_part_0196
    gPool8p29_pool29_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0205 : BasePool := (.leaf ⟨((2125, -6700, 7120), (-3028,
    -7379, -6040), (9296, -872, -3595)), 3, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0206 : BasePool := (.leaf ⟨((-6061, 3352, 7220), (5800,
    8075,
    1120), (-5452, 4864, -6835)), 3, 1, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0207 : BasePool := (.node gPool8p29_pool29_part_0205
    gPool8p29_pool29_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0208 : BasePool := (.leaf ⟨((7501, 3968, -5300), (5600,
    -8075, 1880), (-3532, -4376, -8275)), 3, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0209 : BasePool := (.leaf ⟨((9997, -4, 400), (-4, 10003,
    200), (-400, -200, 9995)), 3, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0210 : BasePool := (.node gPool8p29_pool29_part_0208
    gPool8p29_pool29_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0211 : BasePool := (.node gPool8p29_pool29_part_0207
    gPool8p29_pool29_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0212 : BasePool := (.leaf ⟨((2387, -5684, 7880), (-9716,
    -1363, 1960), (-40, -8120, -5845)), 3, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0213 : BasePool := (.leaf ⟨((-8819, -4192, -2180),
    (-4640,
    8555, 2320), (892, 3056, -9485)), 3, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0214 : BasePool := (.node gPool8p29_pool29_part_0212
    gPool8p29_pool29_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0215 : BasePool := (.leaf ⟨((9605, 2740, -580), (2468,
    -7301, 6380), (1324, -6268, -7685)), 3, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0216 : BasePool := (.leaf ⟨((2629, -9628, 700), (7540,
    1595,
    -6380), (6028, 2204, 7675)), 3, 1, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0217 : BasePool := (.node gPool8p29_pool29_part_0215
    gPool8p29_pool29_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0218 : BasePool := (.node gPool8p29_pool29_part_0214
    gPool8p29_pool29_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0219 : BasePool := (.node gPool8p29_pool29_part_0211
    gPool8p29_pool29_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0220 : BasePool := (.node gPool8p29_pool29_part_0204
    gPool8p29_pool29_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0221 : BasePool := (.leaf ⟨((-7493,
    6476, 1420), (4676, 3643, 8060), (4700, 6700, -5755)), 3, 1, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0222 : BasePool := (.leaf ⟨((-2677, 64,
    -9640), (2464, 9677, -620), (9320, -2540, -2605)), 3, 1, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0223 : BasePool := (.node gPool8p29_pool29_part_0221
    gPool8p29_pool29_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0224 : BasePool := (.leaf ⟨((-4973,
    7736, 3940), (8264, 2827, 4880), (2660, 5680, -7795)), 3, 1, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0225 : BasePool := (.leaf ⟨((8939, -2048,
    -4000), (-640, -9395, 3380), (-4448, -2764, -8525)), 3, 1, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0226 : BasePool := (.node gPool8p29_pool29_part_0224
    gPool8p29_pool29_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0227 : BasePool := (.node gPool8p29_pool29_part_0223
    gPool8p29_pool29_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0228 : BasePool := (.leaf ⟨((-9941, 1112, -200), (200,
    3475,
    9380), (1112, 9316, -3475)), 3, 1, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0229 : BasePool := (.leaf ⟨((9709,
    1412, 1960), (-700, -6125, 7880), (2312, -7784, -5845)), 3, 1, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0230 : BasePool := (.node gPool8p29_pool29_part_0228
    gPool8p29_pool29_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0231 : BasePool := (.leaf ⟨((8845, 2780, 3760), (3364,
    1805,
    -9248), (-3248, 9440, 661)), 3, 2, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0232 : BasePool := (.leaf ⟨((-8429,
    440, -5372), (328, 9995, 304), (5380, 80, -8435)), 3, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0233 : BasePool := (.node gPool8p29_pool29_part_0231
    gPool8p29_pool29_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0234 : BasePool := (.node gPool8p29_pool29_part_0230
    gPool8p29_pool29_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0235 : BasePool := (.node gPool8p29_pool29_part_0227
    gPool8p29_pool29_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0236 : BasePool := (.leaf ⟨((-2797, 8380, -4696), (-8260,
    -4595, -3280), (-4904, 2960, 8203)), 3, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0237 : BasePool := (.leaf ⟨((-7027, 7120, 164), (3440,
    3595,
    -8680), (-6236, -6040, -4973)), 3, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0238 : BasePool := (.node gPool8p29_pool29_part_0236
    gPool8p29_pool29_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0239 : BasePool := (.leaf ⟨((8275, 1880, -5300), (-4376,
    8075, -3968), (3532, 5600, 7501)), 3, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0240 : BasePool := (.leaf ⟨((-133, 8260, -5644), (-9100,
    2245, 3500), (4156, 5180, 7483)), 3, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0241 : BasePool := (.node gPool8p29_pool29_part_0239
    gPool8p29_pool29_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0242 : BasePool := (.node gPool8p29_pool29_part_0238
    gPool8p29_pool29_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0243 : BasePool := (.leaf ⟨((8845, -580, -4640), (4676,
    1165, 8768), (32, -9920, 1301)), 3, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0244 : BasePool := (.leaf ⟨((-8725, -4880, -400), (3664,
    -5965, -7148), (3248, -6380, 6989)), 3, 2, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0245 : BasePool := (.node gPool8p29_pool29_part_0243
    gPool8p29_pool29_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0246 : BasePool := (.leaf ⟨((8821, 4640, -872), (-4672,
    8845, -196), (680, 580, 9965)), 3, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0247 : BasePool := (.leaf ⟨((-6989, -7120, 748), (3248,
    -4085, -8536), (6380, -5720, 5165)), 3, 2, 15,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0248 : BasePool := (.node gPool8p29_pool29_part_0246
    gPool8p29_pool29_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0249 : BasePool := (.node gPool8p29_pool29_part_0245
    gPool8p29_pool29_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0250 : BasePool := (.node gPool8p29_pool29_part_0242
    gPool8p29_pool29_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0251 : BasePool := (.node gPool8p29_pool29_part_0235
    gPool8p29_pool29_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0252 : BasePool := (.node gPool8p29_pool29_part_0220
    gPool8p29_pool29_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0253 : BasePool := (.node gPool8p29_pool29_part_0189
    gPool8p29_pool29_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0254 : BasePool := (.node gPool8p29_pool29_part_0126
    gPool8p29_pool29_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0255 : BasePool := (.leaf ⟨((8203, 2600, 5104),
    (5720, -3245, -7540), (-304, 9100, -4147)), 3, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0256 : BasePool := (.leaf ⟨((7867, -5380, -3044),
    (-5900, -8005, -1100), (-1844, 2660, -9467)), 3, 2, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0257 : BasePool := (.node gPool8p29_pool29_part_0255
    gPool8p29_pool29_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0258 : BasePool := (.leaf ⟨((-6395, 7220,
    -2660), (-2204, 1595, 9628), (7372, 6740, 571)), 3, 2, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0259 : BasePool := (.leaf ⟨((-3205, 580, -9460),
    (6196, 7685, -1628), (7172, -6380, -2821)), 3, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0260 : BasePool := (.node gPool8p29_pool29_part_0258
    gPool8p29_pool29_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0261 : BasePool := (.node gPool8p29_pool29_part_0257
    gPool8p29_pool29_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0262 : BasePool := (.leaf ⟨((-4597,
    -4760, -7504), (8680, -595, -4940), (1904, -8780, 4403)), 3, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0263 : BasePool := (.leaf ⟨((1861, -5020,
    8452), (5452, 7685, 3364), (-8180, 3980, 4165)), 3, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0264 : BasePool := (.node gPool8p29_pool29_part_0262
    gPool8p29_pool29_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0265 : BasePool := (.leaf ⟨((4147, -7540,
    5104), (9100, 3245, -2600), (304, 5720, 8203)), 3, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0266 : BasePool := (.leaf ⟨((-9325, -3620, 200),
    (356, -365, 9992), (-3608, 9320, 469)), 3, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0267 : BasePool := (.node gPool8p29_pool29_part_0265
    gPool8p29_pool29_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0268 : BasePool := (.node gPool8p29_pool29_part_0264
    gPool8p29_pool29_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0269 : BasePool := (.node gPool8p29_pool29_part_0261
    gPool8p29_pool29_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0270 : BasePool := (.leaf ⟨((4781,
    -8780, 392), (3892, 1715, -9056), (7880, 4480, 4235)), 3, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0271 : BasePool := (.leaf ⟨((-9997, -260,
    -304), (-260, -1555, 9880), (-304, 9880, 1547)), 3, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0272 : BasePool := (.node gPool8p29_pool29_part_0270
    gPool8p29_pool29_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0273 : BasePool := (.leaf ⟨((-7283, -5380,
    -4256), (1660, -7405, 6520), (-6656, 4040, 6283)), 3, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0274 : BasePool := (.leaf ⟨((9515, 280, 3080),
    (2296, -7315, -6428), (2072, 6820, -7021)), 3, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0275 : BasePool := (.node gPool8p29_pool29_part_0273
    gPool8p29_pool29_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0276 : BasePool := (.node gPool8p29_pool29_part_0272
    gPool8p29_pool29_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0277 : BasePool := (.leaf ⟨((-9589,
    -1280, 2552), (2848, -4915, 8236), (200, 8620, 5075)), 3, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0278 : BasePool := (.leaf ⟨((4147, -9100,
    304), (7540, 3245, -5720), (5104, 2600, 8203)), 3, 3, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0279 : BasePool := (.node gPool8p29_pool29_part_0277
    gPool8p29_pool29_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0280 : BasePool := (.leaf ⟨((8437, -5320,
    784), (-5320, -8045, 2660), (-784, -2660, -9613)), 3, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0281 : BasePool := (.leaf ⟨((-5075, 620,
    -8600), (8236, -2605, -5048), (-2552, -9640, 811)), 3, 3, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0282 : BasePool := (.node gPool8p29_pool29_part_0280
    gPool8p29_pool29_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0283 : BasePool := (.node gPool8p29_pool29_part_0279
    gPool8p29_pool29_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0284 : BasePool := (.node gPool8p29_pool29_part_0276
    gPool8p29_pool29_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0285 : BasePool := (.node gPool8p29_pool29_part_0269
    gPool8p29_pool29_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0286 : BasePool := (.leaf ⟨((7469, -2900, -5992), (6508,
    5075, 5656), (1400, -8120, 5675)), 3, 3, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0287 : BasePool := (.leaf ⟨((-3595, 7120, -6040), (-9296,
    -2125, 3028), (872, 6700, 7379)), 3, 3, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0288 : BasePool := (.node gPool8p29_pool29_part_0286
    gPool8p29_pool29_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0289 : BasePool := (.leaf ⟨((-3781, 9220, -892), (-8492,
    -3835, -3644), (-3700, -620, 9275)), 3, 3, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0290 : BasePool := (.leaf ⟨((5075, -8120, 2900), (5656,
    5675, 5992), (-6508, -1400, 7469)), 3, 3, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0291 : BasePool := (.node gPool8p29_pool29_part_0289
    gPool8p29_pool29_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0292 : BasePool := (.node gPool8p29_pool29_part_0288
    gPool8p29_pool29_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0293 : BasePool := (.leaf ⟨((-8525, -3616, -3788),
    (-5120,
    4235, 7480), (-1100, 8312, -5459)), 3,
    5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0294 : BasePool := (.leaf ⟨((-7405, 5380, 4040), (1660,
    7283, -6656), (-6520, -4256, -6283)), 3, 5, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0295 : BasePool := (.node gPool8p29_pool29_part_0293
    gPool8p29_pool29_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0296 : BasePool := (.leaf ⟨((-1715, 6272, -7604), (4480,
    -6379, -6272), (-8780, -4480, -1715)), 3,
    5, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0297 : BasePool := (.leaf ⟨((8845, 4676, -32), (-580,
    1165,
    9920), (4640, -8768, 1301)), 3, 5, 7,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0298 : BasePool := (.node gPool8p29_pool29_part_0296
    gPool8p29_pool29_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0299 : BasePool := (.node gPool8p29_pool29_part_0295
    gPool8p29_pool29_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0300 : BasePool := (.node gPool8p29_pool29_part_0292
    gPool8p29_pool29_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0301 : BasePool := (.leaf ⟨((9925, -508, 1156), (-1100,
    1019, 9892), (-620, -9940,
    955)), 3, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0302 : BasePool := (.leaf ⟨((-4205, 8540, -3080), (4060,
    -1267, -9056), (-8120, -5056,
    -2933)), 3, 5, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0303 : BasePool := (.node gPool8p29_pool29_part_0301
    gPool8p29_pool29_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0304 : BasePool := (.leaf ⟨((6395, -2204, -7372), (-7220,
    1595, -6740), (2660,
    9628, -571)), 3, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0305 : BasePool := (.leaf ⟨((-2765, 9548, -1136), (8780,
    2989, 3752), (3920, 40,
    -9205)), 3, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0306 : BasePool := (.node gPool8p29_pool29_part_0304
    gPool8p29_pool29_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0307 : BasePool := (.node gPool8p29_pool29_part_0303
    gPool8p29_pool29_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0308 : BasePool := (.leaf ⟨((-3115, -4088, -8584), (8680,
    -4909, -812),
    (-3880, -7700, 5075)), 3, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0309 : BasePool := (.leaf ⟨((-5645, -580, -8240), (8260,
    -493, -5624), (-80,
    -9976, 757)), 3, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0310 : BasePool := (.node gPool8p29_pool29_part_0308
    gPool8p29_pool29_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0311 : BasePool := (.leaf ⟨((-9605, 2468, 1324), (2740,
    7301, 6268), (580,
    6380, -7685)), 3, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0312 : BasePool := (.leaf ⟨((-2995, 8800, -3700), (1280,
    4213, 8984), (9460, 2216,
    -2387)), 3, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0313 : BasePool := (.node gPool8p29_pool29_part_0311
    gPool8p29_pool29_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0314 : BasePool := (.node gPool8p29_pool29_part_0310
    gPool8p29_pool29_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0315 : BasePool := (.node gPool8p29_pool29_part_0307
    gPool8p29_pool29_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0316 : BasePool := (.node gPool8p29_pool29_part_0300
    gPool8p29_pool29_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0317 : BasePool := (.node gPool8p29_pool29_part_0285
    gPool8p29_pool29_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0318 : BasePool := (.leaf ⟨((5555, 5104, 6572),
    (3920, 5365, -7480), (-7340, 6728, 979)), 3, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0319 : BasePool := (.leaf ⟨((8075, 3352, -4864), (-5800,
    6061, -5452), (1120, 7220, 6835)), 3, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0320 : BasePool := (.node gPool8p29_pool29_part_0318
    gPool8p29_pool29_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0321 : BasePool := (.leaf ⟨((-7795, 592, -6244), (-3760,
    7531, 5408), (5020, 6560, -5645)), 3, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0322 : BasePool := (.leaf ⟨((7435, 3632, -5624), (-1520,
    9101,
    3868), (6520, -2020, 7315)), 3, 5, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0323 : BasePool := (.node gPool8p29_pool29_part_0321
    gPool8p29_pool29_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0324 : BasePool := (.node gPool8p29_pool29_part_0320
    gPool8p29_pool29_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0325 : BasePool := (.leaf ⟨((-3115, 6328, -7096),
    (3880, -5971, -7028), (-8680, -4940, -595)), 3, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0326 : BasePool := (.leaf ⟨((-685, 3112, -9484),
    (9880, -1141, -1088), (-1420, -9440, -2995)), 3, 5, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0327 : BasePool := (.node gPool8p29_pool29_part_0325
    gPool8p29_pool29_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0328 : BasePool := (.leaf ⟨((-7955, 6020,
    760), (-580, 493, -9976), (-6040, -7976, -43)), 3, 5, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0329 : BasePool := (.leaf ⟨((4595, -4640, 7580),
    (8480, 4843, -2176), (-2660, 7424, 6157)), 3, 5, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0330 : BasePool := (.node gPool8p29_pool29_part_0328
    gPool8p29_pool29_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0331 : BasePool := (.node gPool8p29_pool29_part_0327
    gPool8p29_pool29_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0332 : BasePool := (.node gPool8p29_pool29_part_0324
    gPool8p29_pool29_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0333 : BasePool := (.leaf ⟨((-7685, 4292, 4756), (-3980,
    -9019, 1708), (5020, -580, 8635)), 3, 5, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0334 : BasePool := (.leaf ⟨((-7685, 4292, 4756), (4820,
    -1019, 8708), (4220, 8980, -1285)), 3, 5, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0335 : BasePool := (.node gPool8p29_pool29_part_0333
    gPool8p29_pool29_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0336 : BasePool := (.leaf ⟨((-1525, 9064, -3952), (-9880,
    -1235, 980), (400, 4052, 9139)), 3, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0337 : BasePool := (.leaf ⟨((6125, -7868, 824), (-700,
    499,
    9968), (-7880, -6160, -245)), 3, 6, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0338 : BasePool := (.node gPool8p29_pool29_part_0336
    gPool8p29_pool29_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0339 : BasePool := (.node gPool8p29_pool29_part_0335
    gPool8p29_pool29_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0340 : BasePool := (.leaf ⟨((7675, 2204, 6028), (-6380,
    1595, 7540), (700, -9628, 2629)), 3, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0341 : BasePool := (.leaf ⟨((235, -6976, 7168), (-9920,
    755,
    1060), (-1280, -7132, -6899)), 3, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0342 : BasePool := (.node gPool8p29_pool29_part_0340
    gPool8p29_pool29_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0343 : BasePool := (.leaf ⟨((5555, -4880, 6740), (3920,
    8683, 3056), (-7340, 944, 6733)), 3, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0344 : BasePool := (.leaf ⟨((-7795,
    3940, 4880), (-2660, 4973, -8264), (-5680, -7736, -2827)), 3, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0345 : BasePool := (.node gPool8p29_pool29_part_0343
    gPool8p29_pool29_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0346 : BasePool := (.node gPool8p29_pool29_part_0342
    gPool8p29_pool29_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0347 : BasePool := (.node gPool8p29_pool29_part_0339
    gPool8p29_pool29_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0348 : BasePool := (.node gPool8p29_pool29_part_0332
    gPool8p29_pool29_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0349 : BasePool := (.leaf ⟨((5165, -8492, -1144), (4180,
    1331, 8992), (-7480, -5120, 4235)), 3, 6,
    12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0350 : BasePool := (.leaf ⟨((8845, 1340, 4480), (-580,
    -9197, 3896), (4640, -3704, -8053)), 3, 6, 13,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0351 : BasePool := (.node gPool8p29_pool29_part_0349
    gPool8p29_pool29_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0352 : BasePool := (.leaf ⟨((8315, 52, 5564), (4420,
    -6139,
    -6548), (3380, 7900, -5125)), 3, 6, 14,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0353 : BasePool := (.leaf ⟨((-3245, 4760, -8180), (-7400,
    -6667, -944), (-5900, 5744, 5683)), 3, 6, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0354 : BasePool := (.node gPool8p29_pool29_part_0352
    gPool8p29_pool29_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0355 : BasePool := (.node gPool8p29_pool29_part_0351
    gPool8p29_pool29_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0356 : BasePool := (.leaf ⟨((5485, -5284, -6488), (-7780,
    -365, -6280), (3080, 8488,
    -4309)), 3, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0357 : BasePool := (.leaf ⟨((-4205, 3080, -8540), (8120,
    -2933, -5056), (-4060, -9056,
    -1267)), 3, 6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0358 : BasePool := (.node gPool8p29_pool29_part_0356
    gPool8p29_pool29_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0359 : BasePool := (.leaf ⟨((595, -9076, 4168), (3980,
    4045,
    8240), (-9160, 1168,
    3851)), 3, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0360 : BasePool := (.leaf ⟨((8555, -3056, -4192), (-2320,
    -9485, 2180), (-4640, -892,
    -8819)), 3, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0361 : BasePool := (.node gPool8p29_pool29_part_0359
    gPool8p29_pool29_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0362 : BasePool := (.node gPool8p29_pool29_part_0358
    gPool8p29_pool29_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0363 : BasePool := (.node gPool8p29_pool29_part_0355
    gPool8p29_pool29_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0364 : BasePool := (.leaf ⟨((7795, -5872, -2204), (6160,
    7829,
    928), (1180, -2080, 9715)), 3, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0365 : BasePool := (.leaf ⟨((-1525, 9808, 1256), (-400,
    -1331, 9908),
    (9880, 1460, 595)), 3, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0366 : BasePool := (.node gPool8p29_pool29_part_0364
    gPool8p29_pool29_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0367 : BasePool := (.leaf ⟨((9925, -1252, -164), (-1100,
    -9211, 3748),
    (-620, -3700, -9275)), 3, 6, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0368 : BasePool := (.leaf ⟨((-7531, -5408, 3760), (6560,
    -5645, 5020),
    (-592, 6244, 7795)), 4, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0369 : BasePool := (.node gPool8p29_pool29_part_0367
    gPool8p29_pool29_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0370 : BasePool := (.node gPool8p29_pool29_part_0366
    gPool8p29_pool29_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0371 : BasePool := (.leaf ⟨((-7675, -5300, -3620), (-892,
    6469, -7580), (6356, -5492, -5435)), 4, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0372 : BasePool := (.leaf ⟨((-3763, 8116, 4480), (-4684,
    -5837, 6640), (8000, 400, 5995)), 4, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0373 : BasePool := (.node gPool8p29_pool29_part_0371
    gPool8p29_pool29_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0374 : BasePool := (.leaf ⟨((3661, -7252, 5840), (2900,
    -5075, -8120), (8848, 4664, 245)), 4, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0375 : BasePool := (.leaf ⟨((-7819, -3392, -5240), (4000,
    3725,
    -8380), (4792, -8644, -1555)), 4, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0376 : BasePool := (.node gPool8p29_pool29_part_0374
    gPool8p29_pool29_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0377 : BasePool := (.node gPool8p29_pool29_part_0373
    gPool8p29_pool29_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0378 : BasePool := (.node gPool8p29_pool29_part_0370
    gPool8p29_pool29_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0379 : BasePool := (.node gPool8p29_pool29_part_0363
    gPool8p29_pool29_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0380 : BasePool := (.node gPool8p29_pool29_part_0348
    gPool8p29_pool29_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0381 : BasePool := (.node gPool8p29_pool29_part_0317
    gPool8p29_pool29_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0382 : BasePool := (.leaf ⟨((-9043, 76, -4280), (4276,
    -307,
    -9040), (-200, -10000, 245)), 4, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0383 : BasePool := (.leaf ⟨((-6061, 3352, -7220), (5800,
    8075, -1120), (5452, -4864, -6835)), 4, 1, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0384 : BasePool := (.node gPool8p29_pool29_part_0382
    gPool8p29_pool29_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0385 : BasePool := (.leaf ⟨((8491, 5288, 200), (4280,
    -7085,
    5620), (3112, -4684, -8275)), 4, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0386 : BasePool := (.leaf ⟨((-9355, -440, 3520), (-2552,
    -6061, -7540), (2464, -7948, 5555)), 4, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0387 : BasePool := (.node gPool8p29_pool29_part_0385
    gPool8p29_pool29_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0388 : BasePool := (.node gPool8p29_pool29_part_0384
    gPool8p29_pool29_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0389 : BasePool := (.leaf ⟨((7699, -6268, -1240), (6140,
    7795, -1280), (1768, 224, 9845)), 4, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0390 : BasePool := (.leaf ⟨((4805, -8660, 1420), (452,
    1861,
    9820), (-8764, -4652, 1285)), 4, 1, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0391 : BasePool := (.node gPool8p29_pool29_part_0389
    gPool8p29_pool29_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0392 : BasePool := (.leaf ⟨((1805, 640, 9820), (5312,
    8341,
    -1520), (-8284, 5488, 1165)), 4, 1, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0393 : BasePool := (.leaf ⟨((-4819, 5608, -6740), (8600,
    1525, -4880), (-1708, -8144, -5555)), 4, 1, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0394 : BasePool := (.node gPool8p29_pool29_part_0392
    gPool8p29_pool29_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0395 : BasePool := (.node gPool8p29_pool29_part_0391
    gPool8p29_pool29_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0396 : BasePool := (.node gPool8p29_pool29_part_0388
    gPool8p29_pool29_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0397 : BasePool := (.leaf ⟨((-4235, 7880, -4480), (-8584,
    -5075, -812), (-2912, 3500, 8909)), 4, 2,
    2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0398 : BasePool := (.leaf ⟨((9467, -2660, -1844), (1100,
    8005, -5900), (3044, 5380, 7867)), 4, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0399 : BasePool := (.node gPool8p29_pool29_part_0397
    gPool8p29_pool29_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0400 : BasePool := (.leaf ⟨((7301, 2740, 6268), (2468,
    -9605, 1324), (6380, 580, -7685)), 4, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0401 : BasePool := (.leaf ⟨((6317, -200, 7756), (6280,
    6005,
    -4960), (-4556, 8000, 3917)), 4, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0402 : BasePool := (.node gPool8p29_pool29_part_0400
    gPool8p29_pool29_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0403 : BasePool := (.node gPool8p29_pool29_part_0399
    gPool8p29_pool29_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0404 : BasePool := (.leaf ⟨((-9485, -1120, -2980), (3136,
    -1675, -9352), (548, -9800, 1939)), 4, 2, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0405 : BasePool := (.leaf ⟨((-5485, 7780, -3080), (-5284,
    -365, 8488), (6488, 6280, 4309)), 4, 2, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0406 : BasePool := (.node gPool8p29_pool29_part_0404
    gPool8p29_pool29_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0407 : BasePool := (.leaf ⟨((5677, -6520, 5036), (200,
    -6005, -8000), (8236, 4640, -3277)), 4, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0408 : BasePool := (.leaf ⟨((8053, 4640, 3704), (4480,
    -8845, 1340), (3896, 580, -9197)), 4, 2, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0409 : BasePool := (.node gPool8p29_pool29_part_0407
    gPool8p29_pool29_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0410 : BasePool := (.node gPool8p29_pool29_part_0406
    gPool8p29_pool29_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0411 : BasePool := (.node gPool8p29_pool29_part_0403
    gPool8p29_pool29_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0412 : BasePool := (.node gPool8p29_pool29_part_0396
    gPool8p29_pool29_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0413 : BasePool := (.leaf ⟨((4595, -7580, -4640), (7396,
    365, 6728), (-4928, -6520,
    5771)), 4, 2, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0414 : BasePool := (.leaf ⟨((-365, 1880, -9820), (9976,
    725,
    -232), (668, -9800, -1901)),
    4, 2, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0415 : BasePool := (.node gPool8p29_pool29_part_0413
    gPool8p29_pool29_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0416 : BasePool := (.leaf ⟨((8075, 1120, 5800), (1856,
    8845,
    -4292), (-5608, 4540, 6931)),
    4, 2, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0417 : BasePool := (.leaf ⟨((-5701, -6140, -5468), (4532,
    3205, -8324), (6860, -7220, 955)), 4, 2,
    23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0418 : BasePool := (.node gPool8p29_pool29_part_0416
    gPool8p29_pool29_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0419 : BasePool := (.node gPool8p29_pool29_part_0415
    gPool8p29_pool29_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0420 : BasePool := (.leaf ⟨((-9877, 1120, -1136), (1120,
    -205, -9940), (-1136, -9940,
    77)), 4, 2, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0421 : BasePool := (.leaf ⟨((6139, -7900, -52), (-6548,
    -5125, 5564), (-4420, -3380,
    -8315)), 4, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0422 : BasePool := (.node gPool8p29_pool29_part_0420
    gPool8p29_pool29_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0423 : BasePool := (.leaf ⟨((3277, -2320, 9164), (-2320,
    9205, 3160), (-9164,
    -3160, 2477)), 4, 3, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0424 : BasePool := (.leaf ⟨((8917, -3160, -3256), (-4360,
    -7955, -4220), (-1256,
    5180, -8467)), 4, 3, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0425 : BasePool := (.node gPool8p29_pool29_part_0423
    gPool8p29_pool29_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0426 : BasePool := (.node gPool8p29_pool29_part_0422
    gPool8p29_pool29_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0427 : BasePool := (.node gPool8p29_pool29_part_0419
    gPool8p29_pool29_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0428 : BasePool := (.leaf ⟨((371, 5680, -8228), (6128,
    -6635, -4304), (-7900, -4880, -3725)), 4, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0429 : BasePool := (.leaf ⟨((5755, -1420, 8060), (-5116,
    -8315, 2188), (6388, -5380, -5509)), 4, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0430 : BasePool := (.node gPool8p29_pool29_part_0428
    gPool8p29_pool29_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0431 : BasePool := (.leaf ⟨((6203, -4820, 6196),
    (-4540, -8645, -2180), (6404, -1460, -7547)), 4, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0432 : BasePool := (.leaf ⟨((8659, 2900, 4088),
    (-5012, 5075, 7016), (-40, -8120, 5845)), 4, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0433 : BasePool := (.node gPool8p29_pool29_part_0431
    gPool8p29_pool29_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0434 : BasePool := (.node gPool8p29_pool29_part_0430
    gPool8p29_pool29_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0435 : BasePool := (.leaf ⟨((3643, -6700,
    6476), (8060, 5755, 1420), (-4676, 4700, 7493)), 4, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0436 : BasePool := (.leaf ⟨((-6637, 7480, 316),
    (200, -245, 10000), (7484, 6640, 13)), 4, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0437 : BasePool := (.node gPool8p29_pool29_part_0435
    gPool8p29_pool29_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0438 : BasePool := (.leaf ⟨((77, 9940, -1136),
    (-9940, 205, 1120), (1136, 1120, 9877)), 4, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0439 : BasePool := (.leaf ⟨((5491, -6460, 5312), (-6212,
    -7405, -2584), (5600, -1880, -8075)), 4, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0440 : BasePool := (.node gPool8p29_pool29_part_0438
    gPool8p29_pool29_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0441 : BasePool := (.node gPool8p29_pool29_part_0437
    gPool8p29_pool29_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0442 : BasePool := (.node gPool8p29_pool29_part_0434
    gPool8p29_pool29_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0443 : BasePool := (.node gPool8p29_pool29_part_0427
    gPool8p29_pool29_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0444 : BasePool := (.node gPool8p29_pool29_part_0412
    gPool8p29_pool29_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0445 : BasePool := (.leaf ⟨((-3835, 9220, -620), (5876,
    1915, -7868), (-7132, -3380, -6149)), 4, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0446 : BasePool := (.leaf ⟨((-7675, -3620, -5300), (2636,
    5755, -7748), (5852, -7340, -3461)), 4, 3, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0447 : BasePool := (.node gPool8p29_pool29_part_0445
    gPool8p29_pool29_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0448 : BasePool := (.leaf ⟨((-5365, -4280, -7280), (3016,
    7085, -6388), (7888, -5620, -2509)), 4, 3, 23,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0449 : BasePool := (.leaf ⟨((-1421, -7780, 6128), (9628,
    365, 2696), (-2320, 6280, 7435)), 4, 3, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0450 : BasePool := (.node gPool8p29_pool29_part_0448
    gPool8p29_pool29_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0451 : BasePool := (.node gPool8p29_pool29_part_0447
    gPool8p29_pool29_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0452 : BasePool := (.leaf ⟨((8627, -4640, -2036), (-4960,
    -8555, -1520), (-1036, 2320, -9677)), 4,
    3, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0453 : BasePool := (.leaf ⟨((-4597, 8680, -1904), (4760,
    595, -8780), (-7504, -4940, -4403)), 4, 3,
    24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0454 : BasePool := (.node gPool8p29_pool29_part_0452
    gPool8p29_pool29_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0455 : BasePool := (.leaf ⟨((5075, -5012, -7016), (2900,
    8659, -4088), (8120, 40, 5845)), 4, 5,
    3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0456 : BasePool := (.leaf ⟨((5515, -8224, -1432), (8320,
    5555, 140), (680, -1268, 9901)), 4, 5, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0457 : BasePool := (.node gPool8p29_pool29_part_0455
    gPool8p29_pool29_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0458 : BasePool := (.node gPool8p29_pool29_part_0454
    gPool8p29_pool29_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0459 : BasePool := (.node gPool8p29_pool29_part_0451
    gPool8p29_pool29_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0460 : BasePool := (.leaf ⟨((7675, 428, 6404), (-700,
    9979,
    172), (-6380, -580,
    7685)), 4, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0461 : BasePool := (.leaf ⟨((-8435, 5072, 1796), (-80,
    3221,
    -9472), (-5380, -8000,
    -2675)), 4, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0462 : BasePool := (.node gPool8p29_pool29_part_0460
    gPool8p29_pool29_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0463 : BasePool := (.leaf ⟨((-3245, 1100, -9400), (-9460,
    -83, 3256), (280, 9944,
    1067)), 4, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0464 : BasePool := (.leaf ⟨((5995, 7568, 2624), (-6160,
    6451, -4532), (-5120, 1100, 8525)),
    4, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0465 : BasePool := (.node gPool8p29_pool29_part_0463
    gPool8p29_pool29_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0466 : BasePool := (.node gPool8p29_pool29_part_0462
    gPool8p29_pool29_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0467 : BasePool := (.leaf ⟨((8555, 928, 5104), (-4960,
    -1421, 8572), (1520, -9860,
    -755)), 4, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0468 : BasePool := (.leaf ⟨((9715, 848, -2236), (2320,
    -5611, 7952), (-580, -8240, -5645)),
    4, 5, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0469 : BasePool := (.node gPool8p29_pool29_part_0467
    gPool8p29_pool29_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0470 : BasePool := (.leaf ⟨((-3725, 9104, -1828), (-4880,
    -3595, -7960), (-7900, -2072,
    5779)), 4, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0471 : BasePool := (.leaf ⟨((7885, -4432, -4276), (-5680,
    -2549, -7832), (2380, 8600,
    -4525)), 4, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0472 : BasePool := (.node gPool8p29_pool29_part_0470
    gPool8p29_pool29_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0473 : BasePool := (.node gPool8p29_pool29_part_0469
    gPool8p29_pool29_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0474 : BasePool := (.node gPool8p29_pool29_part_0466
    gPool8p29_pool29_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0475 : BasePool := (.node gPool8p29_pool29_part_0459
    gPool8p29_pool29_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0476 : BasePool := (.leaf ⟨((-5435, -7444, -3892), (8380,
    -5125, -1900), (-580, -4292, 9019)), 4, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0477 : BasePool := (.leaf ⟨((395, 7192, -6944), (-1240,
    6931,
    7108), (9920, 580, 1165)), 4, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0478 : BasePool := (.node gPool8p29_pool29_part_0476
    gPool8p29_pool29_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0479 : BasePool := (.leaf ⟨((-8645, 4820, 1460), (4540,
    6203,
    6404), (2180, 6196, -7547)), 4, 5, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0480 : BasePool := (.leaf ⟨((-9485, 2684, 1712), (2180,
    1555, 9640),
    (2320, 9512, -2059)), 4, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0481 : BasePool := (.node gPool8p29_pool29_part_0479
    gPool8p29_pool29_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0482 : BasePool := (.node gPool8p29_pool29_part_0478
    gPool8p29_pool29_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0483 : BasePool := (.leaf ⟨((-8645, -4540, 2180), (-4820,
    6203, -6196), (1460, -6404, -7547)), 4, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0484 : BasePool := (.leaf ⟨((4795, -8260, -2980), (-140,
    3323,
    -9436), (8780, 4564, 1477)), 4, 5, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0485 : BasePool := (.node gPool8p29_pool29_part_0483
    gPool8p29_pool29_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0486 : BasePool := (.leaf ⟨((6395, -7676, 532), (4180,
    2885,
    -8620), (6460, 5732, 5051)), 4, 5, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0487 : BasePool := (.leaf ⟨((-8845, -3620, -2960),
    (-4060,
    2803,
    8704), (-2320, 8896, -3947)), 4, 5, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0488 : BasePool := (.node gPool8p29_pool29_part_0486
    gPool8p29_pool29_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0489 : BasePool := (.node gPool8p29_pool29_part_0485
    gPool8p29_pool29_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0490 : BasePool := (.node gPool8p29_pool29_part_0482
    gPool8p29_pool29_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0491 : BasePool := (.leaf ⟨((5365, -5104,
    6728), (-7280, -6835, 620), (4280, -5228, -7379)), 4, 5, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0492 : BasePool := (.leaf ⟨((365, 9628, -2696),
    (-7780, -1421, -6128), (-6280, 2320, 7435)), 4, 5, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0493 : BasePool := (.node gPool8p29_pool29_part_0491
    gPool8p29_pool29_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0494 : BasePool := (.leaf ⟨((7685, 484, 6388),
    (6380, 325, -7700), (-580, 9988, -59)), 4, 6, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0495 : BasePool := (.leaf ⟨((6835, -5452, -4864), (7220,
    6061, 3352), (1120, -5800, 8075)), 4, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0496 : BasePool := (.node gPool8p29_pool29_part_0494
    gPool8p29_pool29_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0497 : BasePool := (.node gPool8p29_pool29_part_0493
    gPool8p29_pool29_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0498 : BasePool := (.leaf ⟨((2995, -9460, 1280),
    (-3700, -2387, -8984), (8800, 2216, -4213)), 4, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0499 : BasePool := (.leaf ⟨((-7955, 6020, -760),
    (-580, 493, 9976), (6040, 7976, -43)), 4, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0500 : BasePool := (.node gPool8p29_pool29_part_0498
    gPool8p29_pool29_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0501 : BasePool := (.leaf ⟨((8845, -4060, -2320),
    (-2780, -8557, 4376), (-3760, -3224, -8693)), 4, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0502 : BasePool := (.leaf ⟨((-5075, -4204, -7528),
    (6380, 4045, -6560), (5800, -8128, 629)), 4, 6, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0503 : BasePool := (.node gPool8p29_pool29_part_0501
    gPool8p29_pool29_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0504 : BasePool := (.node gPool8p29_pool29_part_0500
    gPool8p29_pool29_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0505 : BasePool := (.node gPool8p29_pool29_part_0497
    gPool8p29_pool29_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0506 : BasePool := (.node gPool8p29_pool29_part_0490
    gPool8p29_pool29_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0507 : BasePool := (.node gPool8p29_pool29_part_0475
    gPool8p29_pool29_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0508 : BasePool := (.node gPool8p29_pool29_part_0444
    gPool8p29_pool29_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0509 : BasePool := (.node gPool8p29_pool29_part_0381
    gPool8p29_pool29_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p29_pool29_part_0510 : BasePool := (.node gPool8p29_pool29_part_0254
    gPool8p29_pool29_part_0509)

/-- Generated certificate root. -/
noncomputable def pool29 : BasePool := gPool8p29_pool29_part_0510

theorem pool29_ok : poolValid 23 29 dirs23 dirs29 pool29 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
