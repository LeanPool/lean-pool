/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p30 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool30` for the quad geo pool8p30 case. -/
noncomputable abbrev gPool8p30_pool30Part0000 : BasePool := (.leaf ⟨((8525, 3436, 3952), (620,
    6835,
    -7280), (-5200, 6448, 5611)), 4, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0001 : BasePool := (.leaf ⟨((365, -9764, 2152), (9820,
    755,
    1760),
    (-1880, 2048, 9611)), 4, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0002 : BasePool := (.node gPool8p30_pool30Part0000
    gPool8p30_pool30Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0003 : BasePool := (.leaf ⟨((1915, -5908, 7844), (9220,
    -1669,
    -3508), (3380, 7900, 5125)), 4, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0004 : BasePool := (.leaf ⟨((-5125, -5564, -6548), (3380,
    -8315,
    4420), (-7900, 52, 6139)), 4, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0005 : BasePool := (.node gPool8p30_pool30Part0003
    gPool8p30_pool30Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0006 : BasePool := (.node gPool8p30_pool30Part0002
    gPool8p30_pool30Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0007 : BasePool := (.leaf ⟨((-3475, 7384, 5788), (8120,
    -725, 5800), (4700, 6712, -5741)), 4, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0008 : BasePool := (.leaf ⟨((-9005, -1240, -4180), (2600,
    -9227, -2864), (-3500, -3664, 8627)), 4, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0009 : BasePool := (.node gPool8p30_pool30Part0007
    gPool8p30_pool30Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0010 : BasePool := (.leaf ⟨((-5075, -4756, -7192),
    (620, -8525, 5200), (-8600, 2192, 4619)), 4, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0011 : BasePool := (.leaf ⟨((-7955, -5272, -3004),
    (-3160, -629, 9472), (-5180, 8480, -1165)), 4, 6, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0012 : BasePool := (.node gPool8p30_pool30Part0010
    gPool8p30_pool30Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0013 : BasePool := (.node gPool8p30_pool30Part0009
    gPool8p30_pool30Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0014 : BasePool := (.node gPool8p30_pool30Part0006
    gPool8p30_pool30Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0015 : BasePool := (.leaf ⟨((-9995, 440, 80), (200, 2797,
    9604), (400, 9596, -2803)), 4, 6, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0016 : BasePool := (.leaf ⟨((2125,
    -9772, -304), (6700, 1229, 7328), (-7120, -1760, 6805)), 4, 6, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0017 : BasePool := (.node gPool8p30_pool30Part0015
    gPool8p30_pool30Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0018 : BasePool := (.leaf ⟨((1595, -6380, 7540), (-580,
    -7685, -6380), (9860, 580, -1595)), 4, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0019 : BasePool := (.leaf ⟨((7245, -5520, -4140), (6624,
    7245, 1932), (1932, -4140, 8901)), 0, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0020 : BasePool := (.node gPool8p30_pool30Part0018
    gPool8p30_pool30Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0021 : BasePool := (.node gPool8p30_pool30Part0017
    gPool8p30_pool30Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0022 : BasePool := (.leaf ⟨((5655, 2610, 7830), (-2610,
    -8439, 4698), (7830, -4698, -4089)), 0, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0023 : BasePool := (.leaf ⟨((-1035, -8280, 5520), (-552,
    5589, 8280), (-9936, 552, -1035)), 0, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0024 : BasePool := (.node gPool8p30_pool30Part0022
    gPool8p30_pool30Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0025 : BasePool := (.leaf ⟨((-4393, -7130, -5474),
    (-6026,
    -2185, 7682), (-6670, 6670, -3335)), 4, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0026 : BasePool := (.leaf ⟨((2185, 7130, -6670), (-9062,
    4025, 1334), (3634, 5750, 7337)), 4, 2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0027 : BasePool := (.node gPool8p30_pool30Part0025
    gPool8p30_pool30Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0028 : BasePool := (.node gPool8p30_pool30Part0024
    gPool8p30_pool30Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0029 : BasePool := (.node gPool8p30_pool30Part0021
    gPool8p30_pool30Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0030 : BasePool := (.node gPool8p30_pool30Part0014
    gPool8p30_pool30Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0031 : BasePool := (.leaf ⟨((-4025, 3818, -8326), (-7130,
    -7015, 230), (-5750, 6026,
    5543)), 4, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0032 : BasePool := (.leaf ⟨((-5771, 8120, -928), (6728,
    5365, 5104), (4640, 2320, -8555)),
    4, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0033 : BasePool := (.node gPool8p30_pool30Part0031
    gPool8p30_pool30Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0034 : BasePool := (.leaf ⟨((-9495, 1770, -2610), (2790,
    855, -9570), (-1470, -9810,
    -1305)), 0, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0035 : BasePool := (.leaf ⟨((4455, 6090, -6570), (8730,
    -1305, 4710), (2010, -7830,
    -5895)), 0, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0036 : BasePool := (.node gPool8p30_pool30Part0034
    gPool8p30_pool30Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0037 : BasePool := (.node gPool8p30_pool30Part0033
    gPool8p30_pool30Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0038 : BasePool := (.leaf ⟨((8775, -2850, 3870), (3150,
    9495, -150),
    (-3630, 1350, 9225)), 0, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0039 : BasePool := (.leaf ⟨((-3465, -6930, 6330), (1470,
    -7065, -6930),
    (9270, -1470, 3465)), 0, 0, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0040 : BasePool := (.node gPool8p30_pool30Part0038
    gPool8p30_pool30Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0041 : BasePool := (.leaf ⟨((7545, -6390, 1530), (6570,
    7305,
    -1890), (90, 2430, 9705)), 0, 0, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0042 : BasePool := (.leaf ⟨((2295, 3930, -8910), (-2790,
    -8505, -4470),
    (-9330, 3510, -855)), 0, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0043 : BasePool := (.node gPool8p30_pool30Part0041
    gPool8p30_pool30Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0044 : BasePool := (.node gPool8p30_pool30Part0040
    gPool8p30_pool30Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0045 : BasePool := (.node gPool8p30_pool30Part0037
    gPool8p30_pool30Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0046 : BasePool := (.leaf ⟨((7405, 1660, 6520),
    (-6460, -955, 7580), (1880, -9820, 365)), 1, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0047 : BasePool := (.leaf ⟨((-7435, -2320, -6280),
    (-1520, -8555, 4960), (-6520, 4640, 6005)), 1, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0048 : BasePool := (.node gPool8p30_pool30Part0046
    gPool8p30_pool30Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0049 : BasePool := (.leaf ⟨((-2245, 2660,
    -9380), (8260, -4595, -3280), (-5180, -8480, -1165)), 2, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0050 : BasePool := (.leaf ⟨((6035, -7720,
    2020), (-7480, -6355, -1940), (2780, -340, -9605)), 2, 0, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0051 : BasePool := (.node gPool8p30_pool30Part0049
    gPool8p30_pool30Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0052 : BasePool := (.node gPool8p30_pool30Part0048
    gPool8p30_pool30Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0053 : BasePool := (.leaf ⟨((1555, 5240, -8380), (4040,
    7405, 5380), (9020, -4220, -965)), 4, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0054 : BasePool := (.leaf ⟨((1285,
    -8980, 4220), (1420, -4045, -9040), (9820, 1760, 755)), 4, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0055 : BasePool := (.node gPool8p30_pool30Part0053
    gPool8p30_pool30Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0056 : BasePool := (.leaf ⟨((1555,
    -8380, 5240), (9020, -965, -4220), (4040, 5380, 7405)), 4, 0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0057 : BasePool := (.leaf ⟨((1305, 6090,
    7830), (-3714, 7623, -5310), (-9198, -2214, 3255)), 0, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0058 : BasePool := (.node gPool8p30_pool30Part0056
    gPool8p30_pool30Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0059 : BasePool := (.node gPool8p30_pool30Part0055
    gPool8p30_pool30Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0060 : BasePool := (.node gPool8p30_pool30Part0052
    gPool8p30_pool30Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0061 : BasePool := (.node gPool8p30_pool30Part0045
    gPool8p30_pool30Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0062 : BasePool := (.node gPool8p30_pool30Part0030
    gPool8p30_pool30Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0063 : BasePool := (.leaf ⟨((393, -9810, -1926), (7974,
    -855, 5982), (-6030, -1770, 7785)), 0, 2,
    3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0064 : BasePool := (.leaf ⟨((5817, -6570, 4806), (7506,
    6615, -42), (-3150, 3630, 8775)), 0, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0065 : BasePool := (.node gPool8p30_pool30Part0063
    gPool8p30_pool30Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0066 : BasePool := (.leaf ⟨((3255, 7830, -5310), (-450,
    -5481, -8358), (-9450, 2958, -1431)), 0, 5, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0067 : BasePool := (.leaf ⟨((5415, -7974, 2682), (-3870,
    -5193, -7626), (7470, 3090, -5895)), 0, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0068 : BasePool := (.node gPool8p30_pool30Part0066
    gPool8p30_pool30Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0069 : BasePool := (.node gPool8p30_pool30Part0065
    gPool8p30_pool30Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0070 : BasePool := (.leaf ⟨((855, -2790, 9570), (8910,
    4521,
    522), (-4470, 8478, 2871)), 0, 6, 13,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0071 : BasePool := (.leaf ⟨((5655, -8154, -1278), (-2610,
    -297, -9654), (7830, 5790, -2295)), 0, 6, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0072 : BasePool := (.node gPool8p30_pool30Part0070
    gPool8p30_pool30Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0073 : BasePool := (.leaf ⟨((-5655, 7290, -3870), (2610,
    -2871, -9222), (-7830, -6222, -279)), 0, 6, 18,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0074 : BasePool := (.leaf ⟨((-1305, 9570, -2610), (8490,
    2439, 4698), (5130, -1602, -8439)), 0, 6, 23,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0075 : BasePool := (.node gPool8p30_pool30Part0073
    gPool8p30_pool30Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0076 : BasePool := (.node gPool8p30_pool30Part0072
    gPool8p30_pool30Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0077 : BasePool := (.node gPool8p30_pool30Part0069
    gPool8p30_pool30Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0078 : BasePool := (.leaf ⟨((1065, 7470, -6570), (-4770,
    -5415, -6930), (-8730, 3870,
    2985)), 0, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0079 : BasePool := (.leaf ⟨((-2995, -6700, 6800), (-3700,
    -5755, -7300), (8800, -4700,
    -755)), 1, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0080 : BasePool := (.node gPool8p30_pool30Part0078
    gPool8p30_pool30Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0081 : BasePool := (.leaf ⟨((9365, -3520, -80), (-3520,
    -9355, -440), (80, 440,
    -9995)), 2, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0082 : BasePool := (.leaf ⟨((-955, 7220, -6860), (620,
    -6835, -7280), (-9940, -1120,
    205)), 2, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0083 : BasePool := (.node gPool8p30_pool30Part0081
    gPool8p30_pool30Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0084 : BasePool := (.node gPool8p30_pool30Part0080
    gPool8p30_pool30Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0085 : BasePool := (.leaf ⟨((-2125, -7120, 6700), (-8000,
    -2675, -5380),
    (5620, -6500, -5125)), 2, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0086 : BasePool := (.leaf ⟨((-6835, 7220, 1120), (-620,
    955,
    -9940),
    (-7280, -6860, -205)), 2, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0087 : BasePool := (.node gPool8p30_pool30Part0085
    gPool8p30_pool30Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0088 : BasePool := (.leaf ⟨((-8635, 5020, 580), (4220,
    7795,
    -4640), (-2780, -3760, -8845)), 4, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0089 : BasePool := (.leaf ⟨((245, 6160, -7880), (6640,
    -5995,
    -4480), (-7480, -5120, -4235)), 4, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0090 : BasePool := (.node gPool8p30_pool30Part0088
    gPool8p30_pool30Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0091 : BasePool := (.node gPool8p30_pool30Part0087
    gPool8p30_pool30Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0092 : BasePool := (.node gPool8p30_pool30Part0084
    gPool8p30_pool30Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0093 : BasePool := (.node gPool8p30_pool30Part0077
    gPool8p30_pool30Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0094 : BasePool := (.leaf ⟨((-365,
    -6280, -7780), (-9320, -2605, 2540), (-3620, 7340, -5755)), 4, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0095 : BasePool := (.leaf ⟨((3725,
    4000, 8380), (4880, -8525, 1900), (7900, 3380, -5125)), 4, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0096 : BasePool := (.node gPool8p30_pool30Part0094
    gPool8p30_pool30Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0097 : BasePool := (.leaf ⟨((9365,
    -1280, 3280), (1280, -7445, -6560), (3280, 6560, -6805)), 4, 0, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0098 : BasePool := (.leaf ⟨((-9783,
    -1494, -1470), (1890, -3255, -9270), (906, -9342, 3465)), 0, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0099 : BasePool := (.node gPool8p30_pool30Part0097
    gPool8p30_pool30Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0100 : BasePool := (.node gPool8p30_pool30Part0096
    gPool8p30_pool30Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0101 : BasePool := (.leaf ⟨((2745, -990, 9570), (-6534,
    7113, 2610), (-7062, -6966, 1305)), 0, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0102 : BasePool := (.leaf ⟨((-7113, -6534, 2610), (-990,
    -2745, -9570), (6966, -7062, 1305)), 0, 1, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0103 : BasePool := (.node gPool8p30_pool30Part0101
    gPool8p30_pool30Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0104 : BasePool := (.leaf ⟨((585, 6630, -7470), (-6978,
    5625, 4446), (7146, 4950, 4953)), 0, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0105 : BasePool := (.leaf ⟨((-8169, 630, -5742), (4770,
    6345, -6090), (3258, -7710, -5481)), 0, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0106 : BasePool := (.node gPool8p30_pool30Part0104
    gPool8p30_pool30Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0107 : BasePool := (.node gPool8p30_pool30Part0103
    gPool8p30_pool30Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0108 : BasePool := (.node gPool8p30_pool30Part0100
    gPool8p30_pool30Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0109 : BasePool := (.leaf ⟨((-6345, 162, -7734), (-5130,
    -7575, 4050), (-5790, 6534, 4887)), 0, 5,
    1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0110 : BasePool := (.leaf ⟨((-1305, -2610, 9570), (5130,
    -8439, -1602), (8490, 4698, 2439)), 0, 5, 5,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0111 : BasePool := (.node gPool8p30_pool30Part0109
    gPool8p30_pool30Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0112 : BasePool := (.leaf ⟨((-5895, -6570, -4710), (7470,
    -2199, -6282), (3090, -7218, 6201)), 0, 5,
    14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0113 : BasePool := (.leaf ⟨((-7335, -6786, -498), (-6570,
    6873, 3114), (-1770, 2610, -9495)), 0, 5, 15,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0114 : BasePool := (.node gPool8p30_pool30Part0112
    gPool8p30_pool30Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0115 : BasePool := (.node gPool8p30_pool30Part0111
    gPool8p30_pool30Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0116 : BasePool := (.leaf ⟨((-9705, -2358, -594), (-2430,
    9495, 2010), (90, 2094, -9783)), 0,
    5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0117 : BasePool := (.leaf ⟨((-6345, 6546, -4122), (-2010,
    3753, 9054), (7470, 6570, -1065)), 0, 5,
    17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0118 : BasePool := (.node gPool8p30_pool30Part0116
    gPool8p30_pool30Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0119 : BasePool := (.leaf ⟨((-1575, 3546, -9222), (450,
    -9303, -3654), (-9870, -990, 1305)), 0,
    5, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0120 : BasePool := (.leaf ⟨((-7545, -4194, -5058), (-90,
    7767, -6306), (6570, -4710, -5895)), 0, 6, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0121 : BasePool := (.node gPool8p30_pool30Part0119
    gPool8p30_pool30Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0122 : BasePool := (.node gPool8p30_pool30Part0118
    gPool8p30_pool30Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0123 : BasePool := (.node gPool8p30_pool30Part0115
    gPool8p30_pool30Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0124 : BasePool := (.node gPool8p30_pool30Part0108
    gPool8p30_pool30Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0125 : BasePool := (.node gPool8p30_pool30Part0093
    gPool8p30_pool30Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0126 : BasePool := (.node gPool8p30_pool30Part0062
    gPool8p30_pool30Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0127 : BasePool := (.leaf ⟨((-7335, 6318, 2526), (-5130,
    -7575, 4050), (4470, 1674, 8793)), 0, 6, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0128 : BasePool := (.leaf ⟨((7435, 6280, 2320), (-5128,
    7571,
    -4060), (-4304, 1828, 8845)), 1, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0129 : BasePool := (.node gPool8p30_pool30Part0127
    gPool8p30_pool30Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0130 : BasePool := (.leaf ⟨((629, -8128, -5800), (6560,
    -4045, 6380), (-7528, -4204, 5075)), 1, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0131 : BasePool := (.leaf ⟨((-1043, -1724, -9800),
    (-6076,
    -7693, 2000), (-7880, 6160, -245)), 1, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0132 : BasePool := (.node gPool8p30_pool30Part0130
    gPool8p30_pool30Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0133 : BasePool := (.node gPool8p30_pool30Part0129
    gPool8p30_pool30Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0134 : BasePool := (.leaf ⟨((2197, -9104,
    3520), (5104, 4147, 7540), (-8320, 140, 5555)), 1, 1, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0135 : BasePool := (.leaf ⟨((4435, 5320, -7220),
    (-2584, -6955, -6712), (-8588, 4840, -1709)), 1, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0136 : BasePool := (.node gPool8p30_pool30Part0134
    gPool8p30_pool30Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0137 : BasePool := (.leaf ⟨((-371, 7900,
    -6128), (-8228, -3725, -4304), (-5680, 4880, 6635)), 1, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0138 : BasePool := (.leaf ⟨((9205, 3112,
    -2384), (-3160, 9491, 188), (2320, 580, 9715)), 1, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0139 : BasePool := (.node gPool8p30_pool30Part0137
    gPool8p30_pool30Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0140 : BasePool := (.node gPool8p30_pool30Part0136
    gPool8p30_pool30Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0141 : BasePool := (.node gPool8p30_pool30Part0133
    gPool8p30_pool30Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0142 : BasePool := (.leaf ⟨((-755, -1760, 9820), (-8800,
    4757, 176), (-4700, -8624, -1907)), 1, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0143 : BasePool := (.leaf ⟨((8315, 4364, 3452), (-2780,
    8635, -4220), (-4820, 2548, 8389)), 1, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0144 : BasePool := (.node gPool8p30_pool30Part0142
    gPool8p30_pool30Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0145 : BasePool := (.leaf ⟨((7685, -6268, -1324), (-6380,
    -7301, -2468), (580, 2740, -9605)), 1, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0146 : BasePool := (.leaf ⟨((-1555, -4420, 8840), (-4420,
    -7693, -4624), (8840, -4624, -757)), 1, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0147 : BasePool := (.node gPool8p30_pool30Part0145
    gPool8p30_pool30Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0148 : BasePool := (.node gPool8p30_pool30Part0144
    gPool8p30_pool30Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0149 : BasePool := (.leaf ⟨((-755, 7300, -6800), (-9860,
    493, 1624), (1520, 6824, 7157)), 1, 5, 23,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0150 : BasePool := (.leaf ⟨((9005, 2600, 3500), (-4360,
    5333, 7256), (20, -8056, 5933)), 1, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0151 : BasePool := (.node gPool8p30_pool30Part0149
    gPool8p30_pool30Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0152 : BasePool := (.leaf ⟨((395, -8680, 4960), (9176,
    2285,
    3268), (-3968, 4420, 8051)), 2, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0153 : BasePool := (.leaf ⟨((5381, 6020, 5908), (1708,
    6085,
    -7756), (-8260, 5180, 2245)), 2, 2, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0154 : BasePool := (.node gPool8p30_pool30Part0152
    gPool8p30_pool30Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0155 : BasePool := (.node gPool8p30_pool30Part0151
    gPool8p30_pool30Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0156 : BasePool := (.node gPool8p30_pool30Part0148
    gPool8p30_pool30Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0157 : BasePool := (.node gPool8p30_pool30Part0141
    gPool8p30_pool30Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0158 : BasePool := (.leaf ⟨((-2675, 9472, 1796), (-8000,
    -3221, 5072), (5380, -80,
    8435)), 2, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0159 : BasePool := (.leaf ⟨((6355, 7480, 1940), (-4360,
    1397, 8896), (6380, -6496, 4147)),
    2, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0160 : BasePool := (.node gPool8p30_pool30Part0158
    gPool8p30_pool30Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0161 : BasePool := (.leaf ⟨((-755, -9920, -1060), (-8800,
    1163, -4616), (4700, 584,
    -8813)), 2, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0162 : BasePool := (.leaf ⟨((-685, -9484, 3112), (-1420,
    -2995, -9440), (9880, -1088,
    -1141)), 2, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0163 : BasePool := (.node gPool8p30_pool30Part0161
    gPool8p30_pool30Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0164 : BasePool := (.node gPool8p30_pool30Part0160
    gPool8p30_pool30Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0165 : BasePool := (.leaf ⟨((9355, -1760, 3080), (3520,
    5683, -7444),
    (-440, 8044, 5933)), 2, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0166 : BasePool := (.leaf ⟨((5515, 8296, -928), (-680,
    1555,
    9860), (8320,
    -5372, 1421)), 2, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0167 : BasePool := (.node gPool8p30_pool30Part0165
    gPool8p30_pool30Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0168 : BasePool := (.leaf ⟨((7445, -4960, 4480), (-6560,
    -6707, 3476), (1280,
    -5524, -8243)), 2, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0169 : BasePool := (.leaf ⟨((5075, 5800, -6380), (-3832,
    8149, 4360), (7724, 232,
    6355)), 4, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0170 : BasePool := (.node gPool8p30_pool30Part0168
    gPool8p30_pool30Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0171 : BasePool := (.node gPool8p30_pool30Part0167
    gPool8p30_pool30Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0172 : BasePool := (.node gPool8p30_pool30Part0164
    gPool8p30_pool30Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0173 : BasePool := (.leaf ⟨((2675, 7120, -6500), (-9104,
    4085,
    728), (3172, 5720, 7571)), 4, 2, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0174 : BasePool := (.leaf ⟨((-3205, 3940, 8620), (-9460,
    -773, -3164),
    (-580, -9164, 3973)), 4, 5, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0175 : BasePool := (.node gPool8p30_pool30Part0173
    gPool8p30_pool30Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0176 : BasePool := (.leaf ⟨((-8555, 1520, -4960), (-2320,
    -9677,
    1036), (-4640, 2036, 8627)), 4, 6, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0177 : BasePool := (.leaf ⟨((5075, -8468, 1624), (3500,
    301,
    -9368),
    (7880, 5320, 3115)), 4, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0178 : BasePool := (.node gPool8p30_pool30Part0176
    gPool8p30_pool30Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0179 : BasePool := (.node gPool8p30_pool30Part0175
    gPool8p30_pool30Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0180 : BasePool := (.leaf ⟨((-8845, 580, -4640), (1340,
    -9197, -3704), (-4480, -3896, 8053)), 4, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0181 : BasePool := (.leaf ⟨((-245, 824, 9968), (7880,
    -6125,
    700), (6160, 7868, -499)), 4, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0182 : BasePool := (.node gPool8p30_pool30Part0180
    gPool8p30_pool30Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0183 : BasePool := (.leaf ⟨((-3445, 1504, -9272), (6080,
    7885,
    -980), (7160, -5972, -3629)), 4, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0184 : BasePool := (.leaf ⟨((-5075, -8488, -1516), (5800,
    -2059,
    -7888), (6380, -4880, 5965)), 4, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0185 : BasePool := (.node gPool8p30_pool30Part0183
    gPool8p30_pool30Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0186 : BasePool := (.node gPool8p30_pool30Part0182
    gPool8p30_pool30Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0187 : BasePool := (.node gPool8p30_pool30Part0179
    gPool8p30_pool30Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0188 : BasePool := (.node gPool8p30_pool30Part0172
    gPool8p30_pool30Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0189 : BasePool := (.node gPool8p30_pool30Part0157
    gPool8p30_pool30Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0190 : BasePool := (.leaf ⟨((-7685, 6380, -580), (-580,
    -1595, -9860), (-6380, -7540, 1595)), 4, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0191 : BasePool := (.leaf ⟨((8845, -580, 4640), (-580,
    9715,
    2320), (-4640, -2320, 8555)), 4, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0192 : BasePool := (.node gPool8p30_pool30Part0190
    gPool8p30_pool30Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0193 : BasePool := (.leaf ⟨((7245, 5520, -4140), (-6624,
    7245, -1932), (1932, 4140, 8901)), 0, 2, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0194 : BasePool := (.leaf ⟨((9545, 1610, -2530), (-2530,
    8855, -3910), (1610, 4370, 8855)), 1, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0195 : BasePool := (.node gPool8p30_pool30Part0193
    gPool8p30_pool30Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0196 : BasePool := (.node gPool8p30_pool30Part0192
    gPool8p30_pool30Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0197 : BasePool := (.leaf ⟨((1495, -5750, 8050), (-8050,
    4025, 4370), (-5750, -7130, -4025)), 1, 0, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0198 : BasePool := (.leaf ⟨((-1495, 9890, 230), (8050,
    1081,
    5842), (5750, 1058, -8119)), 1, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0199 : BasePool := (.node gPool8p30_pool30Part0197
    gPool8p30_pool30Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0200 : BasePool := (.leaf ⟨((-5895, 7830, -2010), (-4710,
    -1305, 8730), (6570, 6090, 4455)), 0, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0201 : BasePool := (.leaf ⟨((-1495, 230, -9890), (5750,
    -8119, -1058), (-8050, -5842, 1081)), 2, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0202 : BasePool := (.node gPool8p30_pool30Part0200
    gPool8p30_pool30Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0203 : BasePool := (.node gPool8p30_pool30Part0199
    gPool8p30_pool30Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0204 : BasePool := (.node gPool8p30_pool30Part0196
    gPool8p30_pool30Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0205 : BasePool := (.leaf ⟨((725, -9880, 1400), (-5800,
    725,
    8120), (-8120, -1400, -5675)),
    1, 0, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0206 : BasePool := (.leaf ⟨((7545, -6570, -90), (-2610,
    -2871, -9222), (6030, 6978, -3879)), 0, 6,
    23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0207 : BasePool := (.node gPool8p30_pool30Part0205
    gPool8p30_pool30Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0208 : BasePool := (.leaf ⟨((3225, -9450, -630), (-9450,
    -3255, 450), (-630, 450, -9975)), 0, 0,
    10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0209 : BasePool := (.leaf ⟨((7545, 6390, 1530), (-6570,
    7305, 1890), (90, -2430, 9705)), 0, 0, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0210 : BasePool := (.node gPool8p30_pool30Part0208
    gPool8p30_pool30Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0211 : BasePool := (.node gPool8p30_pool30Part0207
    gPool8p30_pool30Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0212 : BasePool := (.leaf ⟨((-855, -9330, 3510), (-8910,
    2295, 3930), (-4470, -2790,
    -8505)), 0, 0, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0213 : BasePool := (.leaf ⟨((-5845, -3160, 7480), (40,
    9205,
    3920), (-8120, 2320,
    -5365)), 2, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0214 : BasePool := (.node gPool8p30_pool30Part0212
    gPool8p30_pool30Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0215 : BasePool := (.leaf ⟨((1805, 2780, -9440), (5380,
    -8315, -1420), (-8240,
    -4820, -2995)), 2, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0216 : BasePool := (.leaf ⟨((-5845, 4840, 6520), (-1960,
    6955, -6920), (-7880,
    -5320, -3115)), 4, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0217 : BasePool := (.node gPool8p30_pool30Part0215
    gPool8p30_pool30Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0218 : BasePool := (.node gPool8p30_pool30Part0214
    gPool8p30_pool30Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0219 : BasePool := (.node gPool8p30_pool30Part0211
    gPool8p30_pool30Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0220 : BasePool := (.node gPool8p30_pool30Part0204
    gPool8p30_pool30Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0221 : BasePool := (.leaf ⟨((-3255, 5310, -7830),
    (2214, -7623, -6090), (-9198, -3714, 1305)), 0, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0222 : BasePool := (.leaf ⟨((-3465, -9270, 1470),
    (-1746, -903, -9810), (9222, -3654, -1305)), 0, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0223 : BasePool := (.node gPool8p30_pool30Part0221
    gPool8p30_pool30Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0224 : BasePool := (.leaf ⟨((-1305, -990,
    -9870), (-3654, 9303, -450), (9222, 3546, -1575)), 0, 1, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0225 : BasePool := (.leaf ⟨((5463, -8166,
    1890), (-5250, -1575, 8370), (-6534, -5562, -5145)), 0, 1, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0226 : BasePool := (.node gPool8p30_pool30Part0224
    gPool8p30_pool30Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0227 : BasePool := (.node gPool8p30_pool30Part0223
    gPool8p30_pool30Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0228 : BasePool := (.leaf ⟨((3879, 3630, -8478), (8250,
    2745, 4950), (4122, -8910, -1929)), 0, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0229 : BasePool := (.leaf ⟨((2985, 8730, -3870), (1602,
    -4455, -8814), (-9414, 2010, -2727)), 0, 2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0230 : BasePool := (.node gPool8p30_pool30Part0228
    gPool8p30_pool30Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0231 : BasePool := (.leaf ⟨((6345, 6090, -4770), (-7710,
    5481, -3258), (630, 5742, 8169)), 0, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0232 : BasePool := (.leaf ⟨((-825, -9234, 3762), (8550,
    1287, 5034), (-5130, 3630, 7785)), 0, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0233 : BasePool := (.node gPool8p30_pool30Part0231
    gPool8p30_pool30Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0234 : BasePool := (.node gPool8p30_pool30Part0230
    gPool8p30_pool30Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0235 : BasePool := (.node gPool8p30_pool30Part0227
    gPool8p30_pool30Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0236 : BasePool := (.leaf ⟨((1575, 5562, -8166), (-8370,
    5145, 1890), (5250, 6534, 5463)), 0, 6,
    23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0237 : BasePool := (.leaf ⟨((-6523, -7564, -580), (836,
    -1477, 9860), (-7540, 6380, 1595)), 1, 1, 23,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0238 : BasePool := (.node gPool8p30_pool30Part0236
    gPool8p30_pool30Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0239 : BasePool := (.leaf ⟨((-7795, 5636, 2752), (6020,
    7955, 760), (-1760, 2248, -9589)), 2, 6, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0240 : BasePool := (.leaf ⟨((-4883, 2456, -8380), (8456,
    -1067, -5240), (-2180, -9640, -1555)), 4, 1, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0241 : BasePool := (.node gPool8p30_pool30Part0239
    gPool8p30_pool30Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0242 : BasePool := (.node gPool8p30_pool30Part0238
    gPool8p30_pool30Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0243 : BasePool := (.leaf ⟨((8075, -1880, -5600), (-2584,
    7405, -6212), (5312, 6460, 5491)),
    4, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0244 : BasePool := (.leaf ⟨((3289, 5750, -7498), (-9430,
    1495, -2990), (-598, 8050, 5911)), 4, 2,
    0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0245 : BasePool := (.node gPool8p30_pool30Part0243
    gPool8p30_pool30Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0246 : BasePool := (.leaf ⟨((1305, -4158, -9006), (7830,
    -5145, 3510), (-6090, -7506, 2583)), 0,
    6, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0247 : BasePool := (.leaf ⟨((-7065, -1470, 6930), (6930,
    -3465, 6330), (1470, 9270, 3465)), 0, 0, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0248 : BasePool := (.node gPool8p30_pool30Part0246
    gPool8p30_pool30Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0249 : BasePool := (.node gPool8p30_pool30Part0245
    gPool8p30_pool30Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0250 : BasePool := (.node gPool8p30_pool30Part0242
    gPool8p30_pool30Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0251 : BasePool := (.node gPool8p30_pool30Part0235
    gPool8p30_pool30Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0252 : BasePool := (.node gPool8p30_pool30Part0220
    gPool8p30_pool30Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0253 : BasePool := (.node gPool8p30_pool30Part0189
    gPool8p30_pool30Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0254 : BasePool := (.node gPool8p30_pool30Part0126
    gPool8p30_pool30Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0255 : BasePool := (.leaf ⟨((6601, 6118, -4370),
    (-6118, 7751, 1610), (4370, 1610, 8855)), 1, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0256 : BasePool := (.leaf ⟨((1555, -680, -9860), (680,
    9965, -580), (9860, -580, 1595)), 1, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0257 : BasePool := (.node gPool8p30_pool30Part0255
    gPool8p30_pool30Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0258 : BasePool := (.leaf ⟨((-7795, 5680, -2660), (-6080,
    -7885, 980), (-1540, 2380, 9595)), 4, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0259 : BasePool := (.leaf ⟨((855, 5358, -8406), (-4470,
    -7335,
    -5130), (-8910, 4194, 1767)), 0, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0260 : BasePool := (.node gPool8p30_pool30Part0258
    gPool8p30_pool30Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0261 : BasePool := (.node gPool8p30_pool30Part0257
    gPool8p30_pool30Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0262 : BasePool := (.leaf ⟨((-1575, -822, -9846),
    (9870, -585, -1530), (-450, -9954, 903)), 0, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0263 : BasePool := (.leaf ⟨((5645, 6656, -4892), (4480,
    -7445, -4960), (-6940, 608, -7181)), 2, 5, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0264 : BasePool := (.node gPool8p30_pool30Part0262
    gPool8p30_pool30Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0265 : BasePool := (.leaf ⟨((-9395, 3088, -1516),
    (3440, 8459, -4088), (20, -4360, -9005)), 2, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0266 : BasePool := (.leaf ⟨((-725, -7064, -7048), (8120,
    -4525, 3700), (-5800, -5452, 6061)), 2, 6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0267 : BasePool := (.node gPool8p30_pool30Part0265
    gPool8p30_pool30Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0268 : BasePool := (.node gPool8p30_pool30Part0264
    gPool8p30_pool30Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0269 : BasePool := (.node gPool8p30_pool30Part0261
    gPool8p30_pool30Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0270 : BasePool := (.leaf ⟨((-3115,
    -8584, -4088), (-3880, 5075, -7700), (8680, -812, -4909)), 2, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0271 : BasePool := (.leaf ⟨((3277, 5036,
    8000), (-8236, 5677, -200), (-4640, -6520, 6005)), 4, 1, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0272 : BasePool := (.node gPool8p30_pool30Part0270
    gPool8p30_pool30Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0273 : BasePool := (.leaf ⟨((1907,
    -4700, -8624), (9820, 755, 1760), (-176, -8800, 4757)), 4, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0274 : BasePool := (.leaf ⟨((8005, -5380,
    2660), (-5900, -7867, 1844), (1100, -3044, -9467)), 4, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0275 : BasePool := (.node gPool8p30_pool30Part0273
    gPool8p30_pool30Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0276 : BasePool := (.node gPool8p30_pool30Part0272
    gPool8p30_pool30Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0277 : BasePool := (.leaf ⟨((1305, 9222, -3654), (-7830,
    -1305, -6090), (-6090, 3654, 7047)), 0, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0278 : BasePool := (.leaf ⟨((725, -9976, 232), (8120,
    725,
    5800), (-5800, -232, 8149)), 2, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0279 : BasePool := (.node gPool8p30_pool30Part0277
    gPool8p30_pool30Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0280 : BasePool := (.leaf ⟨((-5543, 5750, 6026), (8326,
    4025, 3818), (-230, 7130, -7015)), 4, 2, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0281 : BasePool := (.leaf ⟨((-4025, 1334, 9062), (-5750,
    7337, -3634), (-7130, -6670, -2185)), 4, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0282 : BasePool := (.node gPool8p30_pool30Part0280
    gPool8p30_pool30Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0283 : BasePool := (.node gPool8p30_pool30Part0279
    gPool8p30_pool30Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0284 : BasePool := (.node gPool8p30_pool30Part0276
    gPool8p30_pool30Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0285 : BasePool := (.node gPool8p30_pool30Part0269
    gPool8p30_pool30Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0286 : BasePool := (.leaf ⟨((-8555, 2320, -4640), (-2320,
    6293, 7424), (4640, 7424, -4843)),
    1, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0287 : BasePool := (.leaf ⟨((3703, 9154, -1610), (-8050,
    4025, 4370), (4646, -322, 8855)), 1, 1, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0288 : BasePool := (.node gPool8p30_pool30Part0286
    gPool8p30_pool30Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0289 : BasePool := (.leaf ⟨((2185, -1702, 9614), (-9430,
    2185, 2530), (-2530, -9614, -1127)), 4, 5,
    0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0290 : BasePool := (.leaf ⟨((3595, 560, 9320), (3440,
    9205,
    -1880), (-8680, 3880, 3115)), 4, 0, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0291 : BasePool := (.node gPool8p30_pool30Part0289
    gPool8p30_pool30Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0292 : BasePool := (.node gPool8p30_pool30Part0288
    gPool8p30_pool30Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0293 : BasePool := (.leaf ⟨((-965, 8380, -5380), (9020,
    -1555, -4040), (-4220, -5240,
    -7405)), 2, 0, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0294 : BasePool := (.leaf ⟨((4887, -4050, -7734), (6534,
    7575, 162), (5790, -5130,
    6345)), 0, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0295 : BasePool := (.node gPool8p30_pool30Part0293
    gPool8p30_pool30Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0296 : BasePool := (.leaf ⟨((-4887, 5790, 6534), (-7734,
    -6345, -162), (4050,
    -5130, 7575)), 0, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0297 : BasePool := (.leaf ⟨((3661, 8848, -2900), (-5840,
    -245, -8120), (-7252,
    4664, 5075)), 1, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0298 : BasePool := (.node gPool8p30_pool30Part0296
    gPool8p30_pool30Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0299 : BasePool := (.node gPool8p30_pool30Part0295
    gPool8p30_pool30Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0300 : BasePool := (.node gPool8p30_pool30Part0292
    gPool8p30_pool30Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0301 : BasePool := (.leaf ⟨((9139, -980, 3952), (4052,
    1235,
    -9064), (400, 9880, 1525)), 1, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0302 : BasePool := (.leaf ⟨((6355, 232, -7724), (-4360,
    -8149, -3832),
    (-6380, 5800, -5075)), 1, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0303 : BasePool := (.node gPool8p30_pool30Part0301
    gPool8p30_pool30Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0304 : BasePool := (.leaf ⟨((-5075, 3832, -7724), (-5800,
    -8149,
    -232), (-6380, 4360, 6355)), 1, 5, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0305 : BasePool := (.leaf ⟨((-1675, -7168, 6776), (-5600,
    6349,
    5332), (-8120, -2900, -5075)), 1, 5, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0306 : BasePool := (.node gPool8p30_pool30Part0304
    gPool8p30_pool30Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0307 : BasePool := (.node gPool8p30_pool30Part0303
    gPool8p30_pool30Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0308 : BasePool := (.leaf ⟨((-4435, 8588, 2584),
    (7220, 1709, 6712), (5320, 4840, -6955)), 2, 5, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0309 : BasePool := (.leaf ⟨((1477, 836, 9860), (-7564,
    6523, 580), (-6380, -7540, 1595)), 4, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0310 : BasePool := (.node gPool8p30_pool30Part0308
    gPool8p30_pool30Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0311 : BasePool := (.leaf ⟨((8555, -1760, -4880), (4640,
    -1613, 8716), (-2320, -9716, -563)), 4, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0312 : BasePool := (.leaf ⟨((5625, 4446, 6978), (-4950,
    -4953, 7146), (6630, -7470, -585)), 0, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0313 : BasePool := (.node gPool8p30_pool30Part0311
    gPool8p30_pool30Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0314 : BasePool := (.node gPool8p30_pool30Part0310
    gPool8p30_pool30Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0315 : BasePool := (.node gPool8p30_pool30Part0307
    gPool8p30_pool30Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0316 : BasePool := (.node gPool8p30_pool30Part0300
    gPool8p30_pool30Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0317 : BasePool := (.node gPool8p30_pool30Part0285
    gPool8p30_pool30Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0318 : BasePool := (.leaf ⟨((-5075, -2552, 8236), (-8600,
    811, -5048), (620, -9640, -2605)), 1, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0319 : BasePool := (.leaf ⟨((6395, -7220, -2660), (6460,
    6917, -3244), (4180, 356, 9083)), 4, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0320 : BasePool := (.node gPool8p30_pool30Part0318
    gPool8p30_pool30Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0321 : BasePool := (.leaf ⟨((-2185, 6670, -7130), (9430,
    3335, 230), (2530, -6670, -7015)), 4, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0322 : BasePool := (.leaf ⟨((2871,
    2610, -9222), (-9570, 1305, -2610), (522, 9570, 2871)), 0, 2, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0323 : BasePool := (.node gPool8p30_pool30Part0321
    gPool8p30_pool30Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0324 : BasePool := (.node gPool8p30_pool30Part0320
    gPool8p30_pool30Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0325 : BasePool := (.leaf ⟨((1305, -9570, 2610), (9918,
    1305, -174), (-174, 2610, 9657)), 0, 3, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0326 : BasePool := (.leaf ⟨((5481,
    -5742, -6090), (-2958, 5481, -7830), (7830, 6090, 1305)), 0, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0327 : BasePool := (.node gPool8p30_pool30Part0325
    gPool8p30_pool30Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0328 : BasePool := (.leaf ⟨((5075, 2552, 8236), (-5800,
    -6061, 5452), (6380, -7540, -1595)), 2, 5, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0329 : BasePool := (.leaf ⟨((7685, 4292, 4756), (-580,
    -6931, 7192), (6380, -5800, -5075)), 2, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0330 : BasePool := (.node gPool8p30_pool30Part0328
    gPool8p30_pool30Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0331 : BasePool := (.node gPool8p30_pool30Part0327
    gPool8p30_pool30Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0332 : BasePool := (.node gPool8p30_pool30Part0324
    gPool8p30_pool30Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0333 : BasePool := (.leaf ⟨((-5075, 8584, 812), (8120,
    5075,
    -2900), (-2900, -812, -9541)), 2, 5,
    18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0334 : BasePool := (.leaf ⟨((-493, 9860, 1624), (580,
    -1595,
    9860), (9976, 580, -493)), 2, 3, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0335 : BasePool := (.node gPool8p30_pool30Part0333
    gPool8p30_pool30Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0336 : BasePool := (.leaf ⟨((1363, -8120, 5684), (-8120,
    -4205, -4060), (5684, -4060, -7163)), 2, 2, 10,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0337 : BasePool := (.leaf ⟨((-3277, 9164, -2320), (8236,
    3973, 4060), (4640, -580, -8845)), 1, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0338 : BasePool := (.node gPool8p30_pool30Part0336
    gPool8p30_pool30Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0339 : BasePool := (.node gPool8p30_pool30Part0335
    gPool8p30_pool30Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0340 : BasePool := (.leaf ⟨((1305, 9570, 2610), (-9810,
    855,
    1770), (1470, -2790, 9495)), 0, 0, 8,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0341 : BasePool := (.leaf ⟨((-2185, -3634, 9062), (6670,
    -7337, -1334), (7130, 5750, 4025)), 1, 6, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0342 : BasePool := (.node gPool8p30_pool30Part0340
    gPool8p30_pool30Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0343 : BasePool := (.leaf ⟨((2185, 2530, -9430), (-1058,
    -9545, -2806), (-9706, 1610, -1817)), 2, 3, 0,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0344 : BasePool := (.leaf ⟨((-6233, 6670, 4094), (-7406,
    -3335, -5842), (-2530, -6670, 7015)), 2, 3, 0,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0345 : BasePool := (.node gPool8p30_pool30Part0343
    gPool8p30_pool30Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0346 : BasePool := (.node gPool8p30_pool30Part0342
    gPool8p30_pool30Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0347 : BasePool := (.node gPool8p30_pool30Part0339
    gPool8p30_pool30Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0348 : BasePool := (.node gPool8p30_pool30Part0332
    gPool8p30_pool30Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0349 : BasePool := (.leaf ⟨((-3255, 1890, -9270), (8370,
    5145, -1890), (4410,
    -8370, -3255)), 0, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0350 : BasePool := (.leaf ⟨((4795, 8260, -2980), (-6940,
    5645, 4480), (5380, -80,
    8435)), 2, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0351 : BasePool := (.node gPool8p30_pool30Part0349
    gPool8p30_pool30Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0352 : BasePool := (.leaf ⟨((7685, -3980, 5020), (6380,
    4045, -6560), (580, 8240,
    5645)), 4, 0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0353 : BasePool := (.leaf ⟨((-5125, -6500, 5620), (-5380,
    -2675, -8000), (6700, -7120,
    -2125)), 4, 0, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0354 : BasePool := (.node gPool8p30_pool30Part0352
    gPool8p30_pool30Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0355 : BasePool := (.node gPool8p30_pool30Part0351
    gPool8p30_pool30Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0356 : BasePool := (.leaf ⟨((-5625, -6630, 4950), (-630,
    -5625, -8250),
    (8250, -4950, 2745)), 0, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0357 : BasePool := (.leaf ⟨((825, 5130, -8550), (5130,
    -7575, -4050),
    (-8550, -4050, -3255)), 0, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0358 : BasePool := (.node gPool8p30_pool30Part0356
    gPool8p30_pool30Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0359 : BasePool := (.leaf ⟨((2285, -4420, 8680), (5380,
    8005,
    2660), (-8120, 4060, 4205)), 2, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0360 : BasePool := (.leaf ⟨((-3605, 5840, 7280), (9040,
    245,
    4280),
    (2320, 8120, -5365)), 4, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0361 : BasePool := (.node gPool8p30_pool30Part0359
    gPool8p30_pool30Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0362 : BasePool := (.node gPool8p30_pool30Part0358
    gPool8p30_pool30Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0363 : BasePool := (.node gPool8p30_pool30Part0355
    gPool8p30_pool30Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0364 : BasePool := (.leaf ⟨((685, -9880, -1420),
    (-5720, -1555, 8060), (-8180, 260, -5755)), 4, 0, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0365 : BasePool := (.leaf ⟨((7545, 3870, 5310), (3258,
    -9225, 2094), (5706, 150, -8217)), 0, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0366 : BasePool := (.node gPool8p30_pool30Part0364
    gPool8p30_pool30Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0367 : BasePool := (.leaf ⟨((9639, 1530, 2202), (1890,
    -9705, -1530), (1902, 1890, -9639)), 0, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0368 : BasePool := (.leaf ⟨((-5337, -6570, 5334), (8334,
    -2985, 4662), (-1470, 6930, 7065)), 0, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0369 : BasePool := (.node gPool8p30_pool30Part0367
    gPool8p30_pool30Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0370 : BasePool := (.node gPool8p30_pool30Part0366
    gPool8p30_pool30Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0371 : BasePool := (.leaf ⟨((1305, -1470,
    -9810), (-9222, 3465, -1746), (3654, 9270, -903)), 0, 2, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0372 : BasePool := (.leaf ⟨((-5577, -8190,
    1386), (7686, -4455, 4602), (-3150, 3630, 8775)), 0, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0373 : BasePool := (.node gPool8p30_pool30Part0371
    gPool8p30_pool30Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0374 : BasePool := (.leaf ⟨((8679,
    -4770, -1422), (-2790, -2295, -9330), (4122, 8490, -3321)), 0, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0375 : BasePool := (.leaf ⟨((5415,
    3870, -7470), (-342, -8775, -4794), (-8406, 2850, -4617)), 0, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0376 : BasePool := (.node gPool8p30_pool30Part0374
    gPool8p30_pool30Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0377 : BasePool := (.node gPool8p30_pool30Part0373
    gPool8p30_pool30Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0378 : BasePool := (.node gPool8p30_pool30Part0370
    gPool8p30_pool30Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0379 : BasePool := (.node gPool8p30_pool30Part0363
    gPool8p30_pool30Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0380 : BasePool := (.node gPool8p30_pool30Part0348
    gPool8p30_pool30Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0381 : BasePool := (.node gPool8p30_pool30Part0317
    gPool8p30_pool30Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0382 : BasePool := (.leaf ⟨((-855, -9570, 2790), (7302,
    1305, 6714), (-6786, 2610,
    6873)), 0, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0383 : BasePool := (.leaf ⟨((-441, -4050, 9138), (9270,
    3255, 1890), (-3738, 8550, 3609)),
    0, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0384 : BasePool := (.node gPool8p30_pool30Part0382
    gPool8p30_pool30Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0385 : BasePool := (.leaf ⟨((-1305, 9870, 990), (-9222,
    -1575, 3546), (3654, -450, 9303)),
    0, 3, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0386 : BasePool := (.leaf ⟨((2439, -150, -9702), (-3090,
    -9495, -630), (-9198, 3150, -2361)), 0,
    3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0387 : BasePool := (.node gPool8p30_pool30Part0385
    gPool8p30_pool30Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0388 : BasePool := (.node gPool8p30_pool30Part0384
    gPool8p30_pool30Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0389 : BasePool := (.leaf ⟨((-5415, 6930, 4770), (-8298,
    -3465, -4386), (-1386, -6330,
    7623)), 0, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0390 : BasePool := (.leaf ⟨((2295, -8910, -3930), (-7830,
    -4089, 4698), (-5790, 1998,
    -7911)), 0, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0391 : BasePool := (.node gPool8p30_pool30Part0389
    gPool8p30_pool30Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0392 : BasePool := (.leaf ⟨((3245, 2600, 9100), (2600,
    9005,
    -3500), (-9100,
    3500, 2245)), 2, 0, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0393 : BasePool := (.leaf ⟨((-3245, -5900, 7400), (1100,
    -8005, -5900), (9400,
    -1100, 3245)), 2, 0, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0394 : BasePool := (.node gPool8p30_pool30Part0392
    gPool8p30_pool30Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0395 : BasePool := (.node gPool8p30_pool30Part0391
    gPool8p30_pool30Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0396 : BasePool := (.node gPool8p30_pool30Part0388
    gPool8p30_pool30Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0397 : BasePool := (.leaf ⟨((595, -8680, 4940), (-9880,
    -1235, -980), (1460, -4820, -8645)), 4, 0, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0398 : BasePool := (.leaf ⟨((-855, -2790, 9570), (6786,
    6873,
    2610), (-7302, 6714, 1305)), 0, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0399 : BasePool := (.node gPool8p30_pool30Part0397
    gPool8p30_pool30Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0400 : BasePool := (.leaf ⟨((-729, 9678, -2430), (9978,
    729,
    -90), (90, -2430, -9705)), 0, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0401 : BasePool := (.leaf ⟨((9657, -2010, -1674), (174,
    -5895, 8082),
    (-2610, -7830, -5655)), 0, 2, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0402 : BasePool := (.node gPool8p30_pool30Part0400
    gPool8p30_pool30Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0403 : BasePool := (.node gPool8p30_pool30Part0399
    gPool8p30_pool30Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0404 : BasePool := (.leaf ⟨((231, 6570, -7542), (-8190,
    4455, 3630), (5742, 6090, 5481)), 0, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0405 : BasePool := (.leaf ⟨((903, 9270, 3654), (1746,
    3465,
    -9222), (-9810, 1470, -1305)), 0, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0406 : BasePool := (.node gPool8p30_pool30Part0404
    gPool8p30_pool30Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0407 : BasePool := (.leaf ⟨((-1305, 9870, -990), (-9222,
    -1575, -3546), (-3654, 450, 9303)), 0, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0408 : BasePool := (.leaf ⟨((-1305, -5130, -8490), (9918,
    -825, -1026), (-174, -8550, 5193)), 0, 2, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0409 : BasePool := (.node gPool8p30_pool30Part0407
    gPool8p30_pool30Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0410 : BasePool := (.node gPool8p30_pool30Part0406
    gPool8p30_pool30Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0411 : BasePool := (.node gPool8p30_pool30Part0403
    gPool8p30_pool30Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0412 : BasePool := (.node gPool8p30_pool30Part0396
    gPool8p30_pool30Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0413 : BasePool := (.leaf ⟨((-3753, -6570, 6546), (9054,
    -1065, 4122), (-2010, 7470, 6345)), 0, 2, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0414 : BasePool := (.leaf ⟨((-5481, -8370, -42), (7830,
    -5145, 3510), (-2958, 1890, 9369)), 0, 3, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0415 : BasePool := (.node gPool8p30_pool30Part0413
    gPool8p30_pool30Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0416 : BasePool := (.leaf ⟨((2439, 6390, -7302), (3870,
    -7545, -5310), (-8898, -1530, -4311)), 0, 3, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0417 : BasePool := (.leaf ⟨((-7335, -1770, -6570), (-498,
    -9495, 3114), (-6786, 2610, 6873)), 0, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0418 : BasePool := (.node gPool8p30_pool30Part0416
    gPool8p30_pool30Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0419 : BasePool := (.node gPool8p30_pool30Part0415
    gPool8p30_pool30Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0420 : BasePool := (.leaf ⟨((2439, -8490, 4698), (-9570,
    -1305, 2610), (-1602, -5130, -8439)), 0, 3, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0421 : BasePool := (.leaf ⟨((-9801, -2010, 18), (930,
    -4455,
    8910), (-1782, 8730, 4551)), 0, 3, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0422 : BasePool := (.node gPool8p30_pool30Part0420
    gPool8p30_pool30Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0423 : BasePool := (.leaf ⟨((-3255, 9450, 450), (5310,
    1431,
    8358), (7830, 2958, -5481)), 0, 5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0424 : BasePool := (.leaf ⟨((5145, 1890, 8370), (3510,
    -9369, -42), (7830, 2958, -5481)), 0, 5, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0425 : BasePool := (.node gPool8p30_pool30Part0423
    gPool8p30_pool30Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0426 : BasePool := (.node gPool8p30_pool30Part0422
    gPool8p30_pool30Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0427 : BasePool := (.node gPool8p30_pool30Part0419
    gPool8p30_pool30Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0428 : BasePool := (.leaf ⟨((1305, -9198, -3714), (-7830,
    -3255, 5310), (-6090, 2214, -7623)), 0,
    5, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0429 : BasePool := (.leaf ⟨((-5895, 2682, 7626), (-7470,
    -5415, -3870), (3090, -7974, 5193)), 0, 5,
    22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0430 : BasePool := (.node gPool8p30_pool30Part0428
    gPool8p30_pool30Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0431 : BasePool := (.leaf ⟨((-5655, 6786, -4698), (7290,
    6777, 1014), (3870, -2850, -8775)), 0,
    6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0432 : BasePool := (.leaf ⟨((-1305, 6714, -7302), (2610,
    -6873, -6786), (-9570, -2790, -855)), 0, 6, 8,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0433 : BasePool := (.node gPool8p30_pool30Part0431
    gPool8p30_pool30Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0434 : BasePool := (.node gPool8p30_pool30Part0430
    gPool8p30_pool30Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0435 : BasePool := (.leaf ⟨((-9225, 2094, 3258), (-150,
    8217, -5706), (-3870, -5310,
    -7545)), 0, 6, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0436 : BasePool := (.leaf ⟨((3851, -8632, -3280), (200,
    -3475, 9380), (-9232, -3676,
    -1165)), 1, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0437 : BasePool := (.node gPool8p30_pool30Part0435
    gPool8p30_pool30Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0438 : BasePool := (.leaf ⟨((-1715, 9580, 2320), (-8852,
    -461, -4640), (-4336,
    -2848, 8555)), 1, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0439 : BasePool := (.leaf ⟨((5075, 7700, -3880), (-812,
    4909, 8680), (8584, -4088,
    3115)), 1, 1, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0440 : BasePool := (.node gPool8p30_pool30Part0438
    gPool8p30_pool30Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0441 : BasePool := (.node gPool8p30_pool30Part0437
    gPool8p30_pool30Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0442 : BasePool := (.node gPool8p30_pool30Part0434
    gPool8p30_pool30Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0443 : BasePool := (.node gPool8p30_pool30Part0427
    gPool8p30_pool30Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0444 : BasePool := (.node gPool8p30_pool30Part0412
    gPool8p30_pool30Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0445 : BasePool := (.leaf ⟨((-6349, -5332, 5600),
    (2900, 5075, 8120), (-7168, 6776, -1675)), 1, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0446 : BasePool := (.leaf ⟨((-685, -1420, -9880),
    (9484, 2995, -1088), (3112, -9440, 1141)), 1, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0447 : BasePool := (.node gPool8p30_pool30Part0445
    gPool8p30_pool30Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0448 : BasePool := (.leaf ⟨((7795, -1280, -6140),
    (-224, -9845, 1768), (-6268, -1240, -7699)), 1, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0449 : BasePool := (.leaf ⟨((-8845, 4292, 1856),
    (-4540, -6931, -5608), (-1120, -5800, 8075)), 1, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0450 : BasePool := (.node gPool8p30_pool30Part0448
    gPool8p30_pool30Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0451 : BasePool := (.node gPool8p30_pool30Part0447
    gPool8p30_pool30Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0452 : BasePool := (.leaf ⟨((-9395,
    1516, 3088), (-20, -9005, 4360), (3440, 4088, 8459)), 1, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0453 : BasePool := (.leaf ⟨((4805, -2020,
    8540), (-1420, -9787, -1516), (8660, -484, -4987)), 1, 5, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0454 : BasePool := (.node gPool8p30_pool30Part0452
    gPool8p30_pool30Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0455 : BasePool := (.leaf ⟨((-725,
    7384, 6712), (-8120, 3475, -4700), (-5800, -5788, 5741)), 1, 5, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0456 : BasePool := (.leaf ⟨((-595, 9908,
    1256), (1460, 1331, -9808), (-9880, -400, -1525)), 1, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0457 : BasePool := (.node gPool8p30_pool30Part0455
    gPool8p30_pool30Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0458 : BasePool := (.node gPool8p30_pool30Part0454
    gPool8p30_pool30Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0459 : BasePool := (.node gPool8p30_pool30Part0451
    gPool8p30_pool30Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0460 : BasePool := (.leaf ⟨((-755, 8572, 5104), (-9860,
    -1421, 928), (1520, -4960, 8555)), 1, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0461 : BasePool := (.leaf ⟨((1267, 4060, 9056), (8540,
    4205,
    -3080), (-5056, 8120, -2933)), 2, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0462 : BasePool := (.node gPool8p30_pool30Part0460
    gPool8p30_pool30Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0463 : BasePool := (.leaf ⟨((2677, -9320, -2464), (-9640,
    -2605, -620), (-64, 2540, -9677)), 2, 2, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0464 : BasePool := (.leaf ⟨((1901, 9800, -668), (232,
    -725,
    -9976), (-9820, 1880, -365)), 2, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0465 : BasePool := (.node gPool8p30_pool30Part0463
    gPool8p30_pool30Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0466 : BasePool := (.node gPool8p30_pool30Part0462
    gPool8p30_pool30Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0467 : BasePool := (.leaf ⟨((-7885, -1504, -5972), (6080,
    -3445, -7160), (-980, -9272, 3629)), 2, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0468 : BasePool := (.leaf ⟨((755, 9860, -1520), (7300,
    493,
    6824), (6800, -1624, -7157)), 2, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0469 : BasePool := (.node gPool8p30_pool30Part0467
    gPool8p30_pool30Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0470 : BasePool := (.leaf ⟨((2005, -200, 9800), (5720,
    8147,
    -1004), (-7960, 5804, 1747)), 2, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0471 : BasePool := (.leaf ⟨((-3835, 7748, -5036), (8980,
    4411, -52), (2180, -4540, -8645)), 2, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0472 : BasePool := (.node gPool8p30_pool30Part0470
    gPool8p30_pool30Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0473 : BasePool := (.node gPool8p30_pool30Part0469
    gPool8p30_pool30Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0474 : BasePool := (.node gPool8p30_pool30Part0466
    gPool8p30_pool30Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0475 : BasePool := (.node gPool8p30_pool30Part0459
    gPool8p30_pool30Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0476 : BasePool := (.leaf ⟨((2675, 9104, 3172), (7120,
    -4085, 5720), (6500, 728, -7571)), 2,
    5, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0477 : BasePool := (.leaf ⟨((3605, 5840, -7280), (-7280,
    6643, 1724), (5840, 4676, 6643)), 2, 5, 23,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0478 : BasePool := (.node gPool8p30_pool30Part0476
    gPool8p30_pool30Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0479 : BasePool := (.leaf ⟨((-7379, 5228, 4280), (620,
    6835,
    -7280), (-6728, -5104, -5365)), 4, 1,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0480 : BasePool := (.leaf ⟨((5435, 580, 8380), (3892,
    -9019,
    -1900), (7444, 4292, -5125)), 4, 1, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0481 : BasePool := (.node gPool8p30_pool30Part0479
    gPool8p30_pool30Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0482 : BasePool := (.node gPool8p30_pool30Part0478
    gPool8p30_pool30Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0483 : BasePool := (.leaf ⟨((-5645, 80, -8260), (-2864,
    9365, 2048), (7748, 3520, -5261)), 4,
    2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0484 : BasePool := (.leaf ⟨((-1421, -8320, 5372), (928,
    -5515, -8296), (9860, -680, 1555)), 4, 2, 18,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0485 : BasePool := (.node gPool8p30_pool30Part0483
    gPool8p30_pool30Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0486 : BasePool := (.leaf ⟨((4915, 7220, 4880), (-6196,
    6835, -3872), (-6128, -1120, 7829)), 4, 3,
    17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0487 : BasePool := (.leaf ⟨((2995, 1280, -9460), (6016,
    7445, 2912), (7412, -6560, 1459)), 4, 3, 24,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0488 : BasePool := (.node gPool8p30_pool30Part0486
    gPool8p30_pool30Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0489 : BasePool := (.node gPool8p30_pool30Part0485
    gPool8p30_pool30Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0490 : BasePool := (.node gPool8p30_pool30Part0482
    gPool8p30_pool30Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0491 : BasePool := (.leaf ⟨((365, -3620, -9320), (356,
    9325,
    -3608), (9992, -200,
    469)), 4, 3, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0492 : BasePool := (.leaf ⟨((-4595, 4928, -7396), (4640,
    -5771, -6728), (-7580, -6520,
    365)), 4, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0493 : BasePool := (.node gPool8p30_pool30Part0491
    gPool8p30_pool30Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0494 : BasePool := (.leaf ⟨((245, -7880, 6160), (9800,
    -1043, -1724), (2000, 6076,
    7693)), 4, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0495 : BasePool := (.leaf ⟨((2125, 9632, 1676), (-8000,
    2699, -5368), (-5620, -200,
    8275)), 4, 5, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0496 : BasePool := (.node gPool8p30_pool30Part0494
    gPool8p30_pool30Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0497 : BasePool := (.node gPool8p30_pool30Part0493
    gPool8p30_pool30Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0498 : BasePool := (.leaf ⟨((3335, 1334, -9338), (-6670,
    7337, -1334),
    (6670, 6670, 3335)), 2, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0499 : BasePool := (.leaf ⟨((5037, -8280, 2484), (8280,
    3795, -4140), (2484,
    4140, 8763)), 0, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0500 : BasePool := (.node gPool8p30_pool30Part0498
    gPool8p30_pool30Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0501 : BasePool := (.leaf ⟨((7337, 3910, 5566), (-1334,
    8855, -4462), (-6670,
    2530, 7015)), 4, 2, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0502 : BasePool := (.leaf ⟨((725, -5800, 8120), (-1880,
    -8075, -5600), (9800, -1120,
    -1675)), 1, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0503 : BasePool := (.node gPool8p30_pool30Part0501
    gPool8p30_pool30Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0504 : BasePool := (.node gPool8p30_pool30Part0500
    gPool8p30_pool30Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0505 : BasePool := (.node gPool8p30_pool30Part0497
    gPool8p30_pool30Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0506 : BasePool := (.node gPool8p30_pool30Part0490
    gPool8p30_pool30Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0507 : BasePool := (.node gPool8p30_pool30Part0475
    gPool8p30_pool30Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0508 : BasePool := (.node gPool8p30_pool30Part0444
    gPool8p30_pool30Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0509 : BasePool := (.node gPool8p30_pool30Part0381
    gPool8p30_pool30Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p30_pool30Part0510 : BasePool := (.node gPool8p30_pool30Part0254
    gPool8p30_pool30Part0509)

/-- Generated certificate root. -/
noncomputable def pool30 : BasePool := gPool8p30_pool30Part0510

theorem pool30_ok : poolValid 23 29 dirs23 dirs29 pool30 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
