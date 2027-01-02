/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p74 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool74` for the quad geo pool8p74 case. -/
noncomputable abbrev gPool8p74_pool74Part0000 : BasePool := (.leaf ⟨((6293, 7424, 2320), (-7424,
    4843, 4640), (2320, -4640, 8555)), 2, 1, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0001 : BasePool := (.leaf ⟨((-6233, -4094, 6670), (-2530,
    -7015,
    -6670), (7406, -5842, 3335)), 1, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0002 : BasePool := (.node gPool8p74_pool74Part0000
    gPool8p74_pool74Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0003 : BasePool := (.leaf ⟨((-3605, -2320, 9040), (-7280,
    -5365, -4280), (5840, -8120, 245)), 3, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0004 : BasePool := (.leaf ⟨((7435, -6520, -1520), (-6280,
    -6005, -4960), (2320, 4640, -8555)), 3, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0005 : BasePool := (.node gPool8p74_pool74Part0003
    gPool8p74_pool74Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0006 : BasePool := (.node gPool8p74_pool74Part0002
    gPool8p74_pool74Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0007 : BasePool := (.leaf ⟨((2605, 6740,
    6920), (-8660, 4805, -1420), (-4280, -5620, 7085)), 4, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0008 : BasePool := (.leaf ⟨((-1925, 4700,
    -8620), (-9380, -3475, 200), (-2900, 8120, 5075)), 4, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0009 : BasePool := (.node gPool8p74_pool74Part0007
    gPool8p74_pool74Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0010 : BasePool := (.leaf ⟨((-9705,
    1530, 1890), (1890, 9639, 1902), (-1530, 2202, -9639)), 0, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0011 : BasePool := (.leaf ⟨((-9495, 738,
    -3066), (630, 9975, 450), (3090, 234, -9513)), 0, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0012 : BasePool := (.node gPool8p74_pool74Part0010
    gPool8p74_pool74Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0013 : BasePool := (.node gPool8p74_pool74Part0009
    gPool8p74_pool74Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0014 : BasePool := (.node gPool8p74_pool74Part0006
    gPool8p74_pool74Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0015 : BasePool := (.leaf ⟨((-3321, 1422, 9330), (-4122,
    8679, -2790), (-8490, -4770, -2295)), 0, 1, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0016 : BasePool := (.leaf ⟨((5481, 2958, -7830), (42,
    -9369,
    -3510), (-8370, 1890, -5145)), 0, 1, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0017 : BasePool := (.node gPool8p74_pool74Part0015
    gPool8p74_pool74Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0018 : BasePool := (.leaf ⟨((-8631, 4842, 1470), (-5058,
    -8169, -2790), (-150, -3150, 9495)), 0, 1, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0019 : BasePool := (.leaf ⟨((-9705, 1386, 1998), (1890,
    -873, 9786), (1530, 9870, 585)), 0, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0020 : BasePool := (.node gPool8p74_pool74Part0018
    gPool8p74_pool74Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0021 : BasePool := (.node gPool8p74_pool74Part0017
    gPool8p74_pool74Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0022 : BasePool := (.leaf ⟨((4455, 4374, -7818), (-8910,
    1257, -4374), (-930, 8910, 4455)), 0, 5, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0023 : BasePool := (.leaf ⟨((-5387, -6800, 4984), (8240,
    -2995, 4820), (-1784, 6700, 7213)), 1, 2, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0024 : BasePool := (.node gPool8p74_pool74Part0022
    gPool8p74_pool74Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0025 : BasePool := (.leaf ⟨((9605, -2020, 1940), (-1940,
    -9797, -596), (2020, 196, -9797)), 1, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0026 : BasePool := (.leaf ⟨((-4205, 1624, 8932), (3080,
    9515, -280), (-8540, 2632, -4499)), 1, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0027 : BasePool := (.node gPool8p74_pool74Part0025
    gPool8p74_pool74Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0028 : BasePool := (.node gPool8p74_pool74Part0024
    gPool8p74_pool74Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0029 : BasePool := (.node gPool8p74_pool74Part0021
    gPool8p74_pool74Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0030 : BasePool := (.node gPool8p74_pool74Part0014
    gPool8p74_pool74Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0031 : BasePool := (.leaf ⟨((2125, -9716, -1088), (5620,
    2125, -8000), (8000, 1088,
    5909)), 1, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0032 : BasePool := (.leaf ⟨((2827, -2864, -9160), (1936,
    9523, -2380), (9400, -1100,
    3245)), 2, 1, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0033 : BasePool := (.node gPool8p74_pool74Part0031
    gPool8p74_pool74Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0034 : BasePool := (.leaf ⟨((-6635, 2320, -7120), (7472,
    1421, -6500), (-496,
    -9628, -2675)), 2, 1, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0035 : BasePool := (.leaf ⟨((-557, 7340, -6776), (-8980,
    2605, 3560), (4376, 6280,
    6443)), 3, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0036 : BasePool := (.node gPool8p74_pool74Part0034
    gPool8p74_pool74Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0037 : BasePool := (.node gPool8p74_pool74Part0033
    gPool8p74_pool74Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0038 : BasePool := (.leaf ⟨((3541, 8600, 3688), (1912,
    -4525, 8716), (9160,
    -2380, -3245)), 3, 2, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0039 : BasePool := (.leaf ⟨((-755, -9820, -1760), (4700,
    -1907, 8624), (-8800,
    -176, 4757)), 3, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0040 : BasePool := (.node gPool8p74_pool74Part0038
    gPool8p74_pool74Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0041 : BasePool := (.leaf ⟨((-3245, 8180, -4760), (5900,
    5683, 5744), (7400,
    -944, -6667)), 3, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0042 : BasePool := (.leaf ⟨((3605, 3568, 8624), (5840,
    6349,
    -5068), (-7280, 6860,
    205)), 3, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0043 : BasePool := (.node gPool8p74_pool74Part0041
    gPool8p74_pool74Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0044 : BasePool := (.node gPool8p74_pool74Part0040
    gPool8p74_pool74Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0045 : BasePool := (.node gPool8p74_pool74Part0037
    gPool8p74_pool74Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0046 : BasePool := (.leaf ⟨((-1555, 6136, 7748), (-5720,
    -6955,
    4360), (8060, -3752, 4589)), 3, 5, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0047 : BasePool := (.leaf ⟨((-4717, -7256, 5020), (8744,
    -3083,
    3760), (-1180, 6160, 7795)), 4, 1, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0048 : BasePool := (.node gPool8p74_pool74Part0046
    gPool8p74_pool74Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0049 : BasePool := (.leaf ⟨((-9043, -4280, 76), (-200,
    245,
    -10000), (4276, -9040, -307)), 4, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0050 : BasePool := (.leaf ⟨((-755, 6800, -7300), (-9040,
    -3563,
    -2384), (-4220, 6416, 6413)), 4, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0051 : BasePool := (.node gPool8p74_pool74Part0049
    gPool8p74_pool74Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0052 : BasePool := (.node gPool8p74_pool74Part0048
    gPool8p74_pool74Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0053 : BasePool := (.leaf ⟨((-9205, 3880, -560),
    (3880, 8813, -2716), (-560, -2716, -9613)), 4, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0054 : BasePool := (.leaf ⟨((9355, -3256, -1408), (3080,
    5485, 7780), (-1760, -7708, 6131)), 4, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0055 : BasePool := (.node gPool8p74_pool74Part0053
    gPool8p74_pool74Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0056 : BasePool := (.leaf ⟨((-9845, 224, -1768), (1280,
    7795, -6140), (1240, -6268, -7699)), 4, 5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0057 : BasePool := (.leaf ⟨((8645, 4732, -1724), (-4940,
    7301,
    -4732), (-980, 4940, 8645)), 4, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0058 : BasePool := (.node gPool8p74_pool74Part0056
    gPool8p74_pool74Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0059 : BasePool := (.node gPool8p74_pool74Part0055
    gPool8p74_pool74Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0060 : BasePool := (.node gPool8p74_pool74Part0052
    gPool8p74_pool74Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0061 : BasePool := (.node gPool8p74_pool74Part0045
    gPool8p74_pool74Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0062 : BasePool := (.node gPool8p74_pool74Part0030
    gPool8p74_pool74Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0063 : BasePool := (.leaf ⟨((9005, -3476, 2632), (4180,
    5165, -7480), (1240, 7832, 6101)), 4, 5, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0064 : BasePool := (.leaf ⟨((9995,
    400, -200), (-400, 5995, -8000), (-200, 8000, 6005)), 4, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0065 : BasePool := (.node gPool8p74_pool74Part0063
    gPool8p74_pool74Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0066 : BasePool := (.leaf ⟨((7867,
    -3044, -5380), (1844, 9467, -2660), (5900, 1100, 8005)), 2, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0067 : BasePool := (.leaf ⟨((7955, -580,
    -6040), (-4220, -7685, -4820), (-4360, 6380, -6355)), 1, 0, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0068 : BasePool := (.node gPool8p74_pool74Part0066
    gPool8p74_pool74Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0069 : BasePool := (.node gPool8p74_pool74Part0065
    gPool8p74_pool74Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0070 : BasePool := (.leaf ⟨((4089, -4698, -7830), (4698,
    8439, -2610), (7830, -2610, 5655)), 0, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0071 : BasePool := (.leaf ⟨((3465, -1470, 9270), (-6930,
    -7065, 1470), (6330, -6930, -3465)), 0, 0, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0072 : BasePool := (.node gPool8p74_pool74Part0070
    gPool8p74_pool74Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0073 : BasePool := (.leaf ⟨((2185, 1058, -9706), (-2530,
    -9545, -1610), (-9430, 2806, -1817)), 4, 5, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0074 : BasePool := (.leaf ⟨((-955, -6860, 7220), (6460,
    -5947, -4796), (7580, 4204, 4997)), 3, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0075 : BasePool := (.node gPool8p74_pool74Part0073
    gPool8p74_pool74Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0076 : BasePool := (.node gPool8p74_pool74Part0072
    gPool8p74_pool74Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0077 : BasePool := (.node gPool8p74_pool74Part0069
    gPool8p74_pool74Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0078 : BasePool := (.leaf ⟨((4347, 6900, 5796), (-4140,
    7245, -5520), (-8004, 0, 6003)), 0,
    2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0079 : BasePool := (.leaf ⟨((-4147, -7540, -5104),
    (-6380,
    -1595, 7540), (-6496, 6380, -4147)), 1, 3,
    20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0080 : BasePool := (.node gPool8p74_pool74Part0078
    gPool8p74_pool74Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0081 : BasePool := (.leaf ⟨((6061, 5452, 5800), (7540,
    -1595, -6380), (-2552, 8236, -5075)), 1,
    4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0082 : BasePool := (.leaf ⟨((-5075, -812, -8584), (2900,
    -9541, -812), (-8120, -2900, 5075)), 2, 6, 5,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0083 : BasePool := (.node gPool8p74_pool74Part0081
    gPool8p74_pool74Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0084 : BasePool := (.node gPool8p74_pool74Part0080
    gPool8p74_pool74Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0085 : BasePool := (.leaf ⟨((-725, 8120, 5800), (-9976,
    -725, -232), (232, -5800, 8149)), 3,
    3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0086 : BasePool := (.leaf ⟨((8845, -4640, -580), (-2320,
    -3277, -9164), (4060, 8236, -3973)), 2, 6, 13,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0087 : BasePool := (.node gPool8p74_pool74Part0085
    gPool8p74_pool74Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0088 : BasePool := (.leaf ⟨((7337, 5750, 3634), (-1334,
    -4025, 9062), (6670, -7130, -2185)), 2, 3, 0,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0089 : BasePool := (.leaf ⟨((-9913, -1334, 230), (230,
    -3335, -9430), (1334, -9338, 3335)), 3, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0090 : BasePool := (.node gPool8p74_pool74Part0088
    gPool8p74_pool74Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0091 : BasePool := (.node gPool8p74_pool74Part0087
    gPool8p74_pool74Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0092 : BasePool := (.node gPool8p74_pool74Part0084
    gPool8p74_pool74Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0093 : BasePool := (.node gPool8p74_pool74Part0077
    gPool8p74_pool74Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0094 : BasePool := (.leaf ⟨((-5075, -6380, -5800), (8236,
    -1595, -5452), (2552,
    -7540, 6061)), 2, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0095 : BasePool := (.leaf ⟨((-8855, -3910, 2530), (-3910,
    3289, -8602), (2530,
    -8602, -4439)), 3, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0096 : BasePool := (.node gPool8p74_pool74Part0094
    gPool8p74_pool74Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0097 : BasePool := (.leaf ⟨((-9715, -2020, 1280), (-580,
    -3205, -9460),
    (2320, -9260, 2995)), 1, 0, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0098 : BasePool := (.leaf ⟨((595, 8680, 4940), (9880,
    -1235,
    980), (1460,
    4820, -8645)), 2, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0099 : BasePool := (.node gPool8p74_pool74Part0097
    gPool8p74_pool74Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0100 : BasePool := (.node gPool8p74_pool74Part0096
    gPool8p74_pool74Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0101 : BasePool := (.leaf ⟨((-4595, 3280, -8260), (8480,
    -1165,
    -5180), (-2660, -9380, -2245)), 2, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0102 : BasePool := (.leaf ⟨((-9205, -40, 3920), (3160,
    5845,
    7480), (-2320, 8120, -5365)), 1, 0, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0103 : BasePool := (.node gPool8p74_pool74Part0101
    gPool8p74_pool74Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0104 : BasePool := (.leaf ⟨((1925, 9380, 2900), (4700,
    -3475,
    8120), (8620, -200, -5075)), 1, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0105 : BasePool := (.leaf ⟨((-9005, 4360, 20), (1240,
    2605,
    -9580),
    (-4180, -8620, -2885)), 2, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0106 : BasePool := (.node gPool8p74_pool74Part0104
    gPool8p74_pool74Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0107 : BasePool := (.node gPool8p74_pool74Part0103
    gPool8p74_pool74Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0108 : BasePool := (.node gPool8p74_pool74Part0100
    gPool8p74_pool74Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0109 : BasePool := (.leaf ⟨((-1595, -7540, -6380),
    (7540, 3245, -5720), (6380, -5720, 5165)), 3, 0, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0110 : BasePool := (.leaf ⟨((-6035, 2780, -7480),
    (2020, 9605, 1940), (7720, -340, -6355)), 4, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0111 : BasePool := (.node gPool8p74_pool74Part0109
    gPool8p74_pool74Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0112 : BasePool := (.leaf ⟨((-5485, -8120, 2020),
    (3080, -4205, -8540), (7780, -4060, 4805)), 4, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0113 : BasePool := (.leaf ⟨((-8555, 1520, -4960), (2320,
    -7435, -6280), (-4640, -6520, 6005)), 4, 0, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0114 : BasePool := (.node gPool8p74_pool74Part0112
    gPool8p74_pool74Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0115 : BasePool := (.node gPool8p74_pool74Part0111
    gPool8p74_pool74Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0116 : BasePool := (.leaf ⟨((-5485, 2020,
    -8120), (7780, 4805, -4060), (3080, -8540, -4205)), 4, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0117 : BasePool := (.leaf ⟨((3475, 9380, 200),
    (-4700, 1925, -8620), (-8120, 2900, 5075)), 4, 0, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0118 : BasePool := (.node gPool8p74_pool74Part0116
    gPool8p74_pool74Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0119 : BasePool := (.leaf ⟨((-7795, -6020,
    -1760), (1180, -4165, 9020), (-6160, 6820, 3955)), 4, 0, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0120 : BasePool := (.leaf ⟨((8635, -2780,
    -4220), (-580, -8845, 4640), (-5020, -3760, -7795)), 1, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0121 : BasePool := (.node gPool8p74_pool74Part0119
    gPool8p74_pool74Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0122 : BasePool := (.node gPool8p74_pool74Part0118
    gPool8p74_pool74Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0123 : BasePool := (.node gPool8p74_pool74Part0115
    gPool8p74_pool74Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0124 : BasePool := (.node gPool8p74_pool74Part0108
    gPool8p74_pool74Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0125 : BasePool := (.node gPool8p74_pool74Part0093
    gPool8p74_pool74Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0126 : BasePool := (.node gPool8p74_pool74Part0062
    gPool8p74_pool74Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0127 : BasePool := (.leaf ⟨((-7885, 980, 6080), (2380,
    9595,
    1540), (-5680, 2660, -7795)),
    1, 0, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0128 : BasePool := (.leaf ⟨((3955, 6160, 6820), (1760,
    -7795, 6020), (9020, -1180, -4165)), 1, 0,
    11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0129 : BasePool := (.node gPool8p74_pool74Part0127
    gPool8p74_pool74Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0130 : BasePool := (.leaf ⟨((-8845, -580, 4640), (-2780,
    8635, -4220), (-3760, -5020, -7795)),
    1, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0131 : BasePool := (.leaf ⟨((-7885, 6080, 980), (-5680,
    -7795, 2660), (2380, 1540, 9595)), 1, 0,
    19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0132 : BasePool := (.node gPool8p74_pool74Part0130
    gPool8p74_pool74Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0133 : BasePool := (.node gPool8p74_pool74Part0129
    gPool8p74_pool74Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0134 : BasePool := (.leaf ⟨((-2125, -5620, -8000), (6700,
    5125, -5380), (7120, -6500,
    2675)), 2, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0135 : BasePool := (.leaf ⟨((1675, 1120, 9800), (5600,
    8075,
    -1880), (-8120, 5800, 725)),
    2, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0136 : BasePool := (.node gPool8p74_pool74Part0134
    gPool8p74_pool74Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0137 : BasePool := (.leaf ⟨((-7795, 5680, 2660), (-6080,
    -7885, -980), (1540, -2380,
    9595)), 3, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0138 : BasePool := (.leaf ⟨((3245, 7540, 5720), (-7540,
    -1595, 6380), (5720, -6380, 5165)),
    3, 0, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0139 : BasePool := (.node gPool8p74_pool74Part0137
    gPool8p74_pool74Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0140 : BasePool := (.node gPool8p74_pool74Part0136
    gPool8p74_pool74Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0141 : BasePool := (.node gPool8p74_pool74Part0133
    gPool8p74_pool74Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0142 : BasePool := (.leaf ⟨((9485, -2180, 2320), (2980,
    8645, -4060),
    (-1120, 4540, 8845)), 4, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0143 : BasePool := (.leaf ⟨((-5845, 40, -8120), (3160,
    -9205, -2320), (-7480,
    -3920, 5365)), 4, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0144 : BasePool := (.node gPool8p74_pool74Part0142
    gPool8p74_pool74Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0145 : BasePool := (.leaf ⟨((7435, 1520, -6520), (-2320,
    -8555, -4640),
    (-6280, 4960, -6005)), 4, 0, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0146 : BasePool := (.leaf ⟨((-8679, -522, 4950), (-4878,
    2871, -8250),
    (-990, -9570, -2745)), 0, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0147 : BasePool := (.node gPool8p74_pool74Part0145
    gPool8p74_pool74Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0148 : BasePool := (.node gPool8p74_pool74Part0144
    gPool8p74_pool74Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0149 : BasePool := (.leaf ⟨((2361, 3150, 9198), (630,
    -9495,
    3090), (9702, -150, -2439)), 0, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0150 : BasePool := (.leaf ⟨((8679, 4878, -990), (522,
    -2871,
    -9570),
    (-4950, 8250, -2745)), 0, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0151 : BasePool := (.node gPool8p74_pool74Part0149
    gPool8p74_pool74Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0152 : BasePool := (.leaf ⟨((-7335, 6222, 2754), (6630,
    5625, 4950),
    (1530, 5454, -8247)), 0, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0153 : BasePool := (.leaf ⟨((-5755, -7780, 2540), (-3620,
    -365, -9320), (7340,
    -6280, -2605)), 1, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0154 : BasePool := (.node gPool8p74_pool74Part0152
    gPool8p74_pool74Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0155 : BasePool := (.node gPool8p74_pool74Part0151
    gPool8p74_pool74Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0156 : BasePool := (.node gPool8p74_pool74Part0148
    gPool8p74_pool74Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0157 : BasePool := (.node gPool8p74_pool74Part0141
    gPool8p74_pool74Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0158 : BasePool := (.leaf ⟨((-7767, 4194, 4710),
    (-90, -7545, 6570), (6306, 5058, 5895)), 0, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0159 : BasePool := (.leaf ⟨((-9513, 3066, 450), (-3090,
    -9495, -630), (234, -738, 9975)), 0, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0160 : BasePool := (.node gPool8p74_pool74Part0158
    gPool8p74_pool74Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0161 : BasePool := (.leaf ⟨((3063, 8910, -3366), (-3366,
    -2295, -9138), (-8910, 3930, 2295)), 0, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0162 : BasePool := (.leaf ⟨((7623, 4770, -4386), (1386,
    5415,
    8298), (6330, -6930, 3465)), 0, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0163 : BasePool := (.node gPool8p74_pool74Part0161
    gPool8p74_pool74Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0164 : BasePool := (.node gPool8p74_pool74Part0160
    gPool8p74_pool74Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0165 : BasePool := (.leaf ⟨((-4089, -7830, 4698),
    (-2430, 5895, 7710), (-8802, 2010, -4311)), 0, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0166 : BasePool := (.leaf ⟨((-8439, 5130, -1602),
    (-2610, -1305, 9570), (4698, 8490, 2439)), 0, 2, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0167 : BasePool := (.node gPool8p74_pool74Part0165
    gPool8p74_pool74Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0168 : BasePool := (.leaf ⟨((6873, 6570, 3114),
    (6786, -7335, 498), (2610, 1770, -9495)), 0, 2, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0169 : BasePool := (.leaf ⟨((-8775, -3870, 2850), (4698,
    -5655, 6786), (-1014, 7290, 6777)), 0, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0170 : BasePool := (.node gPool8p74_pool74Part0168
    gPool8p74_pool74Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0171 : BasePool := (.node gPool8p74_pool74Part0167
    gPool8p74_pool74Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0172 : BasePool := (.node gPool8p74_pool74Part0164
    gPool8p74_pool74Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0173 : BasePool := (.leaf ⟨((231,
    5742, 8190), (7542, -5481, 3630), (6570, 6090, -4455)), 0, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0174 : BasePool := (.leaf ⟨((-8775, 2850,
    -3870), (-1014, 6777, 7290), (4698, 6786, -5655)), 0, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0175 : BasePool := (.node gPool8p74_pool74Part0173
    gPool8p74_pool74Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0176 : BasePool := (.leaf ⟨((-6873,
    6714, -2790), (-2610, 1305, 9570), (6786, 7302, 855)), 0, 4, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0177 : BasePool := (.leaf ⟨((-9369, -2958,
    1890), (-42, 5481, 8370), (-3510, 7830, -5145)), 0, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0178 : BasePool := (.node gPool8p74_pool74Part0176
    gPool8p74_pool74Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0179 : BasePool := (.node gPool8p74_pool74Part0175
    gPool8p74_pool74Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0180 : BasePool := (.leaf ⟨((9495,
    -2610, 1770), (-3114, -6873, 6570), (-498, -6786, -7335)), 0, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0181 : BasePool := (.leaf ⟨((8169,
    -4842, -3150), (-5058, -8631, 150), (-2790, 1470, -9495)), 0, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0182 : BasePool := (.node gPool8p74_pool74Part0180
    gPool8p74_pool74Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0183 : BasePool := (.leaf ⟨((-7335, -4194, 5358), (-5130,
    -1767, -8406), (4470, -8910, -855)), 0, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0184 : BasePool := (.leaf ⟨((2745, 6534, 7062), (990,
    7113,
    -6966), (-9570, 2610, 1305)), 0, 5, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0185 : BasePool := (.node gPool8p74_pool74Part0183
    gPool8p74_pool74Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0186 : BasePool := (.node gPool8p74_pool74Part0182
    gPool8p74_pool74Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0187 : BasePool := (.node gPool8p74_pool74Part0179
    gPool8p74_pool74Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0188 : BasePool := (.node gPool8p74_pool74Part0172
    gPool8p74_pool74Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0189 : BasePool := (.node gPool8p74_pool74Part0157
    gPool8p74_pool74Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0190 : BasePool := (.leaf ⟨((-9495, -738, -3066), (-630,
    9975, -450), (3090, -234,
    -9513)), 0, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0191 : BasePool := (.leaf ⟨((7785, 174, -6282), (-1770,
    9657, -1926), (6030, 2610,
    7545)), 0, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0192 : BasePool := (.node gPool8p74_pool74Part0190
    gPool8p74_pool74Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0193 : BasePool := (.leaf ⟨((-8845, 4640, 580), (2960,
    4595,
    8380), (3620, 7580,
    -5435)), 2, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0194 : BasePool := (.leaf ⟨((-7113, -6534, -2610), (-990,
    -2745, 9570), (-6966, 7062,
    1305)), 0, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0195 : BasePool := (.node gPool8p74_pool74Part0193
    gPool8p74_pool74Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0196 : BasePool := (.node gPool8p74_pool74Part0192
    gPool8p74_pool74Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0197 : BasePool := (.leaf ⟨((3753, 9054, -2010), (6570,
    -1065, 7470), (6546,
    -4122, -6345)), 0, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0198 : BasePool := (.leaf ⟨((3255, 7290, 6030), (8946,
    -297,
    -4470), (-3078, 6846,
    -6615)), 0, 1, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0199 : BasePool := (.node gPool8p74_pool74Part0197
    gPool8p74_pool74Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0200 : BasePool := (.leaf ⟨((9783, 2094, 90), (2010,
    -9495,
    2430), (594, -2358,
    -9705)), 0, 1, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0201 : BasePool := (.leaf ⟨((-7911, 5790, -1998), (-3930,
    -2295, 8910), (4698, 7830,
    4089)), 0, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0202 : BasePool := (.node gPool8p74_pool74Part0200
    gPool8p74_pool74Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0203 : BasePool := (.node gPool8p74_pool74Part0199
    gPool8p74_pool74Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0204 : BasePool := (.node gPool8p74_pool74Part0196
    gPool8p74_pool74Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0205 : BasePool := (.leaf ⟨((9783, 90, 2094), (594,
    -9705,
    -2358),
    (2010, 2430, -9495)), 0, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0206 : BasePool := (.leaf ⟨((3753, -2010, 9054), (6546,
    -6345, -4122), (6570,
    7470, -1065)), 0, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0207 : BasePool := (.node gPool8p74_pool74Part0205
    gPool8p74_pool74Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0208 : BasePool := (.leaf ⟨((4455, 6570, -6090), (5778,
    -7305, -3654),
    (-6846, -1890, -7047)), 0, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0209 : BasePool := (.leaf ⟨((3609, 9330, -162), (-1770,
    855,
    9810), (9162,
    -3510, 1959)), 0, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0210 : BasePool := (.node gPool8p74_pool74Part0208
    gPool8p74_pool74Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0211 : BasePool := (.node gPool8p74_pool74Part0207
    gPool8p74_pool74Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0212 : BasePool := (.leaf ⟨((2745, 990, 9570), (6534,
    7113,
    -2610),
    (-7062, 6966, 1305)), 0, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0213 : BasePool := (.leaf ⟨((5481, 7542, 3630), (5742,
    -231,
    -8190), (-6090,
    6570, -4455)), 0, 4, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0214 : BasePool := (.node gPool8p74_pool74Part0212
    gPool8p74_pool74Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0215 : BasePool := (.leaf ⟨((9351, -2418, 2610), (-582,
    6201, 7830), (-3510,
    -7470, 5655)), 0, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0216 : BasePool := (.leaf ⟨((-5895, 2010, -7830), (174,
    -9657, -2610), (-8082, -1674,
    5655)), 0, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0217 : BasePool := (.node gPool8p74_pool74Part0215
    gPool8p74_pool74Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0218 : BasePool := (.node gPool8p74_pool74Part0214
    gPool8p74_pool74Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0219 : BasePool := (.node gPool8p74_pool74Part0211
    gPool8p74_pool74Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0220 : BasePool := (.node gPool8p74_pool74Part0204
    gPool8p74_pool74Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0221 : BasePool := (.leaf ⟨((9801, 1782, 930), (18, 4551,
    -8910), (-2010, 8730, 4455)), 0, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0222 : BasePool := (.leaf ⟨((-2985, -9486, -1098), (8730,
    -3177,
    3714), (-3870, 150, 9225)), 0, 5, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0223 : BasePool := (.node gPool8p74_pool74Part0221
    gPool8p74_pool74Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0224 : BasePool := (.leaf ⟨((-4455, -6090, -6570), (3630,
    5481,
    -7542), (8190, -5742, -231)), 0, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0225 : BasePool := (.leaf ⟨((3255, 4050, 8550), (4410,
    -8649, 2418),
    (8370, 2982, -4599)), 0, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0226 : BasePool := (.node gPool8p74_pool74Part0224
    gPool8p74_pool74Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0227 : BasePool := (.node gPool8p74_pool74Part0223
    gPool8p74_pool74Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0228 : BasePool := (.leaf ⟨((9495, -498, -3114), (-1770,
    7335, -6570), (2610, 6786, 6873)), 0, 5, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0229 : BasePool := (.leaf ⟨((8505, -4914, -1902), (-3510,
    -7977, 4914), (-3930, -3510, -8505)), 0, 5, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0230 : BasePool := (.node gPool8p74_pool74Part0228
    gPool8p74_pool74Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0231 : BasePool := (.leaf ⟨((-6345, -4122, 6546),
    (-7470, 1065, -6570), (2010, -9054, -3753)), 0, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0232 : BasePool := (.leaf ⟨((9975, 18, -774), (-630,
    -5625, -8250), (-450, 8274, -5607)), 0, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0233 : BasePool := (.node gPool8p74_pool74Part0231
    gPool8p74_pool74Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0234 : BasePool := (.node gPool8p74_pool74Part0230
    gPool8p74_pool74Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0235 : BasePool := (.node gPool8p74_pool74Part0227
    gPool8p74_pool74Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0236 : BasePool := (.leaf ⟨((-3753,
    -6570, -6546), (9054, -1065, -4122), (2010, -7470, 6345)), 0, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0237 : BasePool := (.leaf ⟨((-7335,
    4386, -5202), (-6630, -6327, 4014), (-1530, 6390, 7545)), 0, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0238 : BasePool := (.node gPool8p74_pool74Part0236
    gPool8p74_pool74Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0239 : BasePool := (.leaf ⟨((-4805, -8540, 2020), (-3788,
    -59, -9260), (7916, -5212, -3205)), 1, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0240 : BasePool := (.leaf ⟨((-8275, 200, -5620), (3112,
    8491, -4280), (4684, -5288, -7085)), 1, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0241 : BasePool := (.node gPool8p74_pool74Part0239
    gPool8p74_pool74Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0242 : BasePool := (.node gPool8p74_pool74Part0238
    gPool8p74_pool74Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0243 : BasePool := (.leaf ⟨((3571, 9328, 580), (9040,
    -3605,
    2320), (2372, -304, -9715)), 1, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0244 : BasePool := (.leaf ⟨((-883, -8644, -4960), (-956,
    -4883, 8680), (-9920, 1240, -395)), 1, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0245 : BasePool := (.node gPool8p74_pool74Part0243
    gPool8p74_pool74Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0246 : BasePool := (.leaf ⟨((6061, 7048, 3700), (-5800,
    725,
    8120), (5452, -7064, 4525)), 1, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0247 : BasePool := (.leaf ⟨((9677, -2464, 620), (-64,
    -2677,
    -9640), (2540, 9320, -2605)), 1, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0248 : BasePool := (.node gPool8p74_pool74Part0246
    gPool8p74_pool74Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0249 : BasePool := (.node gPool8p74_pool74Part0245
    gPool8p74_pool74Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0250 : BasePool := (.node gPool8p74_pool74Part0242
    gPool8p74_pool74Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0251 : BasePool := (.node gPool8p74_pool74Part0235
    gPool8p74_pool74Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0252 : BasePool := (.node gPool8p74_pool74Part0220
    gPool8p74_pool74Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0253 : BasePool := (.node gPool8p74_pool74Part0189
    gPool8p74_pool74Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0254 : BasePool := (.node gPool8p74_pool74Part0126
    gPool8p74_pool74Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0255 : BasePool := (.leaf ⟨((-5075, -2900, -8120), (7252,
    3661,
    -5840), (4664, -8848, 245)), 1, 1, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0256 : BasePool := (.leaf ⟨((-965, 5380, 8380), (9748,
    -1211, 1900),
    (2036, 8348, -5125)), 1, 1, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0257 : BasePool := (.node gPool8p74_pool74Part0255
    gPool8p74_pool74Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0258 : BasePool := (.leaf ⟨((-965, 8380, 5380), (-2036,
    5125,
    -8348), (-9748, -1900, 1211)), 1, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0259 : BasePool := (.leaf ⟨((9677, 620, -2464), (-2540,
    2605,
    -9320), (64, 9640, 2677)), 1, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0260 : BasePool := (.node gPool8p74_pool74Part0258
    gPool8p74_pool74Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0261 : BasePool := (.node gPool8p74_pool74Part0257
    gPool8p74_pool74Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0262 : BasePool := (.leaf ⟨((781, -9380, -3392), (9892,
    1165, -944), (1280, -3280, 9365)), 1, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0263 : BasePool := (.leaf ⟨((3571, 580, 9328), (-2372,
    9715,
    304), (-9040, -2320, 3605)), 1, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0264 : BasePool := (.node gPool8p74_pool74Part0262
    gPool8p74_pool74Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0265 : BasePool := (.leaf ⟨((-883, -4960, -8644), (9920,
    395,
    -1240), (956, -8680, 4883)), 1, 2, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0266 : BasePool := (.leaf ⟨((6061, 3700, 7048), (-5452,
    -4525, 7064),
    (5800, -8120, -725)), 1, 2, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0267 : BasePool := (.node gPool8p74_pool74Part0265
    gPool8p74_pool74Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0268 : BasePool := (.node gPool8p74_pool74Part0264
    gPool8p74_pool74Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0269 : BasePool := (.node gPool8p74_pool74Part0261
    gPool8p74_pool74Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0270 : BasePool := (.leaf ⟨((-3269, -6020, -7292),
    (6508, 4165, -6356), (6860, -6820, 2555)), 1, 2, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0271 : BasePool := (.leaf ⟨((3277, 9040, 2764), (-2320,
    3605, -9040), (-9164, 2320, 3277)), 1, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0272 : BasePool := (.node gPool8p74_pool74Part0270
    gPool8p74_pool74Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0273 : BasePool := (.leaf ⟨((-2765, -3920, -8780),
    (1136, -9205, 3752), (-9548, 40, 2989)), 1, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0274 : BasePool := (.leaf ⟨((-6931, -580, -7192), (-7108,
    -1165, 6944), (-1240, 9920, 395)), 1, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0275 : BasePool := (.node gPool8p74_pool74Part0273
    gPool8p74_pool74Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0276 : BasePool := (.node gPool8p74_pool74Part0272
    gPool8p74_pool74Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0277 : BasePool := (.leaf ⟨((8525, 4880, -1900),
    (5104, -8555, 928), (-1172, -1760, -9779)), 1, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0278 : BasePool := (.leaf ⟨((2509, 5620, 7888), (6388,
    -7085, 3016), (7280, 4280, -5365)), 1, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0279 : BasePool := (.node gPool8p74_pool74Part0277
    gPool8p74_pool74Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0280 : BasePool := (.leaf ⟨((-3541, -6520, -6712),
    (-5288, 7315, -4316), (7720, 2020, -6035)), 1, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0281 : BasePool := (.leaf ⟨((8315, -4420, 3380), (5356,
    8005, -2708), (-1508, 4060, 9019)), 1, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0282 : BasePool := (.node gPool8p74_pool74Part0280
    gPool8p74_pool74Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0283 : BasePool := (.node gPool8p74_pool74Part0279
    gPool8p74_pool74Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0284 : BasePool := (.node gPool8p74_pool74Part0276
    gPool8p74_pool74Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0285 : BasePool := (.node gPool8p74_pool74Part0269
    gPool8p74_pool74Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0286 : BasePool := (.leaf ⟨((-8203, 2960, 4904), (-3280,
    4595, -8260), (-4696, -8380, -2797)), 1, 3, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0287 : BasePool := (.leaf ⟨((-4411, -8980, -52), (-7748,
    3835, -5036), (4540, -2180, -8645)), 1, 3, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0288 : BasePool := (.node gPool8p74_pool74Part0286
    gPool8p74_pool74Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0289 : BasePool := (.leaf ⟨((-4045, -9040, -1420), (6128,
    -3829, 6920), (-6796, 1928, 7085)), 1, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0290 : BasePool := (.leaf ⟨((-3541, -6712, -6520), (7720,
    -6035, 2020), (-5288, -4316, 7315)), 1, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0291 : BasePool := (.node gPool8p74_pool74Part0289
    gPool8p74_pool74Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0292 : BasePool := (.node gPool8p74_pool74Part0288
    gPool8p74_pool74Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0293 : BasePool := (.leaf ⟨((-5125, -6700, -5380), (8572,
    -4421, -2660), (-596, -5972, 8005)), 1,
    4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0294 : BasePool := (.leaf ⟨((2509, 7888, 5620), (7280,
    -5365, 4280), (6388, 3016, -7085)), 1, 4, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0295 : BasePool := (.node gPool8p74_pool74Part0293
    gPool8p74_pool74Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0296 : BasePool := (.leaf ⟨((-5491, -1312, -8260),
    (-6560,
    6805, 3280), (5188, 7216, -4595)), 1, 4,
    16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0297 : BasePool := (.leaf ⟨((-7379, -6728, -620), (-4280,
    5365, -7280), (5228, -5104, -6835)), 1, 4, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0298 : BasePool := (.node gPool8p74_pool74Part0296
    gPool8p74_pool74Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0299 : BasePool := (.node gPool8p74_pool74Part0295
    gPool8p74_pool74Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0300 : BasePool := (.node gPool8p74_pool74Part0292
    gPool8p74_pool74Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0301 : BasePool := (.leaf ⟨((3277, 2764, 9040), (-9164,
    3277, 2320), (-2320, -9040,
    3605)), 1, 4, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0302 : BasePool := (.leaf ⟨((8525, -5200, 620), (2192,
    4619,
    8600), (-4756, -7192, 5075)),
    1, 4, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0303 : BasePool := (.node gPool8p74_pool74Part0301
    gPool8p74_pool74Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0304 : BasePool := (.leaf ⟨((9365, -3520, 80), (2048,
    5261,
    -8260), (2864, 7748, 5645)),
    1, 4, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0305 : BasePool := (.leaf ⟨((-2765, -8780, -3920),
    (-9548,
    2989, 40), (1136, 3752, -9205)), 1, 4,
    23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0306 : BasePool := (.node gPool8p74_pool74Part0304
    gPool8p74_pool74Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0307 : BasePool := (.node gPool8p74_pool74Part0303
    gPool8p74_pool74Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0308 : BasePool := (.leaf ⟨((-109, -7588, -6520), (-9820,
    -1165, 1520), (-1912, 6416,
    -7435)), 1, 4, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0309 : BasePool := (.leaf ⟨((-1595, -6740, -7220),
    (-9628,
    -571, 2660), (-2204, 7372,
    -6395)), 1, 4, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0310 : BasePool := (.node gPool8p74_pool74Part0308
    gPool8p74_pool74Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0311 : BasePool := (.leaf ⟨((8315, 1508, -5356), (3380,
    -9019, 2708), (-4420,
    -4060, -8005)), 1, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0312 : BasePool := (.leaf ⟨((-5075, 7252, -4664), (-2900,
    3661, 8848), (8120, 5840,
    245)), 1, 5, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0313 : BasePool := (.node gPool8p74_pool74Part0311
    gPool8p74_pool74Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0314 : BasePool := (.node gPool8p74_pool74Part0310
    gPool8p74_pool74Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0315 : BasePool := (.node gPool8p74_pool74Part0307
    gPool8p74_pool74Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0316 : BasePool := (.node gPool8p74_pool74Part0300
    gPool8p74_pool74Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0317 : BasePool := (.node gPool8p74_pool74Part0285
    gPool8p74_pool74Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0318 : BasePool := (.leaf ⟨((8005, -2708, 5356),
    (4060, 9019, -1508), (-4420, 3380, 8315)), 1, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0319 : BasePool := (.leaf ⟨((9715, -1856, -1508), (1280,
    9365, -3280), (2020, 2992, 9331)), 1, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0320 : BasePool := (.node gPool8p74_pool74Part0318
    gPool8p74_pool74Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0321 : BasePool := (.leaf ⟨((-8845, 4640, -580), (1120,
    3307, 9376), (4540, 8224, -3443)), 1, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0322 : BasePool := (.leaf ⟨((-6805, 1760, -7120), (-1760,
    9037,
    3916), (7120, 3916, -5837)), 1, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0323 : BasePool := (.node gPool8p74_pool74Part0321
    gPool8p74_pool74Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0324 : BasePool := (.node gPool8p74_pool74Part0320
    gPool8p74_pool74Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0325 : BasePool := (.leaf ⟨((-7685, 172, -6404),
    (580, 9979, -428), (6380, -700, -7675)), 1, 5, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0326 : BasePool := (.leaf ⟨((7435, -6416, 1912), (1520,
    -1165, -9820), (6520, 7588, 109)), 1, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0327 : BasePool := (.node gPool8p74_pool74Part0325
    gPool8p74_pool74Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0328 : BasePool := (.leaf ⟨((8525, -3952, -3436),
    (5200, 5611, 6448), (-620, -7280, 6835)), 1, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0329 : BasePool := (.leaf ⟨((6125, 7868, 824), (700, 499,
    -9968), (-7880, 6160, -245)), 1, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0330 : BasePool := (.node gPool8p74_pool74Part0328
    gPool8p74_pool74Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0331 : BasePool := (.node gPool8p74_pool74Part0327
    gPool8p74_pool74Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0332 : BasePool := (.node gPool8p74_pool74Part0324
    gPool8p74_pool74Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0333 : BasePool := (.leaf ⟨((-6805, 4640,
    -5680), (4640, -3277, -8236), (-5680, -8236, 77)), 1, 5, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0334 : BasePool := (.leaf ⟨((-1555, -6460,
    -7480), (-9860, 493, 1624), (-680, 7624, -6443)), 1, 5, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0335 : BasePool := (.node gPool8p74_pool74Part0333
    gPool8p74_pool74Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0336 : BasePool := (.leaf ⟨((-6805,
    -5680, 4640), (-5680, 77, -8236), (4640, -8236, -3277)), 1, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0337 : BasePool := (.leaf ⟨((-4085, -9104,
    -728), (7120, -2675, -6500), (5720, -3172, 7571)), 1, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0338 : BasePool := (.node gPool8p74_pool74Part0336
    gPool8p74_pool74Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0339 : BasePool := (.node gPool8p74_pool74Part0335
    gPool8p74_pool74Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0340 : BasePool := (.leaf ⟨((5755, -1508, 8044), (-2540,
    9019, 3508), (-7780, -4060, 4805)), 1, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0341 : BasePool := (.leaf ⟨((6835, 6448, 3436), (-7280,
    5611, 3952), (620, -5200, 8525)), 1, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0342 : BasePool := (.node gPool8p74_pool74Part0340
    gPool8p74_pool74Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0343 : BasePool := (.leaf ⟨((-1555, -7480, -6460), (-680,
    -6443, 7624), (-9860, 1624, 493)), 1, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0344 : BasePool := (.leaf ⟨((7435, 1912, -6416), (6520,
    109,
    7588), (1520, -9820, -1165)), 1, 6, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0345 : BasePool := (.node gPool8p74_pool74Part0343
    gPool8p74_pool74Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0346 : BasePool := (.node gPool8p74_pool74Part0342
    gPool8p74_pool74Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0347 : BasePool := (.node gPool8p74_pool74Part0339
    gPool8p74_pool74Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0348 : BasePool := (.node gPool8p74_pool74Part0332
    gPool8p74_pool74Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0349 : BasePool := (.leaf ⟨((-7685, -6404, 172), (6380,
    -7675, -700), (580, -428, 9979)), 1,
    6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0350 : BasePool := (.leaf ⟨((9715, -1508, -1856), (-2020,
    -9331, -2992), (-1280, 3280, -9365)), 1, 6,
    16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0351 : BasePool := (.node gPool8p74_pool74Part0349
    gPool8p74_pool74Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0352 : BasePool := (.leaf ⟨((8005, 5356, -2708), (-4420,
    8315, 3380), (4060, -1508, 9019)), 1,
    6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0353 : BasePool := (.leaf ⟨((1669, -308, 9860), (5020,
    8635,
    -580), (-8492, 5044, 1595)), 2, 1, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0354 : BasePool := (.node gPool8p74_pool74Part0352
    gPool8p74_pool74Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0355 : BasePool := (.node gPool8p74_pool74Part0351
    gPool8p74_pool74Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0356 : BasePool := (.leaf ⟨((6637, -7484, 200), (316, 13,
    -10000), (7480, 6640, 245)), 2, 1,
    3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0357 : BasePool := (.leaf ⟨((-9019, -3892, 1900), (-580,
    5435, 8380), (-4292, 7444, -5125)), 2, 1, 3,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0358 : BasePool := (.node gPool8p74_pool74Part0356
    gPool8p74_pool74Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0359 : BasePool := (.leaf ⟨((4757, 176, 8800), (8624,
    1907,
    -4700), (-1760, 9820, 755)), 2, 1, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0360 : BasePool := (.leaf ⟨((-8309, 4288, 3560), (1760,
    -4045, 8980), (5288, 8084, 2605)), 2, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0361 : BasePool := (.node gPool8p74_pool74Part0359
    gPool8p74_pool74Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0362 : BasePool := (.node gPool8p74_pool74Part0358
    gPool8p74_pool74Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0363 : BasePool := (.node gPool8p74_pool74Part0355
    gPool8p74_pool74Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0364 : BasePool := (.leaf ⟨((3661, 8848, 2900), (-5840,
    -245, 8120), (7252, -4664, 5075)),
    2, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0365 : BasePool := (.leaf ⟨((-7469, 6508, 1400), (2900,
    5075, -8120), (-5992, -5656, -5675)), 2, 1,
    16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0366 : BasePool := (.node gPool8p74_pool74Part0364
    gPool8p74_pool74Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0367 : BasePool := (.leaf ⟨((-8173, 5636, 1240), (-5764,
    -8077, -1280), (280, -1760, 9845)), 2,
    1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0368 : BasePool := (.leaf ⟨((6061, 7048, -3700), (-5800,
    725, -8120), (-5452, 7064, 4525)), 2, 1, 17,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0369 : BasePool := (.node gPool8p74_pool74Part0367
    gPool8p74_pool74Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0370 : BasePool := (.node gPool8p74_pool74Part0366
    gPool8p74_pool74Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0371 : BasePool := (.leaf ⟨((3571, 9328, -580), (9040,
    -3605, -2320), (-2372, 304, -9715)),
    2, 1, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0372 : BasePool := (.leaf ⟨((-7181, -2108, -6640), (6460,
    1555, -7480), (2608, -9656, 245)), 2, 1,
    24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0373 : BasePool := (.node gPool8p74_pool74Part0371
    gPool8p74_pool74Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0374 : BasePool := (.leaf ⟨((9467, 1100, -3044), (2660,
    -8005, 5380), (-1844, -5900, -7867)), 2,
    2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0375 : BasePool := (.leaf ⟨((6989, -400, -7148), (3248,
    -8725, 3664), (-6380, -4880, -5965)), 2, 2, 2,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0376 : BasePool := (.node gPool8p74_pool74Part0374
    gPool8p74_pool74Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0377 : BasePool := (.node gPool8p74_pool74Part0373
    gPool8p74_pool74Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0378 : BasePool := (.node gPool8p74_pool74Part0370
    gPool8p74_pool74Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0379 : BasePool := (.node gPool8p74_pool74Part0363
    gPool8p74_pool74Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0380 : BasePool := (.node gPool8p74_pool74Part0348
    gPool8p74_pool74Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0381 : BasePool := (.node gPool8p74_pool74Part0317
    gPool8p74_pool74Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0382 : BasePool := (.leaf ⟨((5755, 7780, 2540), (-8044,
    4805, 3508), (1508, -4060, 9019)), 2, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0383 : BasePool := (.leaf ⟨((-4165, -1180, -9020), (1844,
    9605,
    -2108), (8908, -2540, -3781)), 2, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0384 : BasePool := (.node gPool8p74_pool74Part0382
    gPool8p74_pool74Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0385 : BasePool := (.leaf ⟨((-2773, -6520, -7064), (7400,
    3245, -5900), (6136, -6860, 3923)), 2, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0386 : BasePool := (.leaf ⟨((1669, 5020, 8492), (308,
    -8635,
    5044), (9860, -580, -1595)), 2, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0387 : BasePool := (.node gPool8p74_pool74Part0385
    gPool8p74_pool74Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0388 : BasePool := (.node gPool8p74_pool74Part0384
    gPool8p74_pool74Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0389 : BasePool := (.leaf ⟨((3451, 4060, 8468),
    (4468, -8645, 2324), (8260, 2980, -4795)), 2, 2, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0390 : BasePool := (.leaf ⟨((-5933, -440, -8044),
    (3080, -9355, -1760), (-7444, -3520, 5683)), 2, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0391 : BasePool := (.node gPool8p74_pool74Part0389
    gPool8p74_pool74Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0392 : BasePool := (.leaf ⟨((6149, 3380,
    7132), (7868, -1915, -5876), (-620, 9220, -3835)), 2, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0393 : BasePool := (.leaf ⟨((-4019, -4820,
    -7792), (-8492, -1235, 5144), (-3440, 8680, -3595)), 2, 2, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0394 : BasePool := (.node gPool8p74_pool74Part0392
    gPool8p74_pool74Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0395 : BasePool := (.node gPool8p74_pool74Part0391
    gPool8p74_pool74Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0396 : BasePool := (.node gPool8p74_pool74Part0388
    gPool8p74_pool74Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0397 : BasePool := (.leaf ⟨((-3541, -7720, -5288), (6712,
    -6035, 4316), (-6520, -2020, 7315)), 2, 2, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0398 : BasePool := (.leaf ⟨((-3835, -9220, -620), (-5876,
    1915, 7868), (-7132, 3380, -6149)), 2, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0399 : BasePool := (.node gPool8p74_pool74Part0397
    gPool8p74_pool74Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0400 : BasePool := (.leaf ⟨((773, -9460, -3164), (3940,
    3205, -8620), (9164, -580, 3973)), 2, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0401 : BasePool := (.leaf ⟨((-6773, 2080, 7064), (-640,
    9395, -3380), (-7336, -2740, -6227)), 2, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0402 : BasePool := (.node gPool8p74_pool74Part0400
    gPool8p74_pool74Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0403 : BasePool := (.node gPool8p74_pool74Part0399
    gPool8p74_pool74Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0404 : BasePool := (.leaf ⟨((8939, -1120, -4352), (352,
    -9485, 3164), (-4480, -2980, -8435)), 2, 3,
    19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0405 : BasePool := (.leaf ⟨((8341, -1520, 5312), (-5488,
    -1165, 8284), (-640, -9820, -1805)), 2, 3, 20,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0406 : BasePool := (.node gPool8p74_pool74Part0404
    gPool8p74_pool74Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0407 : BasePool := (.leaf ⟨((-4421, -2660, -8572), (5972,
    -8005, -596), (-6700, -5380, 5125)), 2, 3,
    24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0408 : BasePool := (.leaf ⟨((-3083, -7256, -6160),
    (-8744,
    4717, -1180), (3760, 5020, -7795)), 2, 4, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0409 : BasePool := (.node gPool8p74_pool74Part0407
    gPool8p74_pool74Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0410 : BasePool := (.node gPool8p74_pool74Part0406
    gPool8p74_pool74Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0411 : BasePool := (.node gPool8p74_pool74Part0403
    gPool8p74_pool74Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0412 : BasePool := (.node gPool8p74_pool74Part0396
    gPool8p74_pool74Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0413 : BasePool := (.leaf ⟨((-7675, -3100, 5620), (6412,
    -4091, 6500), (284,
    8588, 5125)), 2, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0414 : BasePool := (.leaf ⟨((-5933, -7256, 3500), (8056,
    -5333, 2600), (-20, 4360,
    9005)), 2, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0415 : BasePool := (.node gPool8p74_pool74Part0413
    gPool8p74_pool74Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0416 : BasePool := (.leaf ⟨((6131, -1408, 7780), (1760,
    -9355, -3080), (7708,
    3256, -5485)), 2, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0417 : BasePool := (.leaf ⟨((8261, -3748, -4220), (1460,
    8645, -4820), (5452, 3364,
    7685)), 2, 4, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0418 : BasePool := (.node gPool8p74_pool74Part0416
    gPool8p74_pool74Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0419 : BasePool := (.node gPool8p74_pool74Part0415
    gPool8p74_pool74Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0420 : BasePool := (.leaf ⟨((-7483, -6556, 1060), (1844,
    -517, 9820),
    (-6380, 7540, 1595)), 2, 4, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0421 : BasePool := (.leaf ⟨((9005, 3500, -2600), (-4180,
    8627, -2864),
    (1240, 3664, 9227)), 2, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0422 : BasePool := (.node gPool8p74_pool74Part0420
    gPool8p74_pool74Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0423 : BasePool := (.leaf ⟨((-4795, -2572, -8396), (6940,
    -6971,
    -1828), (-5380, -6700, 5125)), 2, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0424 : BasePool := (.leaf ⟨((-6955, -6712, 2584), (4840,
    -1709,
    8588), (-5320, 7220, 4435)), 2, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0425 : BasePool := (.node gPool8p74_pool74Part0423
    gPool8p74_pool74Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0426 : BasePool := (.node gPool8p74_pool74Part0422
    gPool8p74_pool74Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0427 : BasePool := (.node gPool8p74_pool74Part0419
    gPool8p74_pool74Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0428 : BasePool := (.leaf ⟨((5075, 7016,
    -5012), (-8120, 5845, -40), (2900, 4088, 8659)), 2, 5, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0429 : BasePool := (.leaf ⟨((8275, -1676, -5368),
    (5620, 2125, 8000), (-200, -9632, 2699)), 2, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0430 : BasePool := (.node gPool8p74_pool74Part0428
    gPool8p74_pool74Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0431 : BasePool := (.leaf ⟨((-5075, -7724,
    -3832), (-6380, 6355, -4360), (5800, 232, -8149)), 2, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0432 : BasePool := (.leaf ⟨((-2995, -2320,
    -9260), (-6800, -6293, 3776), (-6700, 7424, 307)), 2, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0433 : BasePool := (.node gPool8p74_pool74Part0431
    gPool8p74_pool74Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0434 : BasePool := (.node gPool8p74_pool74Part0430
    gPool8p74_pool74Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0435 : BasePool := (.leaf ⟨((5845, -2312, 7784), (-1960,
    -9709, -1412), (7880, -700, -6125)), 2, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0436 : BasePool := (.leaf ⟨((-5075, -2552, -8236), (200,
    -9589, 2848), (-8620, 1280, 4915)), 2, 5, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0437 : BasePool := (.node gPool8p74_pool74Part0435
    gPool8p74_pool74Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0438 : BasePool := (.leaf ⟨((3445, 9208, 1856), (-9160,
    3731, -1508), (-2080, -1180, 9715)), 2, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0439 : BasePool := (.leaf ⟨((-4045, -9076, 1168), (-3980,
    595, -9160), (8240, -4168, -3851)), 2, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0440 : BasePool := (.node gPool8p74_pool74Part0438
    gPool8p74_pool74Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0441 : BasePool := (.node gPool8p74_pool74Part0437
    gPool8p74_pool74Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0442 : BasePool := (.node gPool8p74_pool74Part0434
    gPool8p74_pool74Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0443 : BasePool := (.node gPool8p74_pool74Part0427
    gPool8p74_pool74Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0444 : BasePool := (.node gPool8p74_pool74Part0412
    gPool8p74_pool74Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0445 : BasePool := (.leaf ⟨((8845, 4540, -1120), (-580,
    3443, 9376), (4640, -8224,
    3307)), 2, 6, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0446 : BasePool := (.leaf ⟨((7795, 5020, -3760), (1180,
    4717, 8744), (6160, -7256, 3083)),
    2, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0447 : BasePool := (.node gPool8p74_pool74Part0445
    gPool8p74_pool74Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0448 : BasePool := (.leaf ⟨((9715, -188, 2384), (580,
    -9491,
    -3112), (2320, 3160, -9205)),
    2, 6, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0449 : BasePool := (.leaf ⟨((8315, 4364, -3452), (-2780,
    8635, 4220), (4820, -2548, 8389)), 2, 6,
    9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0450 : BasePool := (.node gPool8p74_pool74Part0448
    gPool8p74_pool74Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0451 : BasePool := (.node gPool8p74_pool74Part0447
    gPool8p74_pool74Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0452 : BasePool := (.leaf ⟨((7315, -6428, -2296), (-6820,
    -7021, -2072), (-280, 3080,
    -9515)), 2, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0453 : BasePool := (.leaf ⟨((-8555, 4336, -2848), (2320,
    -1715, -9580), (-4640, -8852,
    461)), 2, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0454 : BasePool := (.node gPool8p74_pool74Part0452
    gPool8p74_pool74Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0455 : BasePool := (.leaf ⟨((-365, -6728, -7396), (-6520,
    5771, -4928), (7580,
    4640, -4595)), 2, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0456 : BasePool := (.leaf ⟨((9995, -328, 304), (-440,
    -8429,
    5372), (80, -5380,
    -8435)), 2, 6, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0457 : BasePool := (.node gPool8p74_pool74Part0455
    gPool8p74_pool74Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0458 : BasePool := (.node gPool8p74_pool74Part0454
    gPool8p74_pool74Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0459 : BasePool := (.node gPool8p74_pool74Part0451
    gPool8p74_pool74Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0460 : BasePool := (.leaf ⟨((-8845, 4292, -1856), (-1340,
    -6131,
    -7792), (-4480, -6640, 5995)), 2, 6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0461 : BasePool := (.leaf ⟨((-3541, -5288, -7720),
    (-6520,
    7315,
    -2020), (6712, 4316, -6035)), 3, 1, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0462 : BasePool := (.node gPool8p74_pool74Part0460
    gPool8p74_pool74Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0463 : BasePool := (.leaf ⟨((5075, -2900, 8120), (-6508,
    -7469, 1400), (5656, -5992, -5675)), 3, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0464 : BasePool := (.leaf ⟨((6149, 7132, 3380), (-620,
    -3835,
    9220), (7868, -5876, -1915)), 3, 1, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0465 : BasePool := (.node gPool8p74_pool74Part0463
    gPool8p74_pool74Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0466 : BasePool := (.node gPool8p74_pool74Part0462
    gPool8p74_pool74Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0467 : BasePool := (.leaf ⟨((-4019, -7792, -4820),
    (-3440, -3595, 8680), (-8492, 5144, -1235)), 3, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0468 : BasePool := (.leaf ⟨((403, 4004, 9160), (8996,
    3853, -2080), (-4360, 8320, -3445)), 3, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0469 : BasePool := (.node gPool8p74_pool74Part0467
    gPool8p74_pool74Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0470 : BasePool := (.leaf ⟨((3451, 8468, 4060),
    (-8260, 4795, -2980), (-4468, -2324, 8645)), 3, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0471 : BasePool := (.leaf ⟨((-8149, 4168, 4040),
    (5800, 6125, 5380), (-232, 6724, -7405)), 3, 1, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0472 : BasePool := (.node gPool8p74_pool74Part0470
    gPool8p74_pool74Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0473 : BasePool := (.node gPool8p74_pool74Part0469
    gPool8p74_pool74Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0474 : BasePool := (.node gPool8p74_pool74Part0466
    gPool8p74_pool74Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0475 : BasePool := (.node gPool8p74_pool74Part0459
    gPool8p74_pool74Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0476 : BasePool := (.leaf ⟨((-4165, -9020, -1180), (8908,
    -3781, -2540), (1844, -2108, 9605)), 3, 1, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0477 : BasePool := (.leaf ⟨((-2773, -7064, -6520), (6136,
    3923, -6860), (7400, -5900, 3245)), 3, 1, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0478 : BasePool := (.node gPool8p74_pool74Part0476
    gPool8p74_pool74Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0479 : BasePool := (.leaf ⟨((9467, -3044, 1100), (-1844,
    -7867, -5900), (2660, 5380, -8005)), 3, 1, 20,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0480 : BasePool := (.leaf ⟨((-5491, -7388, 3920), (-2780,
    6035, 7480), (-7888, 3016, -5365)), 3, 1, 24,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0481 : BasePool := (.node gPool8p74_pool74Part0479
    gPool8p74_pool74Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0482 : BasePool := (.node gPool8p74_pool74Part0478
    gPool8p74_pool74Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0483 : BasePool := (.leaf ⟨((1747, 9800, -1004), (-7960,
    2005, 5720), (5804, -200, 8147)), 3,
    2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0484 : BasePool := (.leaf ⟨((-8173, 1240, 5636), (-280,
    -9845, 1760), (5764, 1280, 8077)), 3, 2, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0485 : BasePool := (.node gPool8p74_pool74Part0483
    gPool8p74_pool74Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0486 : BasePool := (.leaf ⟨((-7469, 1400, 6508), (5992,
    5675, 5656), (-2900, 8120, -5075)), 3, 2, 9,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0487 : BasePool := (.leaf ⟨((3661, 2900, 8848), (-7252,
    -5075, 4664), (5840, -8120, 245)), 3, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0488 : BasePool := (.node gPool8p74_pool74Part0486
    gPool8p74_pool74Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0489 : BasePool := (.node gPool8p74_pool74Part0485
    gPool8p74_pool74Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0490 : BasePool := (.node gPool8p74_pool74Part0482
    gPool8p74_pool74Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0491 : BasePool := (.leaf ⟨((4757, 8800, 176), (1760,
    -755,
    -9820), (-8624, 4700, -1907)),
    3, 2, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0492 : BasePool := (.leaf ⟨((1669, 9860, -308), (8492,
    -1595, -5044), (-5020, 580, -8635)), 3, 2,
    24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0493 : BasePool := (.node gPool8p74_pool74Part0491
    gPool8p74_pool74Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0494 : BasePool := (.leaf ⟨((2923, 8240, 4864), (9040,
    -4045, 1420), (3136, 3980, -8627)), 3, 2,
    24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0495 : BasePool := (.leaf ⟨((8261, -4220, -3748), (5452,
    7685, 3364), (1460, -4820, 8645)), 3, 3, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0496 : BasePool := (.node gPool8p74_pool74Part0494
    gPool8p74_pool74Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0497 : BasePool := (.node gPool8p74_pool74Part0493
    gPool8p74_pool74Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0498 : BasePool := (.leaf ⟨((6227, 2740, -7336), (3380,
    -9395, -640), (-7064, -2080,
    -6773)), 3, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0499 : BasePool := (.leaf ⟨((7531, 6560, 592), (-5408,
    5645,
    6244), (3760, -5020, 7795)),
    3, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0500 : BasePool := (.node gPool8p74_pool74Part0498
    gPool8p74_pool74Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0501 : BasePool := (.leaf ⟨((-5933, 3500, -7256), (-20,
    9005, 4360), (8056, 2600, -5333)),
    3, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0502 : BasePool := (.leaf ⟨((-7675, 5620, -3100), (284,
    5125, 8588), (6412, 6500, -4091)), 3, 3,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0503 : BasePool := (.node gPool8p74_pool74Part0501
    gPool8p74_pool74Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0504 : BasePool := (.node gPool8p74_pool74Part0500
    gPool8p74_pool74Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0505 : BasePool := (.node gPool8p74_pool74Part0497
    gPool8p74_pool74Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0506 : BasePool := (.node gPool8p74_pool74Part0490
    gPool8p74_pool74Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0507 : BasePool := (.node gPool8p74_pool74Part0475
    gPool8p74_pool74Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0508 : BasePool := (.node gPool8p74_pool74Part0444
    gPool8p74_pool74Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0509 : BasePool := (.node gPool8p74_pool74Part0381
    gPool8p74_pool74Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p74_pool74Part0510 : BasePool := (.node gPool8p74_pool74Part0254
    gPool8p74_pool74Part0509)

/-- Generated certificate root. -/
noncomputable def pool74 : BasePool := gPool8p74_pool74Part0510

theorem pool74_ok : poolValid 23 29 dirs23 dirs29 pool74 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
