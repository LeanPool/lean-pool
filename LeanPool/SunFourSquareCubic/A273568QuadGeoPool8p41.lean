/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p41 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool41` for the quad geo pool8p41 case. -/
noncomputable abbrev gPool8p41_pool41_part_0000 : BasePool := (.leaf ⟨((-8659, -5012, -40), (2900,
    -5075, 8120), (-4088, 7016, 5845)), 3, 1, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0001 : BasePool := (.leaf ⟨((5755, 2540, 7780), (1508,
    9019,
    -4060), (-8044, 3508, 4805)), 3, 1, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0002 : BasePool := (.node gPool8p41_pool41_part_0000
    gPool8p41_pool41_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0003 : BasePool := (.leaf ⟨((1229, 9772, 1760), (-6700,
    2125,
    -7120), (-7328, -304, 6805)), 3, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0004 : BasePool := (.leaf ⟨((3373, 1364, -9320), (-5036,
    8627,
    -560), (7960, 4880, 3595)), 3, 1, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0005 : BasePool := (.node gPool8p41_pool41_part_0003
    gPool8p41_pool41_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0006 : BasePool := (.node gPool8p41_pool41_part_0002
    gPool8p41_pool41_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0007 : BasePool := (.leaf ⟨((-5387, 1784, -8240),
    (-4984, 7213, 4820), (6800, 6700, -2995)), 3, 1, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0008 : BasePool := (.leaf ⟨((-4757, 8624, -1760), (176,
    -1907, -9820), (-8800, -4700, 755)), 3, 1, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0009 : BasePool := (.node gPool8p41_pool41_part_0007
    gPool8p41_pool41_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0010 : BasePool := (.leaf ⟨((-365, -9820, -1880),
    (668, -1901, 9800), (-9976, 232, 725)), 3, 1, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0011 : BasePool := (.leaf ⟨((-3605, 7280, -5840), (-8624,
    -205, 5068), (3568, 6860, 6349)), 3, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0012 : BasePool := (.node gPool8p41_pool41_part_0010
    gPool8p41_pool41_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0013 : BasePool := (.node gPool8p41_pool41_part_0009
    gPool8p41_pool41_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0014 : BasePool := (.node gPool8p41_pool41_part_0006
    gPool8p41_pool41_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0015 : BasePool := (.leaf ⟨((-251, 4220,
    -9068), (-9932, 965, 724), (1180, 9020, 4165)), 3, 2, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0016 : BasePool := (.leaf ⟨((-4819, -6740, -5608),
    (-1708, -5555, 8144), (-8600, 4880, 1525)), 3, 3, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0017 : BasePool := (.node gPool8p41_pool41_part_0015
    gPool8p41_pool41_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0018 : BasePool := (.leaf ⟨((-43, 760, -9976),
    (6040, 7955, 580), (7976, -6020, -493)), 3, 3, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0019 : BasePool := (.leaf ⟨((3725, 4000, -8380), (-3392,
    -7819, -5240), (-8644, 4792, -1555)), 3, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0020 : BasePool := (.node gPool8p41_pool41_part_0018
    gPool8p41_pool41_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0021 : BasePool := (.node gPool8p41_pool41_part_0017
    gPool8p41_pool41_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0022 : BasePool := (.leaf ⟨((-6131, -7792,
    -1340), (6640, -5995, 4480), (-4292, 1856, 8845)), 3, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0023 : BasePool := (.leaf ⟨((5075, -5012,
    7016), (2900, 8659, 4088), (-8120, -40, 5845)), 3, 6, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0024 : BasePool := (.node gPool8p41_pool41_part_0022
    gPool8p41_pool41_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0025 : BasePool := (.leaf ⟨((-3973, -9164,
    580), (-3164, 773, -9460), (8620, -3940, -3205)), 4, 1, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0026 : BasePool := (.leaf ⟨((43, -1576, -9880),
    (4024, -9043, 1460), (-9160, -3980, 595)), 4, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0027 : BasePool := (.node gPool8p41_pool41_part_0025
    gPool8p41_pool41_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0028 : BasePool := (.node gPool8p41_pool41_part_0024
    gPool8p41_pool41_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0029 : BasePool := (.node gPool8p41_pool41_part_0021
    gPool8p41_pool41_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0030 : BasePool := (.node gPool8p41_pool41_part_0014
    gPool8p41_pool41_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0031 : BasePool := (.leaf ⟨((571, 2828, -9580), (9820,
    -1915, 20), (-1828, -9404, -2885)), 4, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0032 : BasePool := (.leaf ⟨((2555, -8780, 4060), (-4676,
    2555, 8468), (-8468, -4060, -3451)), 4, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0033 : BasePool := (.node gPool8p41_pool41_part_0031
    gPool8p41_pool41_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0034 : BasePool := (.leaf ⟨((-8525, 4880, -1900), (304,
    4085, 9128), (5228, 7720, -3629)), 4, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0035 : BasePool := (.leaf ⟨((5381, 2380, 8092), (-8092,
    4165, 4156), (-2380, -8780, 4165)), 4, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0036 : BasePool := (.node gPool8p41_pool41_part_0034
    gPool8p41_pool41_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0037 : BasePool := (.node gPool8p41_pool41_part_0033
    gPool8p41_pool41_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0038 : BasePool := (.leaf ⟨((5485, -7780, 3080), (-7708,
    -6131, -1760), (3256, -1408, -9355)), 4, 4, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0039 : BasePool := (.leaf ⟨((9101, 2332, -3440), (-3100,
    9325, -1880), (2768, 2776, 9205)), 4, 4, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0040 : BasePool := (.node gPool8p41_pool41_part_0038
    gPool8p41_pool41_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0041 : BasePool := (.leaf ⟨((-7795, -4880, 3940), (5680,
    -2827, 7736), (-2660, 8264, 4973)), 4, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0042 : BasePool := (.leaf ⟨((-325, 484, 9988), (-6380,
    7685,
    -580), (-7700, -6388, 59)), 4, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0043 : BasePool := (.node gPool8p41_pool41_part_0041
    gPool8p41_pool41_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0044 : BasePool := (.node gPool8p41_pool41_part_0040
    gPool8p41_pool41_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0045 : BasePool := (.node gPool8p41_pool41_part_0037
    gPool8p41_pool41_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0046 : BasePool := (.leaf ⟨((5755, -7780, 2540), (3700,
    5243, 7676), (-7300, -3476, 5893)), 4, 6,
    23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0047 : BasePool := (.leaf ⟨((-8845, -1856, -4292),
    (-1120,
    -8075, 5800), (-4540, 5608, 6931)), 4, 6, 24,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0048 : BasePool := (.node gPool8p41_pool41_part_0046
    gPool8p41_pool41_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0049 : BasePool := (.leaf ⟨((-5125, 3508, -7844), (-7900,
    1669, 5908), (3380, 9220, 1915)), 4, 6, 24,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0050 : BasePool := (.leaf ⟨((-8845, -1856, -4292), (4480,
    -5995, -6640), (-1340, -7792, 6131)), 4, 6, 24,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0051 : BasePool := (.node gPool8p41_pool41_part_0049
    gPool8p41_pool41_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0052 : BasePool := (.node gPool8p41_pool41_part_0048
    gPool8p41_pool41_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0053 : BasePool := (.leaf ⟨((8845, 4060, -2320), (-4292,
    9019, -580), (1856, 1508, 9715)),
    2, 1, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0054 : BasePool := (.leaf ⟨((-8555, -5104, -928), (2320,
    -5365, 8120), (-4640, 6728, 5771)), 4, 6,
    19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0055 : BasePool := (.node gPool8p41_pool41_part_0053
    gPool8p41_pool41_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0056 : BasePool := (.leaf ⟨((8809, -4738, -230), (-4462,
    -8441, 2990), (-1610, -2530, -9545)), 3,
    1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0057 : BasePool := (.leaf ⟨((-7575, 4050, -5130), (6534,
    4887, -5790), (162, -7734, -6345)), 0, 1, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0058 : BasePool := (.node gPool8p41_pool41_part_0056
    gPool8p41_pool41_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0059 : BasePool := (.node gPool8p41_pool41_part_0055
    gPool8p41_pool41_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0060 : BasePool := (.node gPool8p41_pool41_part_0052
    gPool8p41_pool41_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0061 : BasePool := (.node gPool8p41_pool41_part_0045
    gPool8p41_pool41_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0062 : BasePool := (.node gPool8p41_pool41_part_0030
    gPool8p41_pool41_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0063 : BasePool := (.leaf ⟨((-585, -7470, -6630), (9870,
    585,
    -1530), (1530, -6630, 7335)), 0, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0064 : BasePool := (.leaf ⟨((1305, 990, 9870), (-9570,
    2745,
    990),
    (-2610, -9570, 1305)), 0, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0065 : BasePool := (.node gPool8p41_pool41_part_0063
    gPool8p41_pool41_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0066 : BasePool := (.leaf ⟨((7405, 1660, -6520), (-6460,
    -955,
    -7580), (-1880, 9820, 365)), 2, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0067 : BasePool := (.leaf ⟨((-7795, -1760, 6020), (-6160,
    3955,
    -6820), (-1180, -9020, -4165)), 3, 0, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0068 : BasePool := (.node gPool8p41_pool41_part_0066
    gPool8p41_pool41_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0069 : BasePool := (.node gPool8p41_pool41_part_0065
    gPool8p41_pool41_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0070 : BasePool := (.leaf ⟨((5365, 3920, 7480),
    (2320, -9205, 3160), (8120, 40, -5845)), 3, 0, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0071 : BasePool := (.leaf ⟨((685, 5720, 8180), (-9880,
    1555, -260), (-1420, -8060, 5755)), 4, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0072 : BasePool := (.node gPool8p41_pool41_part_0070
    gPool8p41_pool41_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0073 : BasePool := (.leaf ⟨((5995, 8000, -400), (-8000,
    6005, 200), (400, 200, 9995)), 4, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0074 : BasePool := (.leaf ⟨((-8315, -4420, 3380), (-4420,
    1555,
    -8840), (3380, -8840, -3245)), 4, 0, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0075 : BasePool := (.node gPool8p41_pool41_part_0073
    gPool8p41_pool41_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0076 : BasePool := (.node gPool8p41_pool41_part_0072
    gPool8p41_pool41_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0077 : BasePool := (.node gPool8p41_pool41_part_0069
    gPool8p41_pool41_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0078 : BasePool := (.leaf ⟨((3255, 7290,
    -6030), (8946, -297, 4470), (3078, -6846, -6615)), 0, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0079 : BasePool := (.leaf ⟨((6951, -6282,
    -3510), (7182, 5751, 3930), (-450, -5250, 8505)), 0, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0080 : BasePool := (.node gPool8p41_pool41_part_0078
    gPool8p41_pool41_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0081 : BasePool := (.leaf ⟨((-3255,
    4410, 8370), (-7074, 4743, -5250), (-6282, -7626, 1575)), 0, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0082 : BasePool := (.leaf ⟨((5463, 1890,
    8166), (-6534, -5145, 5562), (5250, -8370, -1575)), 0, 3, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0083 : BasePool := (.node gPool8p41_pool41_part_0081
    gPool8p41_pool41_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0084 : BasePool := (.node gPool8p41_pool41_part_0080
    gPool8p41_pool41_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0085 : BasePool := (.leaf ⟨((-7911, 4698, 3930), (-1998,
    4089, -8910), (-5790, -7830, -2295)), 0, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0086 : BasePool := (.leaf ⟨((5145, 1890, 8370), (6534,
    5463,
    -5250), (-5562, 8166, 1575)), 0, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0087 : BasePool := (.node gPool8p41_pool41_part_0085
    gPool8p41_pool41_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0088 : BasePool := (.leaf ⟨((855, 5358, 8406), (-4470,
    -7335, 5130), (8910, -4194, 1767)), 0, 6, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0089 : BasePool := (.leaf ⟨((-307,
    -4276, 9040), (-76, -9043, -4280), (10000, -200, 245)), 2, 1, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0090 : BasePool := (.node gPool8p41_pool41_part_0088
    gPool8p41_pool41_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0091 : BasePool := (.node gPool8p41_pool41_part_0087
    gPool8p41_pool41_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0092 : BasePool := (.node gPool8p41_pool41_part_0084
    gPool8p41_pool41_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0093 : BasePool := (.node gPool8p41_pool41_part_0077
    gPool8p41_pool41_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0094 : BasePool := (.leaf ⟨((-5653, -496, -8240), (-7504,
    -3853, 5380), (-3440, 9220, 1805)), 2, 4,
    5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0095 : BasePool := (.leaf ⟨((-4435, -2584, -8588),
    (-5320,
    -6955, 4840), (-7220, 6712, 1709)), 2, 6, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0096 : BasePool := (.node gPool8p41_pool41_part_0094
    gPool8p41_pool41_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0097 : BasePool := (.leaf ⟨((-1285, 2012, -9716), (1420,
    -9659, -2188), (-9820, -1660, 955)), 2, 6,
    10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0098 : BasePool := (.leaf ⟨((-8635, -2780, 4220), (3668,
    2299, 9020), (-3476, 9332, -965)), 3, 1, 19,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0099 : BasePool := (.node gPool8p41_pool41_part_0097
    gPool8p41_pool41_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0100 : BasePool := (.node gPool8p41_pool41_part_0096
    gPool8p41_pool41_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0101 : BasePool := (.leaf ⟨((-2285, -5380, -8120),
    (-9596,
    2675, 928), (1672, 8000, -5771)),
    3, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0102 : BasePool := (.leaf ⟨((-725, 9800, -1880), (-9512,
    -109, 3100), (3016, 2012, 9325)), 3, 4, 16,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0103 : BasePool := (.node gPool8p41_pool41_part_0101
    gPool8p41_pool41_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0104 : BasePool := (.leaf ⟨((8627, -2036, 4640), (1036,
    9677, 2320), (-4960, -1520, 8555)), 3, 4,
    21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0105 : BasePool := (.leaf ⟨((-7675, 6076, -2068), (-5620,
    -4805, 6740), (3100, 6332, 7099)), 3, 6, 21,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0106 : BasePool := (.node gPool8p41_pool41_part_0104
    gPool8p41_pool41_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0107 : BasePool := (.node gPool8p41_pool41_part_0103
    gPool8p41_pool41_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0108 : BasePool := (.node gPool8p41_pool41_part_0100
    gPool8p41_pool41_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0109 : BasePool := (.leaf ⟨((8275, 5300, 1880), (-3212,
    1709, 9320), (4616, -8312,
    3115)), 4, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0110 : BasePool := (.leaf ⟨((-1525, 400, 9880), (-9808,
    -1331, -1460), (1256, -9908, 595)),
    4, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0111 : BasePool := (.node gPool8p41_pool41_part_0109
    gPool8p41_pool41_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0112 : BasePool := (.leaf ⟨((7571, -5720, -3172), (728,
    -4085, 9104), (-6500, -7120,
    -2675)), 3, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0113 : BasePool := (.leaf ⟨((3445, 8320, -4360), (6080,
    -5515, -5720), (-7160, -680,
    -6955)), 2, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0114 : BasePool := (.node gPool8p41_pool41_part_0112
    gPool8p41_pool41_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0115 : BasePool := (.node gPool8p41_pool41_part_0111
    gPool8p41_pool41_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0116 : BasePool := (.leaf ⟨((-395, 8680, -4960), (8680,
    -2165, -4480),
    (-4960, -4480, -7445)), 2, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0117 : BasePool := (.leaf ⟨((7795, 6080, -1540), (-5680,
    7885, 2380),
    (2660, -980, 9595)), 4, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0118 : BasePool := (.node gPool8p41_pool41_part_0116
    gPool8p41_pool41_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0119 : BasePool := (.leaf ⟨((7335, -1770, -6570), (-6654,
    153,
    -7470), (1422, 9846, -1065)), 0, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0120 : BasePool := (.leaf ⟨((-6615, -1038, 7434), (-4470,
    8505,
    -2790), (-6030, -5166, -6087)), 0, 6, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0121 : BasePool := (.node gPool8p41_pool41_part_0119
    gPool8p41_pool41_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0122 : BasePool := (.node gPool8p41_pool41_part_0118
    gPool8p41_pool41_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0123 : BasePool := (.node gPool8p41_pool41_part_0115
    gPool8p41_pool41_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0124 : BasePool := (.node gPool8p41_pool41_part_0108
    gPool8p41_pool41_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0125 : BasePool := (.node gPool8p41_pool41_part_0093
    gPool8p41_pool41_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0126 : BasePool := (.node gPool8p41_pool41_part_0062
    gPool8p41_pool41_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0127 : BasePool := (.leaf ⟨((8505, 4470, 2790), (-5250,
    7641, 3762), (-450, -4662, 8841)), 0, 6, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0128 : BasePool := (.leaf ⟨((-6931, -7192, 580), (1240,
    -395, 9920), (-7108, 6944, 1165)), 2, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0129 : BasePool := (.node gPool8p41_pool41_part_0127
    gPool8p41_pool41_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0130 : BasePool := (.leaf ⟨((-5051, -5732, -6460),
    (-8620,
    2885, 4180), (-532, 7676, -6395)), 2, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0131 : BasePool := (.leaf ⟨((-5387, -1784, 8240), (4984,
    7213, 4820), (-6800, 6700, -2995)), 2, 4, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0132 : BasePool := (.node gPool8p41_pool41_part_0130
    gPool8p41_pool41_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0133 : BasePool := (.node gPool8p41_pool41_part_0129
    gPool8p41_pool41_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0134 : BasePool := (.leaf ⟨((6955, 5720, 4360), (-6136,
    1555, 7748), (3752, -8060, 4589)), 3, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0135 : BasePool := (.leaf ⟨((-5333, -8056, -2600), (7256,
    -5933, 3500), (-4360, -20, 9005)), 3, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0136 : BasePool := (.node gPool8p41_pool41_part_0134
    gPool8p41_pool41_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0137 : BasePool := (.leaf ⟨((-187, -9884, -1540), (9716,
    187, -2380), (2380, -1540, 9595)), 3, 4, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0138 : BasePool := (.leaf ⟨((9845, 1240, 1280), (-280,
    8173,
    -5764), (-1760, 5636, 8077)), 3, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0139 : BasePool := (.node gPool8p41_pool41_part_0137
    gPool8p41_pool41_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0140 : BasePool := (.node gPool8p41_pool41_part_0136
    gPool8p41_pool41_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0141 : BasePool := (.node gPool8p41_pool41_part_0133
    gPool8p41_pool41_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0142 : BasePool := (.leaf ⟨((1235, 9880, -980), (1352,
    811,
    9880), (9836, -1352, -1235)), 4,
    1, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0143 : BasePool := (.leaf ⟨((8045, 5320, -2660), (-1064,
    -3115, -9448), (-5852, 7880, -1939)), 4, 3,
    3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0144 : BasePool := (.node gPool8p41_pool41_part_0142
    gPool8p41_pool41_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0145 : BasePool := (.leaf ⟨((2605, 8660, 4280), (-1492,
    -4019, 9040), (9544, -2992, 245)), 4, 4,
    5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0146 : BasePool := (.leaf ⟨((-7885, 1504, -5972), (-6080,
    -3445, 7160), (-980, 9272, 3629)), 4, 6, 23,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0147 : BasePool := (.node gPool8p41_pool41_part_0145
    gPool8p41_pool41_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0148 : BasePool := (.node gPool8p41_pool41_part_0144
    gPool8p41_pool41_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0149 : BasePool := (.leaf ⟨((-755, -8800, 4700), (-1760,
    4757, 8624), (-9820, -176, -1907)),
    4, 6, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0150 : BasePool := (.leaf ⟨((1555, -5240, -8380), (-4040,
    7405, -5380), (9020, 4220, -965)), 2, 0,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0151 : BasePool := (.node gPool8p41_pool41_part_0149
    gPool8p41_pool41_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0152 : BasePool := (.leaf ⟨((-2605, -2540, 9320), (-7340,
    -5755, -3620), (6280, -7780, -365)), 3,
    0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0153 : BasePool := (.leaf ⟨((-1555, -4040, -9020),
    (-5240,
    -7405, 4220), (-8380, 5380, -965)), 4, 0, 6,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0154 : BasePool := (.node gPool8p41_pool41_part_0152
    gPool8p41_pool41_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0155 : BasePool := (.node gPool8p41_pool41_part_0151
    gPool8p41_pool41_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0156 : BasePool := (.node gPool8p41_pool41_part_0148
    gPool8p41_pool41_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0157 : BasePool := (.node gPool8p41_pool41_part_0141
    gPool8p41_pool41_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0158 : BasePool := (.leaf ⟨((1575, -8370, 5250), (-9870,
    -1575, 450), (450,
    -5250, -8505)), 0, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0159 : BasePool := (.leaf ⟨((7305, -1890, -6570), (2430,
    9705, -90), (6390, -1530,
    7545)), 0, 0, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0160 : BasePool := (.node gPool8p41_pool41_part_0158
    gPool8p41_pool41_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0161 : BasePool := (.leaf ⟨((-5845, 6520, -4840), (-7880,
    -3115, 5320), (1960,
    6920, 6955)), 3, 0, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0162 : BasePool := (.leaf ⟨((6615, -3630, 6570), (-42,
    -8775, -4806), (7506, 3150,
    -5817)), 0, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0163 : BasePool := (.node gPool8p41_pool41_part_0161
    gPool8p41_pool41_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0164 : BasePool := (.node gPool8p41_pool41_part_0160
    gPool8p41_pool41_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0165 : BasePool := (.leaf ⟨((-3255, -4410, -8370), (7074,
    4743, -5250),
    (6282, -7626, 1575)), 0, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0166 : BasePool := (.leaf ⟨((461, 9580, -2848), (-8852,
    1715, 4336), (4640,
    2320, 8555)), 3, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0167 : BasePool := (.node gPool8p41_pool41_part_0165
    gPool8p41_pool41_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0168 : BasePool := (.leaf ⟨((8315, -2780, -4820), (2092,
    -6469, 7340),
    (-5156, -7108, -4795)), 4, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0169 : BasePool := (.leaf ⟨((-8173, 2236, 5320), (764,
    -8723, 4840), (5720,
    4360, 6955)), 4, 1, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0170 : BasePool := (.node gPool8p41_pool41_part_0168
    gPool8p41_pool41_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0171 : BasePool := (.node gPool8p41_pool41_part_0167
    gPool8p41_pool41_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0172 : BasePool := (.node gPool8p41_pool41_part_0164
    gPool8p41_pool41_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0173 : BasePool := (.leaf ⟨((-1805, 8240, -5380), (-7888,
    2059, 5800), (5884, 5288, 6125)), 4, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0174 : BasePool := (.leaf ⟨((-4091, -6412, 6500), (3100,
    -7675,
    -5620), (8588, -284, 5125)), 4, 4, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0175 : BasePool := (.node gPool8p41_pool41_part_0173
    gPool8p41_pool41_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0176 : BasePool := (.leaf ⟨((7675, 2636, 5852), (-3620,
    -5755, 7340), (5300, -7748, -3461)), 4, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0177 : BasePool := (.leaf ⟨((-7047, 3654, 6090), (-6090,
    1305,
    -7830), (-3654, -9222, 1305)), 0, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0178 : BasePool := (.node gPool8p41_pool41_part_0176
    gPool8p41_pool41_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0179 : BasePool := (.node gPool8p41_pool41_part_0175
    gPool8p41_pool41_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0180 : BasePool := (.leaf ⟨((5655, -6786, 4698),
    (2610, 6873, 6786), (-7830, -2610, 5655)), 0, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0181 : BasePool := (.leaf ⟨((8855, -2530, -3910), (1610,
    9545, -2530), (4370, 1610, 8855)), 1, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0182 : BasePool := (.node gPool8p41_pool41_part_0180
    gPool8p41_pool41_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0183 : BasePool := (.leaf ⟨((-8555, 2320, 4640), (-2320,
    6293, -7424), (-4640, -7424, -4843)), 2, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0184 : BasePool := (.leaf ⟨((-3451, 8468, -4060), (2900,
    5075,
    8120), (8932, 1624, -4205)), 1, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0185 : BasePool := (.node gPool8p41_pool41_part_0183
    gPool8p41_pool41_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0186 : BasePool := (.node gPool8p41_pool41_part_0182
    gPool8p41_pool41_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0187 : BasePool := (.node gPool8p41_pool41_part_0179
    gPool8p41_pool41_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0188 : BasePool := (.node gPool8p41_pool41_part_0172
    gPool8p41_pool41_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0189 : BasePool := (.node gPool8p41_pool41_part_0157
    gPool8p41_pool41_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0190 : BasePool := (.leaf ⟨((-8845, 580, 4640), (3364,
    7685,
    5452), (-3248, 6380, -6989)), 3, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0191 : BasePool := (.leaf ⟨((3973,
    -4060, -8236), (580, -8845, 4640), (-9164, -2320, -3277)), 4, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0192 : BasePool := (.node gPool8p41_pool41_part_0190
    gPool8p41_pool41_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0193 : BasePool := (.leaf ⟨((1127, -2530, -9614), (9614,
    -2185, 1702), (-2530, -9430, 2185)), 2, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0194 : BasePool := (.leaf ⟨((-3703, -4646, -8050),
    (-1610,
    8855, -4370), (9154, -322, -4025)), 3, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0195 : BasePool := (.node gPool8p41_pool41_part_0193
    gPool8p41_pool41_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0196 : BasePool := (.node gPool8p41_pool41_part_0192
    gPool8p41_pool41_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0197 : BasePool := (.leaf ⟨((-8119, 1058, 5750), (-5842,
    -1081, -8050), (-230, -9890, 1495)), 1, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0198 : BasePool := (.leaf ⟨((7337, -5566, -3910), (6670,
    7015, 2530), (1334, -4462, 8855)), 1, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0199 : BasePool := (.node gPool8p41_pool41_part_0197
    gPool8p41_pool41_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0200 : BasePool := (.leaf ⟨((-8119, 230, 5842), (-5750,
    1495, -8050), (-1058, -9890, -1081)), 2, 3, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0201 : BasePool := (.leaf ⟨((-5415, -3870, -7470), (6930,
    2985, -6570), (4770, -8730, 1065)), 0, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0202 : BasePool := (.node gPool8p41_pool41_part_0200
    gPool8p41_pool41_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0203 : BasePool := (.node gPool8p41_pool41_part_0199
    gPool8p41_pool41_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0204 : BasePool := (.node gPool8p41_pool41_part_0196
    gPool8p41_pool41_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0205 : BasePool := (.leaf ⟨((-595, -9880, -1460), (8680,
    -1235, 4820), (-4940, -980, 8645)),
    2, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0206 : BasePool := (.leaf ⟨((7955, -3160, -5180), (-760,
    7955, -6020), (6020, 5180, 6085)), 2, 0,
    24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0207 : BasePool := (.node gPool8p41_pool41_part_0205
    gPool8p41_pool41_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0208 : BasePool := (.leaf ⟨((-3245, 7400, -5900), (9400,
    3245, -1100), (1100, -5900, -8005)), 3,
    0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0209 : BasePool := (.leaf ⟨((5075, -3500, -7880), (-6380,
    -7675, -700), (-5800, 5380, -6125)), 4, 0,
    14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0210 : BasePool := (.node gPool8p41_pool41_part_0208
    gPool8p41_pool41_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0211 : BasePool := (.node gPool8p41_pool41_part_0207
    gPool8p41_pool41_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0212 : BasePool := (.leaf ⟨((2605, -9580, 1240), (-8620,
    -2885, -4180), (4360, 20,
    -9005)), 3, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0213 : BasePool := (.leaf ⟨((755, 7300, 6800), (-4700,
    -5755, 6700), (8800, -3700, 2995)),
    3, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0214 : BasePool := (.node gPool8p41_pool41_part_0212
    gPool8p41_pool41_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0215 : BasePool := (.leaf ⟨((-9605, 2780, 340), (2020,
    6035,
    7720), (1940, 7480, -6355)),
    3, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0216 : BasePool := (.leaf ⟨((2555, 9460, -2020), (-6860,
    3245, 6520), (6820, -280, 7315)), 3, 0, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0217 : BasePool := (.node gPool8p41_pool41_part_0215
    gPool8p41_pool41_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0218 : BasePool := (.node gPool8p41_pool41_part_0214
    gPool8p41_pool41_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0219 : BasePool := (.node gPool8p41_pool41_part_0211
    gPool8p41_pool41_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0220 : BasePool := (.node gPool8p41_pool41_part_0204
    gPool8p41_pool41_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0221 : BasePool := (.leaf ⟨((-5965, 3520, 7220), (-4880,
    5555, -6740),
    (-6380, -7540, -1595)), 3, 0, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0222 : BasePool := (.leaf ⟨((2285, -8120, 5380), (8680,
    4205, 2660),
    (-4420, 4060, 8005)), 4, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0223 : BasePool := (.node gPool8p41_pool41_part_0221
    gPool8p41_pool41_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0224 : BasePool := (.leaf ⟨((3725, 8380, 4000), (7900,
    -5125, 3380),
    (4880, 1900, -8525)), 4, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0225 : BasePool := (.leaf ⟨((3955, 1760, 9020), (-6160,
    7795, 1180), (-6820,
    -6020, 4165)), 4, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0226 : BasePool := (.node gPool8p41_pool41_part_0224
    gPool8p41_pool41_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0227 : BasePool := (.node gPool8p41_pool41_part_0223
    gPool8p41_pool41_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0228 : BasePool := (.leaf ⟨((2605, 620, -9640), (8980,
    -3835, 2180),
    (-3560, -9220, -1555)), 4, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0229 : BasePool := (.leaf ⟨((-365, 7780, 6280), (3620,
    -5755, 7340),
    (9320, 2540, -2605)), 1, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0230 : BasePool := (.node gPool8p41_pool41_part_0228
    gPool8p41_pool41_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0231 : BasePool := (.leaf ⟨((-1715, -8780, 4480), (9580,
    -2555,
    -1340), (2320, 4060, 8845)), 1, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0232 : BasePool := (.leaf ⟨((-5845, -6520, -4840), (7880,
    -3115,
    -5320), (1960, -6920, 6955)), 1, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0233 : BasePool := (.node gPool8p41_pool41_part_0231
    gPool8p41_pool41_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0234 : BasePool := (.node gPool8p41_pool41_part_0230
    gPool8p41_pool41_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0235 : BasePool := (.node gPool8p41_pool41_part_0227
    gPool8p41_pool41_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0236 : BasePool := (.leaf ⟨((9395, -2080,
    -2740), (-2320, -9715, -580), (-2540, 1180, -9605)), 1, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0237 : BasePool := (.leaf ⟨((1805, 2780,
    9440), (5380, -8315, 1420), (8240, 4820, -2995)), 1, 0, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0238 : BasePool := (.node gPool8p41_pool41_part_0236
    gPool8p41_pool41_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0239 : BasePool := (.leaf ⟨((755, 9860,
    -1520), (-1060, 1595, 9820), (9920, -580, 1165)), 2, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0240 : BasePool := (.leaf ⟨((-9005, 4180, -1240),
    (-20, -2885, -9580), (-4360, -8620, 2605)), 2, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0241 : BasePool := (.node gPool8p41_pool41_part_0239
    gPool8p41_pool41_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0242 : BasePool := (.node gPool8p41_pool41_part_0238
    gPool8p41_pool41_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0243 : BasePool := (.leaf ⟨((1715,
    9580, -2320), (-8780, 2555, 4060), (4480, 1340, 8845)), 3, 0, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0244 : BasePool := (.leaf ⟨((-1715, 8780,
    -4480), (-9580, -2555, -1340), (-2320, 4060, 8845)), 4, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0245 : BasePool := (.node gPool8p41_pool41_part_0243
    gPool8p41_pool41_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0246 : BasePool := (.leaf ⟨((8845,
    -2320, -4060), (1120, 9485, -2980), (4540, 2180, 8645)), 4, 0, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0247 : BasePool := (.leaf ⟨((-279, -9222,
    -3870), (-6222, -2871, 7290), (-7830, 2610, -5655)), 0, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0248 : BasePool := (.node gPool8p41_pool41_part_0246
    gPool8p41_pool41_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0249 : BasePool := (.node gPool8p41_pool41_part_0245
    gPool8p41_pool41_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0250 : BasePool := (.node gPool8p41_pool41_part_0242
    gPool8p41_pool41_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0251 : BasePool := (.node gPool8p41_pool41_part_0235
    gPool8p41_pool41_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0252 : BasePool := (.node gPool8p41_pool41_part_0220
    gPool8p41_pool41_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0253 : BasePool := (.node gPool8p41_pool41_part_0189
    gPool8p41_pool41_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0254 : BasePool := (.node gPool8p41_pool41_part_0126
    gPool8p41_pool41_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0255 : BasePool := (.leaf ⟨((4455, 8730, -2010), (1602,
    -2985, -9414), (-8814, 3870,
    -2727)), 0, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0256 : BasePool := (.leaf ⟨((4599, 6570, 5982), (1890,
    -7305, 6570), (8682, -1890,
    -4599)), 0, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0257 : BasePool := (.node gPool8p41_pool41_part_0255
    gPool8p41_pool41_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0258 : BasePool := (.leaf ⟨((-4953, 4950, 7146), (-4446,
    5625, -6978), (-7470,
    -6630, -585)), 0, 2, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0259 : BasePool := (.leaf ⟨((-2439, 9570, -1602), (8490,
    1305, -5130), (-4698,
    -2610, -8439)), 0, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0260 : BasePool := (.node gPool8p41_pool41_part_0258
    gPool8p41_pool41_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0261 : BasePool := (.node gPool8p41_pool41_part_0257
    gPool8p41_pool41_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0262 : BasePool := (.leaf ⟨((9657, -2610, -174), (-1674,
    -5655,
    -8082), (2010, 7830, -5895)), 0, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0263 : BasePool := (.leaf ⟨((1257, 8910, -4374), (-4374,
    4455, 7818),
    (8910, 930, 4455)), 0, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0264 : BasePool := (.node gPool8p41_pool41_part_0262
    gPool8p41_pool41_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0265 : BasePool := (.leaf ⟨((-441, 9138, -4050), (-3738,
    3609, 8550),
    (9270, 1890, 3255)), 0, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0266 : BasePool := (.leaf ⟨((2285, 8120, -5380), (-8680,
    4205, 2660), (4420,
    4060, 8005)), 1, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0267 : BasePool := (.node gPool8p41_pool41_part_0265
    gPool8p41_pool41_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0268 : BasePool := (.node gPool8p41_pool41_part_0264
    gPool8p41_pool41_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0269 : BasePool := (.node gPool8p41_pool41_part_0261
    gPool8p41_pool41_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0270 : BasePool := (.leaf ⟨((-8005, 5900, 1100), (1100,
    3245,
    -9400), (-5900, -7400, -3245)), 1, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0271 : BasePool := (.leaf ⟨((-7405, 5240, 4220), (4040,
    -1555,
    9020), (5380, 8380, -965)), 1, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0272 : BasePool := (.node gPool8p41_pool41_part_0270
    gPool8p41_pool41_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0273 : BasePool := (.leaf ⟨((2245, 9100, -3500), (-9100,
    3245,
    2600), (3500, 2600, 9005)), 1, 0, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0274 : BasePool := (.leaf ⟨((1595, 9860, 580), (-1060,
    755,
    -9920),
    (-9820, 1520, 1165)), 2, 0, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0275 : BasePool := (.node gPool8p41_pool41_part_0273
    gPool8p41_pool41_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0276 : BasePool := (.node gPool8p41_pool41_part_0272
    gPool8p41_pool41_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0277 : BasePool := (.leaf ⟨((-4525, -8600, 2380), (-8120,
    5075, 2900), (-3700, -620, -9275)), 4, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0278 : BasePool := (.leaf ⟨((-5515, -6080, -5720),
    (-8320,
    3445, 4360), (-680, 7160, -6955)), 4, 0, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0279 : BasePool := (.node gPool8p41_pool41_part_0277
    gPool8p41_pool41_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0280 : BasePool := (.leaf ⟨((6009, -1638, -7830), (7938,
    9, 6090), (-990, -9870, 1305)), 0, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0281 : BasePool := (.leaf ⟨((5577, 7686, 3150), (8190,
    -4455,
    -3630), (-1386, 4602, -8775)), 0, 1, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0282 : BasePool := (.node gPool8p41_pool41_part_0280
    gPool8p41_pool41_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0283 : BasePool := (.node gPool8p41_pool41_part_0279
    gPool8p41_pool41_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0284 : BasePool := (.node gPool8p41_pool41_part_0276
    gPool8p41_pool41_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0285 : BasePool := (.node gPool8p41_pool41_part_0269
    gPool8p41_pool41_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0286 : BasePool := (.leaf ⟨((-4281,
    -8658, -2610), (2358, 1719, -9570), (8730, -4710, 1305)), 0, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0287 : BasePool := (.leaf ⟨((-8841, 4662,
    -450), (-3762, -7641, -5250), (-2790, -4470, 8505)), 0, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0288 : BasePool := (.node gPool8p41_pool41_part_0286
    gPool8p41_pool41_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0289 : BasePool := (.leaf ⟨((-3609,
    -9162, 1770), (-162, 1959, 9810), (-9330, 3510, -855)), 0, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0290 : BasePool := (.leaf ⟨((-4887, 2034,
    8490), (8730, 1065, 4770), (66, 9738, -2295)), 0, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0291 : BasePool := (.node gPool8p41_pool41_part_0289
    gPool8p41_pool41_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0292 : BasePool := (.node gPool8p41_pool41_part_0288
    gPool8p41_pool41_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0293 : BasePool := (.leaf ⟨((-5751,
    7182, -3930), (-6282, -6951, -3510), (-5250, 450, 8505)), 0, 1, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0294 : BasePool := (.leaf ⟨((7065, 1470,
    -6930), (-2982, 9495, -1026), (6426, 2790, 7143)), 0, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0295 : BasePool := (.node gPool8p41_pool41_part_0293
    gPool8p41_pool41_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0296 : BasePool := (.leaf ⟨((6009,
    -990, -7938), (7830, -1305, 6090), (-1638, -9870, -9)), 0, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0297 : BasePool := (.leaf ⟨((6615, -6570,
    -3630), (2142, -2985, 9306), (-7194, -6930, -567)), 0, 2, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0298 : BasePool := (.node gPool8p41_pool41_part_0296
    gPool8p41_pool41_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0299 : BasePool := (.node gPool8p41_pool41_part_0295
    gPool8p41_pool41_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0300 : BasePool := (.node gPool8p41_pool41_part_0292
    gPool8p41_pool41_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0301 : BasePool := (.leaf ⟨((-903, 9810, 1746), (3654,
    -1305, 9222), (9270, 1470, -3465)), 0, 2, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0302 : BasePool := (.leaf ⟨((2439, 8490, 4698), (9570,
    -1305, -2610), (-1602, 5130, -8439)), 0, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0303 : BasePool := (.node gPool8p41_pool41_part_0301
    gPool8p41_pool41_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0304 : BasePool := (.leaf ⟨((3177, -6630, -6786), (8814,
    -585, 4698), (-3510, -7470, 5655)), 0, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0305 : BasePool := (.leaf ⟨((-1305, -9570, -2610),
    (-7302,
    -855, 6786), (-6714, 2790, -6873)), 0, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0306 : BasePool := (.node gPool8p41_pool41_part_0304
    gPool8p41_pool41_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0307 : BasePool := (.node gPool8p41_pool41_part_0303
    gPool8p41_pool41_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0308 : BasePool := (.leaf ⟨((6087, -6030, -5166), (-7434,
    -6615, -1038), (-2790, 4470, -8505)), 0, 3, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0309 : BasePool := (.leaf ⟨((855, 8910, -4470), (8406,
    1767,
    5130), (5358, -4194, -7335)), 0, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0310 : BasePool := (.node gPool8p41_pool41_part_0308
    gPool8p41_pool41_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0311 : BasePool := (.leaf ⟨((-7785, 3630, 5130), (5034,
    -1287, 8550), (3762, 9234, -825)), 0, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0312 : BasePool := (.leaf ⟨((-1929, 5922, -7830), (378,
    -7929, -6090), (-9810, -1470, 1305)), 0, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0313 : BasePool := (.node gPool8p41_pool41_part_0311
    gPool8p41_pool41_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0314 : BasePool := (.node gPool8p41_pool41_part_0310
    gPool8p41_pool41_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0315 : BasePool := (.node gPool8p41_pool41_part_0307
    gPool8p41_pool41_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0316 : BasePool := (.node gPool8p41_pool41_part_0300
    gPool8p41_pool41_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0317 : BasePool := (.node gPool8p41_pool41_part_0285
    gPool8p41_pool41_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0318 : BasePool := (.leaf ⟨((-7545, 2610, 6030), (-1926,
    -9657, 1770), (6282,
    174, 7785)), 0, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0319 : BasePool := (.leaf ⟨((-5625, 8250, -630), (2334,
    2313, 9450), (7938, 5166,
    -3225)), 0, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0320 : BasePool := (.node gPool8p41_pool41_part_0318
    gPool8p41_pool41_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0321 : BasePool := (.leaf ⟨((1305, -8730, 4710), (2610,
    -4281, -8658), (9570,
    2358, 1719)), 0, 5, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0322 : BasePool := (.leaf ⟨((5625, -8274, 18), (8250,
    5607,
    -774), (630, 450, 9975)),
    0, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0323 : BasePool := (.node gPool8p41_pool41_part_0321
    gPool8p41_pool41_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0324 : BasePool := (.node gPool8p41_pool41_part_0320
    gPool8p41_pool41_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0325 : BasePool := (.leaf ⟨((8505, -1902, -4914), (3930,
    8505, 3510), (3510,
    -4914, 7977)), 0, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0326 : BasePool := (.leaf ⟨((5415, 8298, 1386), (6930,
    -3465, -6330), (-4770, 4386,
    -7623)), 0, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0327 : BasePool := (.node gPool8p41_pool41_part_0325
    gPool8p41_pool41_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0328 : BasePool := (.leaf ⟨((1305, 6966, 7062), (2610,
    -7113, 6534), (9570, 990,
    -2745)), 0, 6, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0329 : BasePool := (.leaf ⟨((-2985, -8334, 4662), (6570,
    -5337, -5334), (6930, 1470,
    7065)), 0, 6, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0330 : BasePool := (.node gPool8p41_pool41_part_0328
    gPool8p41_pool41_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0331 : BasePool := (.node gPool8p41_pool41_part_0327
    gPool8p41_pool41_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0332 : BasePool := (.node gPool8p41_pool41_part_0324
    gPool8p41_pool41_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0333 : BasePool := (.leaf ⟨((3205, 8620, 3940), (7220,
    -4915,
    4880), (6140, 1280, -7795)), 1, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0334 : BasePool := (.leaf ⟨((3245, -9460, -280), (-6860,
    -2555, 6820),
    (-6520, -2020, -7315)), 1, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0335 : BasePool := (.node gPool8p41_pool41_part_0333
    gPool8p41_pool41_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0336 : BasePool := (.leaf ⟨((3955, -1760, -9020), (6160,
    7795,
    1180), (6820, -6020, 4165)), 1, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0337 : BasePool := (.leaf ⟨((-5645, 5020, -6560), (-580,
    7685, 6380),
    (8240, 3980, -4045)), 1, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0338 : BasePool := (.node gPool8p41_pool41_part_0336
    gPool8p41_pool41_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0339 : BasePool := (.node gPool8p41_pool41_part_0335
    gPool8p41_pool41_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0340 : BasePool := (.leaf ⟨((9485, -2980, -1120), (2180,
    8645, -4540), (2320, 4060, 8845)), 1, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0341 : BasePool := (.leaf ⟨((955, 9940, 620), (6860,
    -205,
    -7280), (-7220, 1120, -6835)), 2, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0342 : BasePool := (.node gPool8p41_pool41_part_0340
    gPool8p41_pool41_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0343 : BasePool := (.leaf ⟨((-7405, -5240, -4220),
    (-4040,
    -1555, 9020), (-5380, 8380, -965)), 4, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0344 : BasePool := (.leaf ⟨((3417, 3006, 8910), (1350,
    9225,
    -3630), (-9306, 2442, 2745)), 0, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0345 : BasePool := (.node gPool8p41_pool41_part_0343
    gPool8p41_pool41_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0346 : BasePool := (.node gPool8p41_pool41_part_0342
    gPool8p41_pool41_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0347 : BasePool := (.node gPool8p41_pool41_part_0339
    gPool8p41_pool41_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0348 : BasePool := (.node gPool8p41_pool41_part_0332
    gPool8p41_pool41_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0349 : BasePool := (.leaf ⟨((5145,
    -1890, -8370), (-6534, 5463, -5250), (5562, 8166, 1575)), 0, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0350 : BasePool := (.leaf ⟨((-153, 9846,
    1770), (7470, -1065, 6570), (6654, 1422, -7335)), 0, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0351 : BasePool := (.node gPool8p41_pool41_part_0349
    gPool8p41_pool41_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0352 : BasePool := (.leaf ⟨((-4521,
    -8478, -2790), (-522, -2871, 9570), (-8910, 4470, 855)), 0, 1, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0353 : BasePool := (.leaf ⟨((7785, -1770,
    -6030), (-174, -9657, 2610), (-6282, -1926, -7545)), 0, 1, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0354 : BasePool := (.node gPool8p41_pool41_part_0352
    gPool8p41_pool41_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0355 : BasePool := (.node gPool8p41_pool41_part_0351
    gPool8p41_pool41_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0356 : BasePool := (.leaf ⟨((825, -5130, -8550), (-9918,
    -1305, -174), (-1026, 8490, -5193)), 0, 2, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0357 : BasePool := (.leaf ⟨((-2361, -630, 9702), (3150,
    -9495, 150), (9198, 3090, 2439)), 0, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0358 : BasePool := (.node gPool8p41_pool41_part_0356
    gPool8p41_pool41_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0359 : BasePool := (.leaf ⟨((1929, 9810, -378), (7830,
    -1305, 6090), (5922, -1470, -7929)), 0, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0360 : BasePool := (.leaf ⟨((4887, 8730, -66), (2034,
    -1065,
    9738), (8490, -4770, -2295)), 0, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0361 : BasePool := (.node gPool8p41_pool41_part_0359
    gPool8p41_pool41_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0362 : BasePool := (.node gPool8p41_pool41_part_0358
    gPool8p41_pool41_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0363 : BasePool := (.node gPool8p41_pool41_part_0355
    gPool8p41_pool41_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0364 : BasePool := (.leaf ⟨((1575, 8370, 5250), (5562,
    -5145, 6534), (8166, 1890, -5463)), 0, 3,
    11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0365 : BasePool := (.leaf ⟨((-8439, 5130, 1602), (-2610,
    -1305, -9570), (-4698, -8490, 2439)), 0, 3, 14,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0366 : BasePool := (.node gPool8p41_pool41_part_0364
    gPool8p41_pool41_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0367 : BasePool := (.leaf ⟨((6615, 6570, 3630), (-2142,
    -2985, 9306), (7194, -6930, -567)), 0, 3,
    20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0368 : BasePool := (.leaf ⟨((-4887, 8490, -2034), (66,
    -2295, -9738), (-8730, -4770, 1065)), 0, 3, 20,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0369 : BasePool := (.node gPool8p41_pool41_part_0367
    gPool8p41_pool41_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0370 : BasePool := (.node gPool8p41_pool41_part_0366
    gPool8p41_pool41_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0371 : BasePool := (.leaf ⟨((1575, 9870, 450), (-822,
    585,
    -9954), (-9846, 1530, 903)), 0, 3,
    21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0372 : BasePool := (.leaf ⟨((297, 8154, 5790), (2610,
    -5655,
    7830), (9654, 1278, -2295)), 0, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0373 : BasePool := (.node gPool8p41_pool41_part_0371
    gPool8p41_pool41_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0374 : BasePool := (.leaf ⟨((2361, -9198, 3150), (-9702,
    -2439, 150), (630, -3090, -9495)), 0, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0375 : BasePool := (.leaf ⟨((2745, -8250, 4950), (9570,
    2871, -522), (-990, 4878, 8679)), 0, 5, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0376 : BasePool := (.node gPool8p41_pool41_part_0374
    gPool8p41_pool41_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0377 : BasePool := (.node gPool8p41_pool41_part_0373
    gPool8p41_pool41_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0378 : BasePool := (.node gPool8p41_pool41_part_0370
    gPool8p41_pool41_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0379 : BasePool := (.node gPool8p41_pool41_part_0363
    gPool8p41_pool41_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0380 : BasePool := (.node gPool8p41_pool41_part_0348
    gPool8p41_pool41_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0381 : BasePool := (.node gPool8p41_pool41_part_0317
    gPool8p41_pool41_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0382 : BasePool := (.leaf ⟨((-6615, -7434, 1038), (-6030,
    6087, 5166),
    (-4470, 2790, -8505)), 0, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0383 : BasePool := (.leaf ⟨((6345, -7578, -1554), (-4770,
    -5415, 6930),
    (-6090, -3654, -7047)), 0, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0384 : BasePool := (.node gPool8p41_pool41_part_0382
    gPool8p41_pool41_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0385 : BasePool := (.leaf ⟨((-825, -9234, -3762), (8550,
    1287,
    -5034), (5130, -3630, 7785)), 0, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0386 : BasePool := (.leaf ⟨((-1305, -9222, 3654), (-1470,
    -3465,
    -9270), (9810, -1746, -903)), 0, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0387 : BasePool := (.node gPool8p41_pool41_part_0385
    gPool8p41_pool41_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0388 : BasePool := (.node gPool8p41_pool41_part_0384
    gPool8p41_pool41_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0389 : BasePool := (.leaf ⟨((855, 9570, -2790),
    (4470, -2871, -8478), (-8910, -522, -4521)), 0, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0390 : BasePool := (.leaf ⟨((-5655, 2610, 7830),
    (7290, -2871, 6222), (3870, 9222, -279)), 0, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0391 : BasePool := (.node gPool8p41_pool41_part_0389
    gPool8p41_pool41_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0392 : BasePool := (.leaf ⟨((-8775, 4806, 42),
    (3150, 5817, -7506), (-3630, -6570, -6615)), 0, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0393 : BasePool := (.leaf ⟨((2745, -7062, -6534),
    (-9570, -1305, -2610), (990, 6966, -7113)), 0, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0394 : BasePool := (.node gPool8p41_pool41_part_0392
    gPool8p41_pool41_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0395 : BasePool := (.node gPool8p41_pool41_part_0391
    gPool8p41_pool41_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0396 : BasePool := (.node gPool8p41_pool41_part_0388
    gPool8p41_pool41_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0397 : BasePool := (.leaf ⟨((-3879, 6978, -6030), (9222,
    2871, -2610), (-90, -6570, -7545)), 0, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0398 : BasePool := (.leaf ⟨((1575, -8370, 5250), (-6282,
    3255, 7074), (-7626, -4410, -4743)), 0, 2, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0399 : BasePool := (.node gPool8p41_pool41_part_0397
    gPool8p41_pool41_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0400 : BasePool := (.leaf ⟨((-2199, -6570, -7218),
    (-7470,
    5895, -3090), (6282, 4710, -6201)), 0, 3, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0401 : BasePool := (.leaf ⟨((-4089, -7830, -4698),
    (-2430,
    5895, -7710), (8802, -2010, -4311)), 0, 3, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0402 : BasePool := (.node gPool8p41_pool41_part_0400
    gPool8p41_pool41_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0403 : BasePool := (.node gPool8p41_pool41_part_0399
    gPool8p41_pool41_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0404 : BasePool := (.leaf ⟨((825, 8550, 5130), (1026,
    -5193,
    8490), (9918, -174, -1305)), 0, 4, 19,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0405 : BasePool := (.leaf ⟨((-9225, 3714, -1098), (150,
    3177, 9486), (3870, 8730, -2985)), 0, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0406 : BasePool := (.node gPool8p41_pool41_part_0404
    gPool8p41_pool41_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0407 : BasePool := (.leaf ⟨((-4455, -8814, -1602),
    (-2010,
    2727, -9414), (8730, -3870, -2985)), 0, 5, 16,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0408 : BasePool := (.leaf ⟨((-6615, 3078, 6846), (-6030,
    3255, -7290), (-4470, -8946, -297)), 0, 6, 7,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0409 : BasePool := (.node gPool8p41_pool41_part_0407
    gPool8p41_pool41_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0410 : BasePool := (.node gPool8p41_pool41_part_0406
    gPool8p41_pool41_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0411 : BasePool := (.node gPool8p41_pool41_part_0403
    gPool8p41_pool41_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0412 : BasePool := (.node gPool8p41_pool41_part_0396
    gPool8p41_pool41_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0413 : BasePool := (.leaf ⟨((-1165, -9820, 1520), (-7588,
    -109, -6520),
    (6416, -1912, -7435)), 1, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0414 : BasePool := (.leaf ⟨((1019, -508, -9940), (1100,
    -9925, 620), (-9892,
    -1156, -955)), 1, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0415 : BasePool := (.node gPool8p41_pool41_part_0413
    gPool8p41_pool41_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0416 : BasePool := (.leaf ⟨((-5771, -6728, -4640),
    (-6520,
    365, 7580),
    (-4928, 7396, -4595)), 1, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0417 : BasePool := (.leaf ⟨((-5365, 7280, 4280), (7888,
    2509, 5620), (3016,
    6388, -7085)), 1, 1, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0418 : BasePool := (.node gPool8p41_pool41_part_0416
    gPool8p41_pool41_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0419 : BasePool := (.node gPool8p41_pool41_part_0415
    gPool8p41_pool41_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0420 : BasePool := (.leaf ⟨((8813, -2716, -3880), (2716,
    9613,
    -560), (3880, -560, 9205)), 1, 1, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0421 : BasePool := (.leaf ⟨((9541, -812, -2900), (-2660,
    2245, -9380),
    (1412, 9716, 1925)), 1, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0422 : BasePool := (.node gPool8p41_pool41_part_0420
    gPool8p41_pool41_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0423 : BasePool := (.leaf ⟨((-5491, -7888, 2780), (3920,
    -5365,
    -7480), (7388, -3016, 6035)), 1, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0424 : BasePool := (.leaf ⟨((9611, -2152, 1760), (1880,
    365,
    -9820),
    (2048, 9764, 755)), 1, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0425 : BasePool := (.node gPool8p41_pool41_part_0423
    gPool8p41_pool41_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0426 : BasePool := (.node gPool8p41_pool41_part_0422
    gPool8p41_pool41_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0427 : BasePool := (.node gPool8p41_pool41_part_0419
    gPool8p41_pool41_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0428 : BasePool := (.leaf ⟨((-2821, 7172, 6380),
    (-9460, -3205, -580), (1628, -6196, 7685)), 1, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0429 : BasePool := (.leaf ⟨((6733, -3056, -6740), (944,
    -8683, 4880), (-7340, -3920, -5555)), 1, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0430 : BasePool := (.node gPool8p41_pool41_part_0428
    gPool8p41_pool41_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0431 : BasePool := (.leaf ⟨((-4091, -8588, 3100),
    (6500, -5125, -5620), (6412, -284, 7675)), 1, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0432 : BasePool := (.leaf ⟨((-4421, 8572, -2660),
    (-6700, -5125, -5380), (-5972, -596, 8005)), 1, 1, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0433 : BasePool := (.node gPool8p41_pool41_part_0431
    gPool8p41_pool41_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0434 : BasePool := (.node gPool8p41_pool41_part_0430
    gPool8p41_pool41_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0435 : BasePool := (.leaf ⟨((-5075,
    -8600, -620), (-7192, 4619, -5200), (4756, -2192, -8525)), 1, 1, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0436 : BasePool := (.leaf ⟨((5701,
    -4532, -6860), (6140, -3205, 7220), (-5468, -8324, 955)), 1, 1, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0437 : BasePool := (.node gPool8p41_pool41_part_0435
    gPool8p41_pool41_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0438 : BasePool := (.leaf ⟨((1547, -304, -9880), (-304,
    -9997, 260), (-9880, 260, -1555)), 1, 1, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0439 : BasePool := (.leaf ⟨((-7237, -580, 6884), (-6740,
    -1595, -7220), (1516, -9860, 763)), 1, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0440 : BasePool := (.node gPool8p41_pool41_part_0438
    gPool8p41_pool41_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0441 : BasePool := (.node gPool8p41_pool41_part_0437
    gPool8p41_pool41_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0442 : BasePool := (.node gPool8p41_pool41_part_0434
    gPool8p41_pool41_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0443 : BasePool := (.node gPool8p41_pool41_part_0427
    gPool8p41_pool41_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0444 : BasePool := (.node gPool8p41_pool41_part_0412
    gPool8p41_pool41_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0445 : BasePool := (.leaf ⟨((8683, -3920, -3056), (4880,
    5555, 6740), (-944, -7340,
    6733)), 1, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0446 : BasePool := (.leaf ⟨((-3451, -8260, -4468),
    (-8468,
    4795, -2324), (4060, 2980,
    -8645)), 1, 2, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0447 : BasePool := (.node gPool8p41_pool41_part_0445
    gPool8p41_pool41_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0448 : BasePool := (.leaf ⟨((4147, -6380, 6496), (-8980,
    -4045, 1760), (1504,
    -6560, -7403)), 1, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0449 : BasePool := (.leaf ⟨((1525, -4880, -8600), (8144,
    5555, -1708), (5608,
    -6740, 4819)), 1, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0450 : BasePool := (.node gPool8p41_pool41_part_0448
    gPool8p41_pool41_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0451 : BasePool := (.node gPool8p41_pool41_part_0447
    gPool8p41_pool41_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0452 : BasePool := (.leaf ⟨((-6989, 7120, 748), (-3248,
    -4085,
    8536), (6380, 5720, 5165)), 1, 2, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0453 : BasePool := (.leaf ⟨((-2939, -3620, -8852), (7052,
    5435,
    -4564), (6460, -7580, 955)), 1, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0454 : BasePool := (.node gPool8p41_pool41_part_0452
    gPool8p41_pool41_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0455 : BasePool := (.leaf ⟨((-4909, 7700, 4088), (812,
    5075,
    -8584), (-8680, -3880, -3115)), 1, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0456 : BasePool := (.leaf ⟨((1267, -6080, -7844), (8480,
    -3445,
    4040), (-5156, -7160, 4717)), 1, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0457 : BasePool := (.node gPool8p41_pool41_part_0455
    gPool8p41_pool41_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0458 : BasePool := (.node gPool8p41_pool41_part_0454
    gPool8p41_pool41_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0459 : BasePool := (.node gPool8p41_pool41_part_0451
    gPool8p41_pool41_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0460 : BasePool := (.leaf ⟨((8819, -3940,
    -2608), (4708, 7795, 4144), (400, -4880, 8725)), 1, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0461 : BasePool := (.leaf ⟨((1163, 9920, 584),
    (8800, -755, -4700), (-4616, 1060, -8813)), 1, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0462 : BasePool := (.node gPool8p41_pool41_part_0460
    gPool8p41_pool41_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0463 : BasePool := (.leaf ⟨((-8819, 400,
    4708), (2608, 8725, 4144), (-3940, 4880, -7795)), 1, 2, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0464 : BasePool := (.leaf ⟨((4045, -3980,
    -8240), (9076, 595, 4168), (-1168, -9160, 3851)), 1, 2, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0465 : BasePool := (.node gPool8p41_pool41_part_0463
    gPool8p41_pool41_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0466 : BasePool := (.node gPool8p41_pool41_part_0462
    gPool8p41_pool41_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0467 : BasePool := (.leaf ⟨((8389, -3452, -4220), (-4820,
    -8315, -2780), (-2548, 4364, -8635)), 1, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0468 : BasePool := (.leaf ⟨((-1067, -9944, 280), (3256,
    -83,
    9460), (-9400, 1100, 3245)), 1, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0469 : BasePool := (.node gPool8p41_pool41_part_0467
    gPool8p41_pool41_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0470 : BasePool := (.leaf ⟨((4595, 4640, 7580), (4928,
    5771,
    -6520), (-7396, 6728, 365)), 1, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0471 : BasePool := (.leaf ⟨((-9589,
    2552, 1280), (200, 5075, -8620), (-2848, -8236, -4915)), 1, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0472 : BasePool := (.node gPool8p41_pool41_part_0470
    gPool8p41_pool41_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0473 : BasePool := (.node gPool8p41_pool41_part_0469
    gPool8p41_pool41_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0474 : BasePool := (.node gPool8p41_pool41_part_0466
    gPool8p41_pool41_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0475 : BasePool := (.node gPool8p41_pool41_part_0459
    gPool8p41_pool41_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0476 : BasePool := (.leaf ⟨((5837, -8116, -400), (4684,
    3763, -8000), (6640, 4480, 5995)), 1, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0477 : BasePool := (.leaf ⟨((-5933, -7256, -3500), (8056,
    -5333, -2600), (20, -4360, 9005)), 1, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0478 : BasePool := (.node gPool8p41_pool41_part_0476
    gPool8p41_pool41_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0479 : BasePool := (.leaf ⟨((-7181, 2608, 6460), (-6640,
    245, -7480), (-2108, -9656, 1555)), 1, 4, 14,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0480 : BasePool := (.leaf ⟨((2387, 8984, -3700), (2216,
    -4213, -8800), (-9460, 1280, -2995)), 1, 4, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0481 : BasePool := (.node gPool8p41_pool41_part_0479
    gPool8p41_pool41_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0482 : BasePool := (.node gPool8p41_pool41_part_0478
    gPool8p41_pool41_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0483 : BasePool := (.leaf ⟨((-5381, 1708, 8260), (-6020,
    6085, -5180), (-5908, -7756,
    -2245)), 1, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0484 : BasePool := (.leaf ⟨((2245, -2660, -9380), (-812,
    9541, -2900), (9716, 1412,
    1925)), 1, 4, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0485 : BasePool := (.node gPool8p41_pool41_part_0483
    gPool8p41_pool41_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0486 : BasePool := (.leaf ⟨((-5933, 8044, -440), (7444,
    5683, 3520), (3080, 1760,
    -9355)), 1, 4, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0487 : BasePool := (.leaf ⟨((-2555, -6860, 6820), (-7292,
    -3269, -6020), (6356, -6508,
    -4165)), 1, 4, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0488 : BasePool := (.node gPool8p41_pool41_part_0486
    gPool8p41_pool41_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0489 : BasePool := (.node gPool8p41_pool41_part_0485
    gPool8p41_pool41_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0490 : BasePool := (.node gPool8p41_pool41_part_0482
    gPool8p41_pool41_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0491 : BasePool := (.leaf ⟨((-3115, -6328, -7096),
    (-3880,
    -5971,
    7028), (-8680, 4940, -595)), 1, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0492 : BasePool := (.leaf ⟨((-3725, -9248, -836), (4000,
    -2411, 8848),
    (-8380, 2960, 4595)), 1, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0493 : BasePool := (.node gPool8p41_pool41_part_0491
    gPool8p41_pool41_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0494 : BasePool := (.leaf ⟨((6125, -6724, -4168), (-5380,
    -7405,
    4040), (-5800, -232, -8149)), 1, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0495 : BasePool := (.leaf ⟨((-4595, 3280, 8260), (-2960,
    8203,
    -4904), (-8380, -4696, -2797)), 1, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0496 : BasePool := (.node gPool8p41_pool41_part_0494
    gPool8p41_pool41_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0497 : BasePool := (.node gPool8p41_pool41_part_0493
    gPool8p41_pool41_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0498 : BasePool := (.leaf ⟨((1165, 3676, 9232),
    (-9380, 3475, -200), (-3280, -8632, 3851)), 1, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0499 : BasePool := (.leaf ⟨((-9365, 2992, -1856),
    (3280, 9331, -1508), (1280, -2020, -9715)), 1, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0500 : BasePool := (.node gPool8p41_pool41_part_0498
    gPool8p41_pool41_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0501 : BasePool := (.leaf ⟨((2995, 8404, 4528),
    (-4820, -2765, 8320), (8240, -4672, 3221)), 1, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0502 : BasePool := (.leaf ⟨((-5435, 3892, 7444), (580,
    9019, -4292), (-8380, -1900, -5125)), 1, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0503 : BasePool := (.node gPool8p41_pool41_part_0501
    gPool8p41_pool41_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0504 : BasePool := (.node gPool8p41_pool41_part_0500
    gPool8p41_pool41_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0505 : BasePool := (.node gPool8p41_pool41_part_0497
    gPool8p41_pool41_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0506 : BasePool := (.node gPool8p41_pool41_part_0490
    gPool8p41_pool41_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0507 : BasePool := (.node gPool8p41_pool41_part_0475
    gPool8p41_pool41_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0508 : BasePool := (.node gPool8p41_pool41_part_0444
    gPool8p41_pool41_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0509 : BasePool := (.node gPool8p41_pool41_part_0381
    gPool8p41_pool41_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p41_pool41_part_0510 : BasePool := (.node gPool8p41_pool41_part_0254
    gPool8p41_pool41_part_0509)

/-- Generated certificate root. -/
noncomputable def pool41 : BasePool := gPool8p41_pool41_part_0510

theorem pool41_ok : poolValid 23 29 dirs23 dirs29 pool41 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
