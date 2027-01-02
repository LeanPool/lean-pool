/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p19 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool19` for the quad geo pool8p19 case. -/
noncomputable abbrev gPool8p19_pool19Part0000 : BasePool := (.leaf ⟨((-5051, 5732, -6460), (8620,
    2885, -4180), (-532, -7676, -6395)), 4, 1, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0001 : BasePool := (.leaf ⟨((-9331, -1508, 3280), (2020,
    -9715, 1280), (2992, 1856, 9365)), 4, 1, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0002 : BasePool := (.node gPool8p19_pool19Part0000
    gPool8p19_pool19Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0003 : BasePool := (.leaf ⟨((-6853, -1004, -7220),
    (7004, -3653, -6140), (-2020, -9260, 3205)), 4, 1, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0004 : BasePool := (.leaf ⟨((8315, 4420, -3380),
    (-52, 6139, 7900), (5564, -6548, 5125)), 4, 1, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0005 : BasePool := (.node gPool8p19_pool19Part0003
    gPool8p19_pool19Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0006 : BasePool := (.node gPool8p19_pool19Part0002
    gPool8p19_pool19Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0007 : BasePool := (.leaf ⟨((-6989, 2048,
    6860), (4640, -6005, 6520), (5452, 7736, 3245)), 4, 1, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0008 : BasePool := (.leaf ⟨((7547, 6196, -2180),
    (-6404, 6203, -4540), (-1460, 4820, 8645)), 4, 1, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0009 : BasePool := (.node gPool8p19_pool19Part0007
    gPool8p19_pool19Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0010 : BasePool := (.leaf ⟨((-5365, 7480,
    -3920), (6728, 979, -7340), (-5104, -6572, -5555)), 4, 1, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0011 : BasePool := (.leaf ⟨((-9995, 80, 440),
    (304, 8435, 5372), (-328, 5380, -8429)), 4, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0012 : BasePool := (.node gPool8p19_pool19Part0010
    gPool8p19_pool19Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0013 : BasePool := (.node gPool8p19_pool19Part0009
    gPool8p19_pool19Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0014 : BasePool := (.node gPool8p19_pool19Part0006
    gPool8p19_pool19Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0015 : BasePool := (.leaf ⟨((-4987,
    7300, 4684), (-8180, -5755, 260), (2884, -3700, 8837)), 4, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0016 : BasePool := (.leaf ⟨((-3781, 9220,
    892), (-8492, -3835, 3644), (3700, 620, 9275)), 4, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0017 : BasePool := (.node gPool8p19_pool19Part0015
    gPool8p19_pool19Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0018 : BasePool := (.leaf ⟨((8747, -4280,
    2296), (-1240, 2605, 9580), (-4696, -8660, 1747)), 4, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0019 : BasePool := (.leaf ⟨((-6835, -620,
    -7280), (-3436, -8525, 3952), (-6448, 5200, 5611)), 4, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0020 : BasePool := (.node gPool8p19_pool19Part0018
    gPool8p19_pool19Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0021 : BasePool := (.node gPool8p19_pool19Part0017
    gPool8p19_pool19Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0022 : BasePool := (.leaf ⟨((1285, -1420, -9820), (-8764,
    -4805, -452), (-4652, 8660, -1861)), 4, 2, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0023 : BasePool := (.leaf ⟨((595, 8780, 4760), (-9716,
    -595,
    2312), (2312, -4760, 8491)), 4, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0024 : BasePool := (.node gPool8p19_pool19Part0022
    gPool8p19_pool19Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0025 : BasePool := (.leaf ⟨((-3973, 4060, 8236), (-5900,
    -8005, 1100), (7036, -4420, 5573)), 4, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0026 : BasePool := (.leaf ⟨((-8627, -4180, 2864), (3500,
    -9005, -2600), (3664, -1240, 9227)), 4, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0027 : BasePool := (.node gPool8p19_pool19Part0025
    gPool8p19_pool19Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0028 : BasePool := (.node gPool8p19_pool19Part0024
    gPool8p19_pool19Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0029 : BasePool := (.node gPool8p19_pool19Part0021
    gPool8p19_pool19Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0030 : BasePool := (.node gPool8p19_pool19Part0014
    gPool8p19_pool19Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0031 : BasePool := (.leaf ⟨((-3541, 7720, -5288), (-6712,
    -6035, -4316), (-6520, 2020,
    7315)), 4, 2, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0032 : BasePool := (.leaf ⟨((-9355, 3520, -440), (2464,
    5555, -7948), (-2552, -7540,
    -6061)), 4, 2, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0033 : BasePool := (.node gPool8p19_pool19Part0031
    gPool8p19_pool19Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0034 : BasePool := (.leaf ⟨((3307, -8800, -3424), (-9440,
    -2995, -1420), (224,
    3700, -9293)), 4, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0035 : BasePool := (.leaf ⟨((3245, -3380, -8840), (-5044,
    -8525, 1408), (-8008,
    4000, -4469)), 4, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0036 : BasePool := (.node gPool8p19_pool19Part0034
    gPool8p19_pool19Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0037 : BasePool := (.node gPool8p19_pool19Part0033
    gPool8p19_pool19Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0038 : BasePool := (.leaf ⟨((8627, -3980, 3136), (-1420,
    4045,
    9040), (-4864, -8240, 2923)), 4, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0039 : BasePool := (.leaf ⟨((6971, -3980, -5972), (7172,
    4165,
    5596), (260, -8180, 5755)), 4, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0040 : BasePool := (.node gPool8p19_pool19Part0038
    gPool8p19_pool19Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0041 : BasePool := (.leaf ⟨((-9101, 1520, -3868), (-3632,
    -7435, 5624), (-2020, 6520, 7315)), 4, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0042 : BasePool := (.leaf ⟨((-8525, 3380, -4000), (-5044,
    -3245, 8008), (1408, 8840, 4469)), 4, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0043 : BasePool := (.node gPool8p19_pool19Part0041
    gPool8p19_pool19Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0044 : BasePool := (.node gPool8p19_pool19Part0040
    gPool8p19_pool19Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0045 : BasePool := (.node gPool8p19_pool19Part0037
    gPool8p19_pool19Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0046 : BasePool := (.leaf ⟨((2171,
    -1940, -9572), (-2428, -9605, 1396), (-9460, 2020, -2555)), 4, 2, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0047 : BasePool := (.leaf ⟨((6355,
    6380, -4360), (7724, -5075, 3832), (232, -5800, -8149)), 4, 2, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0048 : BasePool := (.node gPool8p19_pool19Part0046
    gPool8p19_pool19Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0049 : BasePool := (.leaf ⟨((-3731, -2980, 8792), (3292,
    8435, 4256), (-8680, 4480, -2165)), 4, 2, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0050 : BasePool := (.leaf ⟨((-7405, 5380, -4040), (6724,
    6125, -4168), (232, -5800, -8149)), 4, 2, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0051 : BasePool := (.node gPool8p19_pool19Part0049
    gPool8p19_pool19Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0052 : BasePool := (.node gPool8p19_pool19Part0048
    gPool8p19_pool19Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0053 : BasePool := (.leaf ⟨((-5075, -3880, 7700), (-1624,
    9205, 3568), (-8468, 560, -5299)), 4, 2, 22,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0054 : BasePool := (.leaf ⟨((-8635, -4220, -2780), (3476,
    -965, -9332), (3668, -9020, 2299)), 4, 2, 23,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0055 : BasePool := (.node gPool8p19_pool19Part0053
    gPool8p19_pool19Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0056 : BasePool := (.leaf ⟨((-5365, 7480, -3920), (3016,
    6035, 7388), (7888, 2780, -5491)), 4, 2,
    24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0057 : BasePool := (.leaf ⟨((8459, 4360, 3088), (-4088,
    9005, -1516), (-3440, 20, 9395)), 4, 3, 5,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0058 : BasePool := (.node gPool8p19_pool19Part0056
    gPool8p19_pool19Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0059 : BasePool := (.node gPool8p19_pool19Part0055
    gPool8p19_pool19Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0060 : BasePool := (.node gPool8p19_pool19Part0052
    gPool8p19_pool19Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0061 : BasePool := (.node gPool8p19_pool19Part0045
    gPool8p19_pool19Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0062 : BasePool := (.node gPool8p19_pool19Part0030
    gPool8p19_pool19Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0063 : BasePool := (.leaf ⟨((-8389, -20, 5452), (5348,
    1915,
    8236),
    (-1060, 9820, -1595)), 4, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0064 : BasePool := (.leaf ⟨((4469, -8840, 1408), (8008,
    3245, -5044), (4000,
    3380, 8525)), 4, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0065 : BasePool := (.node gPool8p19_pool19Part0063
    gPool8p19_pool19Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0066 : BasePool := (.leaf ⟨((6293, -3440, 6976), (-2320,
    -9395, -2540),
    (7424, -20, -6707)), 4, 3, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0067 : BasePool := (.leaf ⟨((7435, -2320, -6280), (-4304,
    -8845, -1828),
    (-5128, 4060, -7571)), 4, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0068 : BasePool := (.node gPool8p19_pool19Part0066
    gPool8p19_pool19Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0069 : BasePool := (.node gPool8p19_pool19Part0065
    gPool8p19_pool19Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0070 : BasePool := (.leaf ⟨((9589, -760, -2752), (-2248,
    -7955, -5636), (-1760, 6020, -7795)), 4, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0071 : BasePool := (.leaf ⟨((7661, 1540, -6248), (2948,
    7795, 5536), (5720, -6080, 5515)), 4, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0072 : BasePool := (.node gPool8p19_pool19Part0070
    gPool8p19_pool19Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0073 : BasePool := (.leaf ⟨((-5771, 4640, 6728), (4928,
    -4595, 7396), (6520, 7580, 365)), 4, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0074 : BasePool := (.leaf ⟨((3445, -2080, -9160), (1856,
    9715,
    -1508), (9208, -1180, 3731)), 4, 3, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0075 : BasePool := (.node gPool8p19_pool19Part0073
    gPool8p19_pool19Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0076 : BasePool := (.node gPool8p19_pool19Part0072
    gPool8p19_pool19Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0077 : BasePool := (.node gPool8p19_pool19Part0069
    gPool8p19_pool19Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0078 : BasePool := (.leaf ⟨((9365, -1280,
    3280), (1856, 9715, -1508), (-2992, 2020, 9331)), 4, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0079 : BasePool := (.leaf ⟨((-8149, 5800, 232),
    (-3832, -5075, -7724), (-4360, -6380, 6355)), 4, 3, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0080 : BasePool := (.node gPool8p19_pool19Part0078
    gPool8p19_pool19Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0081 : BasePool := (.leaf ⟨((-6707, 6560,
    3476), (4960, 7445, -4480), (-5524, -1280, -8243)), 4, 3, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0082 : BasePool := (.leaf ⟨((9395, 2080,
    2740), (-3424, 4885, 8032), (332, -8480, 5299)), 4, 3, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0083 : BasePool := (.node gPool8p19_pool19Part0081
    gPool8p19_pool19Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0084 : BasePool := (.node gPool8p19_pool19Part0080
    gPool8p19_pool19Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0085 : BasePool := (.leaf ⟨((1555,
    -3016, -9412), (9880, 725, 1400), (260, -9512, 3091)), 4, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0086 : BasePool := (.leaf ⟨((9395, 2740,
    2080), (3380, -6227, -7064), (-640, 7336, -6773)), 4, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0087 : BasePool := (.node gPool8p19_pool19Part0085
    gPool8p19_pool19Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0088 : BasePool := (.leaf ⟨((-9275, 3332,
    1724), (2900, 3451, 8932), (2380, 8780, -4165)), 4, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0089 : BasePool := (.leaf ⟨((7795, 6140, 1280),
    (1540, -3853, 9104), (6080, -6896, -3947)), 4, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0090 : BasePool := (.node gPool8p19_pool19Part0088
    gPool8p19_pool19Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0091 : BasePool := (.node gPool8p19_pool19Part0087
    gPool8p19_pool19Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0092 : BasePool := (.node gPool8p19_pool19Part0084
    gPool8p19_pool19Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0093 : BasePool := (.node gPool8p19_pool19Part0077
    gPool8p19_pool19Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0094 : BasePool := (.leaf ⟨((595, 9716, 2312), (-8780,
    -595,
    4760), (4760, -2312, 8491)), 4, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0095 : BasePool := (.leaf ⟨((-9595, -812, 2716), (1540,
    -9541, 2588), (2380, 2900, 9275)), 4, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0096 : BasePool := (.node gPool8p19_pool19Part0094
    gPool8p19_pool19Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0097 : BasePool := (.leaf ⟨((9605, 2428, 1396), (1940,
    -2171, -9572), (-2020, 9460, -2555)), 4, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0098 : BasePool := (.leaf ⟨((8555, 5104, 928), (4880,
    -8525,
    1900), (1760, -1172, -9779)), 4, 6, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0099 : BasePool := (.node gPool8p19_pool19Part0097
    gPool8p19_pool19Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0100 : BasePool := (.node gPool8p19_pool19Part0096
    gPool8p19_pool19Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0101 : BasePool := (.leaf ⟨((3245, 3592, -8756), (4760,
    7381, 4792), (8180, -5720, 685)), 4, 6, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0102 : BasePool := (.leaf ⟨((9605, -1940, 2020), (-2020,
    -9797, 196), (1940, -596, -9797)), 4, 6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0103 : BasePool := (.node gPool8p19_pool19Part0101
    gPool8p19_pool19Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0104 : BasePool := (.leaf ⟨((9715, -928, 2204), (-2080,
    -7829, 5872), (1180, -6160, -7795)), 4, 6, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0105 : BasePool := (.leaf ⟨((8555, 4192, -3056), (4640,
    -8819, 892), (-2320, -2180, -9485)), 4, 6, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0106 : BasePool := (.node gPool8p19_pool19Part0104
    gPool8p19_pool19Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0107 : BasePool := (.node gPool8p19_pool19Part0103
    gPool8p19_pool19Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0108 : BasePool := (.node gPool8p19_pool19Part0100
    gPool8p19_pool19Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0109 : BasePool := (.leaf ⟨((-8645, -3364, -3748),
    (-4820,
    7685, 4220), (1460, 5452,
    -8261)), 4, 6, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0110 : BasePool := (.leaf ⟨((-2555, 8468, 4676), (4060,
    -3451, 8468), (8780, 4060,
    -2555)), 4, 6, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0111 : BasePool := (.node gPool8p19_pool19Part0109
    gPool8p19_pool19Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0112 : BasePool := (.leaf ⟨((-5075, 4664, -7252), (-8120,
    245, 5840), (2900, 8848,
    3661)), 4, 6, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0113 : BasePool := (.leaf ⟨((7245, 0, -6900), (0, -10005,
    0), (-6900, 0, -7245)), 0, 0, 0,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0114 : BasePool := (.node gPool8p19_pool19Part0112
    gPool8p19_pool19Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0115 : BasePool := (.node gPool8p19_pool19Part0111
    gPool8p19_pool19Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0116 : BasePool := (.leaf ⟨((1035, 5520, 8280), (5520,
    -7245, 4140), (8280, 4140, -3795)), 0,
    0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0117 : BasePool := (.leaf ⟨((-7685, 580, -6380), (6380,
    1595, -7540), (580, -9860, -1595)), 1, 0, 20,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0118 : BasePool := (.node gPool8p19_pool19Part0116
    gPool8p19_pool19Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0119 : BasePool := (.leaf ⟨((8555, -2320, -4640), (2320,
    9715, -580), (4640, -580, 8845)), 2, 0, 7,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0120 : BasePool := (.leaf ⟨((-5075, -8120, 2900), (5800,
    -725, 8120), (-6380, 5800, 5075)), 2, 0, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0121 : BasePool := (.node gPool8p19_pool19Part0119
    gPool8p19_pool19Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0122 : BasePool := (.node gPool8p19_pool19Part0118
    gPool8p19_pool19Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0123 : BasePool := (.node gPool8p19_pool19Part0115
    gPool8p19_pool19Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0124 : BasePool := (.node gPool8p19_pool19Part0108
    gPool8p19_pool19Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0125 : BasePool := (.node gPool8p19_pool19Part0093
    gPool8p19_pool19Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0126 : BasePool := (.node gPool8p19_pool19Part0062
    gPool8p19_pool19Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0127 : BasePool := (.leaf ⟨((-7685, -6380, -580), (580,
    -1595, 9860), (-6380, 7540, 1595)), 2, 0, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0128 : BasePool := (.leaf ⟨((8555, -4640, 2320), (4640,
    8845,
    580), (-2320, 580, 9715)), 4, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0129 : BasePool := (.node gPool8p19_pool19Part0127
    gPool8p19_pool19Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0130 : BasePool := (.leaf ⟨((8855, -4370, -1610), (3910,
    8855,
    -2530), (2530, 1610, 9545)), 4, 0, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0131 : BasePool := (.leaf ⟨((9545, 2530, 1610), (-1610,
    8855, -4370),
    (-2530, 3910, 8855)), 3, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0132 : BasePool := (.node gPool8p19_pool19Part0130
    gPool8p19_pool19Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0133 : BasePool := (.node gPool8p19_pool19Part0129
    gPool8p19_pool19Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0134 : BasePool := (.leaf ⟨((8855, -4370, 1610), (3910,
    8855,
    2530), (-2530, -1610, 9545)), 3, 0, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0135 : BasePool := (.leaf ⟨((8855, -2530, 3910), (1610,
    9545, 2530),
    (-4370, -1610, 8855)), 2, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0136 : BasePool := (.node gPool8p19_pool19Part0134
    gPool8p19_pool19Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0137 : BasePool := (.leaf ⟨((1495, 8050, 5750), (-5750,
    -4025, 7130),
    (8050, -4370, 4025)), 2, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0138 : BasePool := (.leaf ⟨((-8439, 4698, -2610), (-4698,
    -4089, 7830),
    (2610, 7830, 5655)), 0, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0139 : BasePool := (.node gPool8p19_pool19Part0137
    gPool8p19_pool19Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0140 : BasePool := (.node gPool8p19_pool19Part0136
    gPool8p19_pool19Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0141 : BasePool := (.node gPool8p19_pool19Part0133
    gPool8p19_pool19Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0142 : BasePool := (.leaf ⟨((5481, -5742, 6090),
    (-2958, 5481, 7830), (-7830, -6090, 1305)), 0, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0143 : BasePool := (.leaf ⟨((-6003, -5520, 5796), (0,
    7245, 6900), (-8004, 4140, -4347)), 0, 2, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0144 : BasePool := (.node gPool8p19_pool19Part0142
    gPool8p19_pool19Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0145 : BasePool := (.leaf ⟨((3795, 1656, 9108), (-8280,
    -3795, 4140), (4140, -9108, -69)), 0, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0146 : BasePool := (.leaf ⟨((-7245, 4140, 5520), (-6900,
    -4347,
    -5796), (0, -8004, 6003)), 0, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0147 : BasePool := (.node gPool8p19_pool19Part0145
    gPool8p19_pool19Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0148 : BasePool := (.node gPool8p19_pool19Part0144
    gPool8p19_pool19Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0149 : BasePool := (.leaf ⟨((4347, -5796, 6900), (8004,
    6003, 0), (-4140, 5520, 7245)), 0, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0150 : BasePool := (.leaf ⟨((-6003, -5796, -5520), (8004,
    -4347,
    -4140), (0, -6900, 7245)), 0, 4, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0151 : BasePool := (.node gPool8p19_pool19Part0149
    gPool8p19_pool19Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0152 : BasePool := (.leaf ⟨((-2871, -9570, -522), (-2610,
    1305,
    -9570), (9222, -2610, -2871)), 0, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0153 : BasePool := (.leaf ⟨((1305, 6090, 7830), (7830,
    -5481, 2958),
    (6090, 5742, -5481)), 0, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0154 : BasePool := (.node gPool8p19_pool19Part0152
    gPool8p19_pool19Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0155 : BasePool := (.node gPool8p19_pool19Part0151
    gPool8p19_pool19Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0156 : BasePool := (.node gPool8p19_pool19Part0148
    gPool8p19_pool19Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0157 : BasePool := (.node gPool8p19_pool19Part0141
    gPool8p19_pool19Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0158 : BasePool := (.leaf ⟨((-3795, 4140,
    -8280), (-9108, -69, 4140), (1656, 9108, 3795)), 0, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0159 : BasePool := (.leaf ⟨((7245, -1932, 6624),
    (-4140, -8901, 1932), (5520, -4140, -7245)), 0, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0160 : BasePool := (.node gPool8p19_pool19Part0158
    gPool8p19_pool19Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0161 : BasePool := (.leaf ⟨((-1035, -552,
    -9936), (8280, -5589, -552), (-5520, -8280, 1035)), 0, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0162 : BasePool := (.leaf ⟨((-8763, -2484,
    4140), (-2484, -5037, -8280), (4140, -8280, 3795)), 0, 1, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0163 : BasePool := (.node gPool8p19_pool19Part0161
    gPool8p19_pool19Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0164 : BasePool := (.node gPool8p19_pool19Part0160
    gPool8p19_pool19Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0165 : BasePool := (.leaf ⟨((6873, -2610, 6786), (6786,
    5655, -4698), (-2610, 7830, 5655)), 0, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0166 : BasePool := (.leaf ⟨((-5075, -6380, 5800), (8236,
    -1595, 5452), (-2552, 7540, 6061)), 1, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0167 : BasePool := (.node gPool8p19_pool19Part0165
    gPool8p19_pool19Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0168 : BasePool := (.leaf ⟨((-9541, 2900, 812), (-812,
    -5075, 8584), (2900, 8120, 5075)), 1, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0169 : BasePool := (.leaf ⟨((6293, -2320, 7424), (2320,
    -8555, -4640), (7424, 4640, -4843)), 1, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0170 : BasePool := (.node gPool8p19_pool19Part0168
    gPool8p19_pool19Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0171 : BasePool := (.node gPool8p19_pool19Part0167
    gPool8p19_pool19Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0172 : BasePool := (.node gPool8p19_pool19Part0164
    gPool8p19_pool19Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0173 : BasePool := (.leaf ⟨((-1595, -9860, 580), (-580,
    -493, -9976), (9860, -1624, -493)), 1, 6,
    5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0174 : BasePool := (.leaf ⟨((-8555, -4640, 2320), (4640,
    -4843, 7424), (-2320, 7424, 6293)), 1, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0175 : BasePool := (.node gPool8p19_pool19Part0173
    gPool8p19_pool19Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0176 : BasePool := (.leaf ⟨((-5075, -8468, 1624), (2900,
    -3451, -8932), (8120, -4060, 4205)), 1, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0177 : BasePool := (.leaf ⟨((-8845, 4640, -580), (3248,
    6989, 6380), (3364, 5452, -7685)), 1, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0178 : BasePool := (.node gPool8p19_pool19Part0176
    gPool8p19_pool19Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0179 : BasePool := (.node gPool8p19_pool19Part0175
    gPool8p19_pool19Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0180 : BasePool := (.leaf ⟨((-5075, 5800, -6380), (7192,
    6931, 580), (4756, -4292, -7685)), 1, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0181 : BasePool := (.leaf ⟨((3973, 8236, 4060), (9164,
    -3277, -2320), (-580, 4640, -8845)), 1, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0182 : BasePool := (.node gPool8p19_pool19Part0180
    gPool8p19_pool19Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0183 : BasePool := (.leaf ⟨((-5075, -8584, 812), (-8120,
    5075, 2900), (-2900, 812, -9541)), 4, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0184 : BasePool := (.leaf ⟨((-8555, 928, 5104), (4640,
    5771,
    6728), (-2320, 8120, -5365)), 1, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0185 : BasePool := (.node gPool8p19_pool19Part0183
    gPool8p19_pool19Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0186 : BasePool := (.node gPool8p19_pool19Part0182
    gPool8p19_pool19Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0187 : BasePool := (.node gPool8p19_pool19Part0179
    gPool8p19_pool19Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0188 : BasePool := (.node gPool8p19_pool19Part0172
    gPool8p19_pool19Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0189 : BasePool := (.node gPool8p19_pool19Part0157
    gPool8p19_pool19Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0190 : BasePool := (.leaf ⟨((-5075, 1624, -8468), (8120,
    4205, -4060), (2900, -8932,
    -3451)), 1, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0191 : BasePool := (.leaf ⟨((3973, 580, 9164), (4060,
    8845,
    -2320), (-8236, 4640, 3277)),
    2, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0192 : BasePool := (.node gPool8p19_pool19Part0190
    gPool8p19_pool19Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0193 : BasePool := (.leaf ⟨((-1421, -9860, -928), (-9628,
    1595, -2204), (2320, 580, -9715)),
    2, 2, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0194 : BasePool := (.leaf ⟨((7685, -4756, -4292), (-6380,
    -5075, -5800), (580, 7192, -6931)), 2, 6,
    3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0195 : BasePool := (.node gPool8p19_pool19Part0193
    gPool8p19_pool19Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0196 : BasePool := (.node gPool8p19_pool19Part0192
    gPool8p19_pool19Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0197 : BasePool := (.leaf ⟨((725, -232, 9976), (5800,
    8149,
    -232), (-8120, 5800, 725)), 2,
    6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0198 : BasePool := (.leaf ⟨((-5365, -8120, -2320), (3016,
    725, -9512), (7888, -5800, 2059)), 3, 2, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0199 : BasePool := (.node gPool8p19_pool19Part0197
    gPool8p19_pool19Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0200 : BasePool := (.leaf ⟨((-6931, 4292, 5800), (-580,
    7685, -6380), (-7192, -4756, -5075)), 2, 1,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0201 : BasePool := (.leaf ⟨((-9541, 812, -2900), (-2900,
    -5075, 8120), (-812, 8584, 5075)), 2, 1, 16,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0202 : BasePool := (.node gPool8p19_pool19Part0200
    gPool8p19_pool19Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0203 : BasePool := (.node gPool8p19_pool19Part0199
    gPool8p19_pool19Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0204 : BasePool := (.node gPool8p19_pool19Part0196
    gPool8p19_pool19Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0205 : BasePool := (.leaf ⟨((6061, 5452, -5800), (7540,
    -1595, 6380), (2552, -8236,
    -5075)), 2, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0206 : BasePool := (.leaf ⟨((-5075, 2900, -8120), (-812,
    -9541, -2900), (-8584, -812,
    5075)), 3, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0207 : BasePool := (.node gPool8p19_pool19Part0205
    gPool8p19_pool19Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0208 : BasePool := (.leaf ⟨((5771, -6728, 4640), (8120,
    5365, -2320), (-928, 5104,
    8555)), 3, 4, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0209 : BasePool := (.leaf ⟨((4455, -2010, 8730), (-6570,
    5895, 4710), (-6090, -7830,
    1305)), 0, 0, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0210 : BasePool := (.node gPool8p19_pool19Part0208
    gPool8p19_pool19Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0211 : BasePool := (.node gPool8p19_pool19Part0207
    gPool8p19_pool19Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0212 : BasePool := (.leaf ⟨((-8855, 1334, 4462), (-3910,
    -7337, -5566),
    (2530, -6670, 7015)), 3, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0213 : BasePool := (.leaf ⟨((7015, -1978, -6854), (230,
    -9545, 2990), (-7130,
    -2254, -6647)), 3, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0214 : BasePool := (.node gPool8p19_pool19Part0212
    gPool8p19_pool19Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0215 : BasePool := (.leaf ⟨((-9715, 1508, -1856), (-580,
    -9019, -4292),
    (-2320, -4060, 8845)), 2, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0216 : BasePool := (.leaf ⟨((-1595, -9860, -580), (-580,
    -493, 9976),
    (-9860, 1624, -493)), 2, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0217 : BasePool := (.node gPool8p19_pool19Part0215
    gPool8p19_pool19Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0218 : BasePool := (.node gPool8p19_pool19Part0214
    gPool8p19_pool19Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0219 : BasePool := (.node gPool8p19_pool19Part0211
    gPool8p19_pool19Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0220 : BasePool := (.node gPool8p19_pool19Part0204
    gPool8p19_pool19Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0221 : BasePool := (.leaf ⟨((-9495, 1470,
    -2790), (-2610, 1305, 9570), (1770, 9810, -855)), 0, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0222 : BasePool := (.leaf ⟨((855, -9570, -2790),
    (-9810, -1305, 1470), (-1770, 2610, -9495)), 0, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0223 : BasePool := (.node gPool8p19_pool19Part0221
    gPool8p19_pool19Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0224 : BasePool := (.leaf ⟨((-8505, 5250,
    450), (-450, -1575, 9870), (5250, 8370, 1575)), 0, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0225 : BasePool := (.leaf ⟨((9545, -230, -2990),
    (1978, -7015, 6854), (-2254, -7130, -6647)), 4, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0226 : BasePool := (.node gPool8p19_pool19Part0224
    gPool8p19_pool19Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0227 : BasePool := (.node gPool8p19_pool19Part0223
    gPool8p19_pool19Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0228 : BasePool := (.leaf ⟨((-5895,
    -7830, -2010), (4710, -1305, -8730), (6570, -6090, 4455)), 0, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0229 : BasePool := (.leaf ⟨((-3465,
    -6930, -6330), (1470, -7065, 6930), (-9270, 1470, 3465)), 0, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0230 : BasePool := (.node gPool8p19_pool19Part0228
    gPool8p19_pool19Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0231 : BasePool := (.leaf ⟨((7305, 2430, -6390), (-1890,
    9705, 1530), (6570, 90, 7545)), 0, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0232 : BasePool := (.leaf ⟨((9545,
    -2990, 230), (-2254, -6647, 7130), (-1978, -6854, -7015)), 3, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0233 : BasePool := (.node gPool8p19_pool19Part0231
    gPool8p19_pool19Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0234 : BasePool := (.node gPool8p19_pool19Part0230
    gPool8p19_pool19Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0235 : BasePool := (.node gPool8p19_pool19Part0227
    gPool8p19_pool19Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0236 : BasePool := (.leaf ⟨((-8119, 5842, -230), (1058,
    1081, -9890), (-5750, -8050, -1495)), 4, 4, 0,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0237 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-5474,
    -4393, 7130), (-7682, 6026, -2185)), 4, 4, 0,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0238 : BasePool := (.node gPool8p19_pool19Part0236
    gPool8p19_pool19Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0239 : BasePool := (.leaf ⟨((-8555, -5104, 928), (2320,
    -5365, -8120), (4640, -6728, 5771)), 3, 5,
    5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0240 : BasePool := (.leaf ⟨((7545, 90, -6570), (1530,
    9705,
    1890), (6390, -2430, 7305)), 0, 0, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0241 : BasePool := (.node gPool8p19_pool19Part0239
    gPool8p19_pool19Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0242 : BasePool := (.node gPool8p19_pool19Part0238
    gPool8p19_pool19Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0243 : BasePool := (.leaf ⟨((7015, 2530, 6670), (4462,
    -8855, -1334), (5566, 3910, -7337)), 1, 2,
    0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0244 : BasePool := (.leaf ⟨((5911, 8050, 598), (2990,
    -1495,
    -9430), (-7498, 5750, -3289)), 1, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0245 : BasePool := (.node gPool8p19_pool19Part0243
    gPool8p19_pool19Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0246 : BasePool := (.leaf ⟨((-3335, -9430, -230), (-1334,
    713, -9890), (9338, -3266, -1495)), 3, 1, 0,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0247 : BasePool := (.leaf ⟨((-1081, 5842, 8050), (-1058,
    -8119, 5750), (9890, -230, 1495)), 4, 1, 0,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0248 : BasePool := (.node gPool8p19_pool19Part0246
    gPool8p19_pool19Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0249 : BasePool := (.node gPool8p19_pool19Part0245
    gPool8p19_pool19Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0250 : BasePool := (.node gPool8p19_pool19Part0242
    gPool8p19_pool19Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0251 : BasePool := (.node gPool8p19_pool19Part0235
    gPool8p19_pool19Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0252 : BasePool := (.node gPool8p19_pool19Part0220
    gPool8p19_pool19Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0253 : BasePool := (.node gPool8p19_pool19Part0189
    gPool8p19_pool19Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0254 : BasePool := (.node gPool8p19_pool19Part0126
    gPool8p19_pool19Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0255 : BasePool := (.leaf ⟨((-9545, -2806, 1058),
    (1610, -1817, 9706), (-2530, 9430, 2185)), 4, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0256 : BasePool := (.leaf ⟨((-9545, -230, -2990),
    (-1610, 8809, 4462), (2530, 4738, -8441)), 1, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0257 : BasePool := (.node gPool8p19_pool19Part0255
    gPool8p19_pool19Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0258 : BasePool := (.leaf ⟨((-1495, 2990, -9430),
    (8050, 5911, 598), (5750, -7498, -3289)), 1, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0259 : BasePool := (.leaf ⟨((-8845, 4060, -2320), (580,
    -3973, -9164), (-4640, -8236, 3277)), 3, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0260 : BasePool := (.node gPool8p19_pool19Part0258
    gPool8p19_pool19Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0261 : BasePool := (.node gPool8p19_pool19Part0257
    gPool8p19_pool19Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0262 : BasePool := (.leaf ⟨((-8505, 3510,
    -3930), (-4470, -855, 8910), (2790, 9330, 2295)), 0, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0263 : BasePool := (.leaf ⟨((9225, -3630,
    -1350), (3870, 8775, 2850), (150, -3150, 9495)), 0, 0, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0264 : BasePool := (.node gPool8p19_pool19Part0262
    gPool8p19_pool19Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0265 : BasePool := (.leaf ⟨((-3255, -5310,
    -7830), (-6030, 7545, -2610), (7290, 3870, -5655)), 0, 0, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0266 : BasePool := (.leaf ⟨((-3335, -9338,
    -1334), (-9430, 3335, 230), (230, 1334, -9913)), 1, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0267 : BasePool := (.node gPool8p19_pool19Part0265
    gPool8p19_pool19Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0268 : BasePool := (.node gPool8p19_pool19Part0264
    gPool8p19_pool19Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0269 : BasePool := (.node gPool8p19_pool19Part0261
    gPool8p19_pool19Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0270 : BasePool := (.leaf ⟨((-3335, -1334, -9338),
    (-9430,
    713, 3266), (230, 9890, -1495)), 1, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0271 : BasePool := (.leaf ⟨((9545,
    -2254, -1978), (-2990, -6647, -6854), (230, 7130, -7015)), 1, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0272 : BasePool := (.node gPool8p19_pool19Part0270
    gPool8p19_pool19Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0273 : BasePool := (.leaf ⟨((1817, 1610, 9706), (-2806,
    9545, -1058), (-9430, -2530, 2185)), 2, 2, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0274 : BasePool := (.leaf ⟨((4025, 8050, -4370), (-9154,
    3703, -1610), (322, 4646, 8855)), 4, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0275 : BasePool := (.node gPool8p19_pool19Part0273
    gPool8p19_pool19Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0276 : BasePool := (.node gPool8p19_pool19Part0272
    gPool8p19_pool19Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0277 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-5842,
    7015, -4094), (7406, 2530, -6233)), 4, 3, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0278 : BasePool := (.leaf ⟨((-5415, -4770, -6930), (7470,
    1065, -6570), (3870, -8730, 2985)), 0, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0279 : BasePool := (.node gPool8p19_pool19Part0277
    gPool8p19_pool19Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0280 : BasePool := (.leaf ⟨((-9495, 3090, 630), (2430,
    5895,
    7710), (2010, 7470, -6345)), 0, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0281 : BasePool := (.leaf ⟨((-5543, -2990, -7774), (7774,
    1495, -6118), (2990, -9430, 1495)), 2, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0282 : BasePool := (.node gPool8p19_pool19Part0280
    gPool8p19_pool19Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0283 : BasePool := (.node gPool8p19_pool19Part0279
    gPool8p19_pool19Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0284 : BasePool := (.node gPool8p19_pool19Part0276
    gPool8p19_pool19Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0285 : BasePool := (.node gPool8p19_pool19Part0269
    gPool8p19_pool19Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0286 : BasePool := (.leaf ⟨((4439, -2530, 8602), (-2530,
    8855, 3910), (-8602, -3910,
    3289)), 2, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0287 : BasePool := (.leaf ⟨((8809, -1610, -4462), (-230,
    -9545, 2990), (-4738, -2530,
    -8441)), 2, 3, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0288 : BasePool := (.node gPool8p19_pool19Part0286
    gPool8p19_pool19Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0289 : BasePool := (.leaf ⟨((-7015, -2530, 6670), (-4094,
    -6233, -6670), (5842,
    -7406, 3335)), 2, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0290 : BasePool := (.leaf ⟨((-4025, -9062, 1334), (7130,
    -2185, 6670), (-5750, 3634,
    7337)), 2, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0291 : BasePool := (.node gPool8p19_pool19Part0289
    gPool8p19_pool19Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0292 : BasePool := (.node gPool8p19_pool19Part0288
    gPool8p19_pool19Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0293 : BasePool := (.leaf ⟨((9545, -2530, -1610), (-2990,
    -8441, -4462),
    (-230, 4738, -8809)), 2, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0294 : BasePool := (.leaf ⟨((-3335, -7406, -5842), (6670,
    -6233, 4094),
    (-6670, -2530, 7015)), 2, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0295 : BasePool := (.node gPool8p19_pool19Part0293
    gPool8p19_pool19Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0296 : BasePool := (.leaf ⟨((9705, -1530, 1890), (-90,
    7545,
    6570),
    (-2430, -6390, 7305)), 0, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0297 : BasePool := (.leaf ⟨((-8119, 5750, -1058), (230,
    -1495, -9890),
    (-5842, -8050, 1081)), 2, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0298 : BasePool := (.node gPool8p19_pool19Part0296
    gPool8p19_pool19Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0299 : BasePool := (.node gPool8p19_pool19Part0295
    gPool8p19_pool19Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0300 : BasePool := (.node gPool8p19_pool19Part0292
    gPool8p19_pool19Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0301 : BasePool := (.leaf ⟨((-7015, 230, -7130),
    (-1978, 9545, 2254), (6854, 2990, -6647)), 2, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0302 : BasePool := (.leaf ⟨((6647, 6854, -2990), (7130,
    -7015, -230), (-2254, -1978, -9545)), 2, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0303 : BasePool := (.node gPool8p19_pool19Part0301
    gPool8p19_pool19Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0304 : BasePool := (.leaf ⟨((6601, 4370, -6118),
    (4370, -8855, -1610), (-6118, -1610, -7751)), 4, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0305 : BasePool := (.leaf ⟨((-8855, -4646, 322),
    (-1610, 3703, 9154), (-4370, 8050, -4025)), 1, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0306 : BasePool := (.node gPool8p19_pool19Part0304
    gPool8p19_pool19Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0307 : BasePool := (.node gPool8p19_pool19Part0303
    gPool8p19_pool19Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0308 : BasePool := (.leaf ⟨((-9545,
    -230, 2990), (-1610, 8809, -4462), (-2530, -4738, -8441)), 2, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0309 : BasePool := (.leaf ⟨((-1305,
    -1470, -9810), (-2610, -9495, 1770), (-9570, 2790, 855)), 0, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0310 : BasePool := (.node gPool8p19_pool19Part0308
    gPool8p19_pool19Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0311 : BasePool := (.leaf ⟨((-5415, 3870, -7470), (-6930,
    2985, 6570), (4770, 8730, 1065)), 0, 0, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0312 : BasePool := (.leaf ⟨((1065, 6570, 7470), (8730,
    2985,
    -3870), (-4770, 6930, -5415)), 0, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0313 : BasePool := (.node gPool8p19_pool19Part0311
    gPool8p19_pool19Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0314 : BasePool := (.node gPool8p19_pool19Part0310
    gPool8p19_pool19Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0315 : BasePool := (.node gPool8p19_pool19Part0307
    gPool8p19_pool19Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0316 : BasePool := (.node gPool8p19_pool19Part0300
    gPool8p19_pool19Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0317 : BasePool := (.node gPool8p19_pool19Part0285
    gPool8p19_pool19Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0318 : BasePool := (.leaf ⟨((-585, -6630, -7470), (1530,
    7335, -6630), (9870, -1530,
    585)), 0, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0319 : BasePool := (.leaf ⟨((-8505, 4470, 2790), (-3510,
    -855, -9330), (-3930, -8910,
    2295)), 0, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0320 : BasePool := (.node gPool8p19_pool19Part0318
    gPool8p19_pool19Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0321 : BasePool := (.leaf ⟨((-9975, 450, 630), (450,
    -3255,
    9450), (630, 9450,
    3225)), 0, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0322 : BasePool := (.leaf ⟨((-4455, 3630, -8190), (-8910,
    -2745, 3630), (-930, 8910,
    4455)), 0, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0323 : BasePool := (.node gPool8p19_pool19Part0321
    gPool8p19_pool19Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0324 : BasePool := (.node gPool8p19_pool19Part0320
    gPool8p19_pool19Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0325 : BasePool := (.leaf ⟨((-7545, -3870, 5310), (2610,
    5655, 7830),
    (-6030, 7290, -3255)), 0, 0, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0326 : BasePool := (.leaf ⟨((7015, 6670, -2530), (-5566,
    7337, 3910),
    (4462, -1334, 8855)), 2, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0327 : BasePool := (.node gPool8p19_pool19Part0325
    gPool8p19_pool19Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0328 : BasePool := (.leaf ⟨((9495, -2010, -2430), (-630,
    6345, -7710),
    (3090, 7470, 5895)), 0, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0329 : BasePool := (.leaf ⟨((8775, -3150, -3630), (2850,
    9495, -1350), (3870,
    150, 9225)), 0, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0330 : BasePool := (.node gPool8p19_pool19Part0328
    gPool8p19_pool19Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0331 : BasePool := (.node gPool8p19_pool19Part0327
    gPool8p19_pool19Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0332 : BasePool := (.node gPool8p19_pool19Part0324
    gPool8p19_pool19Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0333 : BasePool := (.leaf ⟨((5145, 8370, -1890), (1890,
    -3255,
    -9270), (-8370, 4410, -3255)), 0, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0334 : BasePool := (.leaf ⟨((855, 1770, 9810), (-2790,
    9495,
    -1470),
    (-9570, -2610, 1305)), 0, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0335 : BasePool := (.node gPool8p19_pool19Part0333
    gPool8p19_pool19Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0336 : BasePool := (.leaf ⟨((9225, 150, -3870), (-1350,
    9495,
    -2850), (3630, 3150, 8775)), 0, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0337 : BasePool := (.leaf ⟨((-6345, 7470, -2010), (7710,
    5895, -2430),
    (-630, -3090, -9495)), 0, 0, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0338 : BasePool := (.node gPool8p19_pool19Part0336
    gPool8p19_pool19Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0339 : BasePool := (.node gPool8p19_pool19Part0335
    gPool8p19_pool19Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0340 : BasePool := (.leaf ⟨((-5415, 6930, -4770), (-3870,
    2985, 8730), (7470, 6570, 1065)), 0, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0341 : BasePool := (.leaf ⟨((3465, 9270, 1470), (6330,
    -3465,
    6930), (6930, -1470, -7065)), 0, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0342 : BasePool := (.node gPool8p19_pool19Part0340
    gPool8p19_pool19Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0343 : BasePool := (.leaf ⟨((-6615, -6030, -4470), (3630,
    -7785, 5130), (-6570, 1770, 7335)), 0, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0344 : BasePool := (.leaf ⟨((2295, 9330, 2790), (8910,
    -855,
    -4470), (-3930, 3510, -8505)), 0, 0, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0345 : BasePool := (.node gPool8p19_pool19Part0343
    gPool8p19_pool19Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0346 : BasePool := (.node gPool8p19_pool19Part0342
    gPool8p19_pool19Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0347 : BasePool := (.node gPool8p19_pool19Part0339
    gPool8p19_pool19Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0348 : BasePool := (.node gPool8p19_pool19Part0332
    gPool8p19_pool19Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0349 : BasePool := (.leaf ⟨((7315,
    6820, 280), (-2020, 2555, -9460), (-6520, 6860, 3245)), 1, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0350 : BasePool := (.leaf ⟨((4045, -1760,
    8980), (-9040, 755, 4220), (-1420, -9820, -1285)), 1, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0351 : BasePool := (.node gPool8p19_pool19Part0349
    gPool8p19_pool19Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0352 : BasePool := (.leaf ⟨((-8525,
    -5120, -1100), (-5200, 8525, 620), (620, 1100, -9925)), 1, 0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0353 : BasePool := (.leaf ⟨((-6835, -1120,
    7220), (7280, -205, 6860), (-620, 9940, 955)), 1, 0, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0354 : BasePool := (.node gPool8p19_pool19Part0352
    gPool8p19_pool19Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0355 : BasePool := (.node gPool8p19_pool19Part0351
    gPool8p19_pool19Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0356 : BasePool := (.leaf ⟨((-4805,
    -6740, 5620), (-8660, 2605, -4280), (1420, -6920, -7085)), 1, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0357 : BasePool := (.leaf ⟨((-4045,
    -1420, -9040), (8980, 1285, -4220), (1760, -9820, 755)), 1, 0, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0358 : BasePool := (.node gPool8p19_pool19Part0356
    gPool8p19_pool19Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0359 : BasePool := (.leaf ⟨((5125, 8380, 1900), (-7900,
    3725, 4880), (3380, -4000, 8525)), 1, 0, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0360 : BasePool := (.leaf ⟨((7685, -5020, 3980), (-580,
    5645, 8240), (-6380, -6560, 4045)), 1, 0, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0361 : BasePool := (.node gPool8p19_pool19Part0359
    gPool8p19_pool19Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0362 : BasePool := (.node gPool8p19_pool19Part0358
    gPool8p19_pool19Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0363 : BasePool := (.node gPool8p19_pool19Part0355
    gPool8p19_pool19Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0364 : BasePool := (.leaf ⟨((1595, -580, 9860), (-9820,
    -1165, 1520), (1060, -9920, -755)), 1, 0,
    23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0365 : BasePool := (.leaf ⟨((-5485, -2020, -8120),
    (-7780,
    4805, 4060), (3080, 8540, -4205)), 2, 0, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0366 : BasePool := (.node gPool8p19_pool19Part0364
    gPool8p19_pool19Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0367 : BasePool := (.leaf ⟨((-1285, -9820, 1420), (4220,
    755, 9040), (-8980, 1760, 4045)), 2, 0, 1,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0368 : BasePool := (.leaf ⟨((-5365, -8120, 2320), (7480,
    -5845, -3160), (3920, 40, 9205)), 4, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0369 : BasePool := (.node gPool8p19_pool19Part0367
    gPool8p19_pool19Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0370 : BasePool := (.node gPool8p19_pool19Part0366
    gPool8p19_pool19Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0371 : BasePool := (.leaf ⟨((2995, 9260, -2320), (9460,
    -3205, -580), (-1280, -2020, -9715)), 4, 0,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0372 : BasePool := (.leaf ⟨((-9925, -1100, -620), (-620,
    8525, -5200), (1100, -5120, -8525)), 4, 0, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0373 : BasePool := (.node gPool8p19_pool19Part0371
    gPool8p19_pool19Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0374 : BasePool := (.leaf ⟨((-7795, 3940, -4880), (6140,
    3205, -7220), (-1280, -8620, -4915)), 4, 0,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0375 : BasePool := (.leaf ⟨((4205, 8680, -2660), (-8120,
    2285, -5380), (-4060, 4420, 8005)), 4, 0, 18,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0376 : BasePool := (.node gPool8p19_pool19Part0374
    gPool8p19_pool19Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0377 : BasePool := (.node gPool8p19_pool19Part0373
    gPool8p19_pool19Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0378 : BasePool := (.node gPool8p19_pool19Part0370
    gPool8p19_pool19Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0379 : BasePool := (.node gPool8p19_pool19Part0363
    gPool8p19_pool19Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0380 : BasePool := (.node gPool8p19_pool19Part0348
    gPool8p19_pool19Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0381 : BasePool := (.node gPool8p19_pool19Part0317
    gPool8p19_pool19Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0382 : BasePool := (.leaf ⟨((7685, 6380, -580), (4820,
    -6355, -6040), (-4220, 4360, -7955)), 1, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0383 : BasePool := (.leaf ⟨((9275, -2380, 2900), (3700,
    4525,
    -8120), (620, 8600, 5075)), 1, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0384 : BasePool := (.node gPool8p19_pool19Part0382
    gPool8p19_pool19Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0385 : BasePool := (.leaf ⟨((-5555, -6740, -4880), (7540,
    -1595,
    -6380), (3520, -7220, 5965)), 1, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0386 : BasePool := (.leaf ⟨((-7795, 4880, -3940), (1280,
    -4915,
    -8620), (-6140, -7220, 3205)), 1, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0387 : BasePool := (.node gPool8p19_pool19Part0385
    gPool8p19_pool19Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0388 : BasePool := (.node gPool8p19_pool19Part0384
    gPool8p19_pool19Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0389 : BasePool := (.leaf ⟨((-3595, 4880, -7960),
    (7120, -4085, -5720), (-6040, -7720, -2005)), 1, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0390 : BasePool := (.leaf ⟨((2995, 9460, -1280),
    (9260, -3205, -2020), (-2320, -580, -9715)), 1, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0391 : BasePool := (.node gPool8p19_pool19Part0389
    gPool8p19_pool19Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0392 : BasePool := (.leaf ⟨((-7675, -5380,
    3500), (-700, 6125, 7880), (-6380, 5800, -5075)), 1, 0, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0393 : BasePool := (.leaf ⟨((-2125, -7120,
    -6700), (-8000, -2675, 5380), (-5620, 6500, -5125)), 1, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0394 : BasePool := (.node gPool8p19_pool19Part0392
    gPool8p19_pool19Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0395 : BasePool := (.node gPool8p19_pool19Part0391
    gPool8p19_pool19Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0396 : BasePool := (.node gPool8p19_pool19Part0388
    gPool8p19_pool19Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0397 : BasePool := (.leaf ⟨((8645, -4060, -2980), (4540,
    8845, 1120), (2180, -2320, 9485)), 1, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0398 : BasePool := (.leaf ⟨((755, 9920, -1060), (-1520,
    1165, 9820), (9860, -580, 1595)), 1, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0399 : BasePool := (.node gPool8p19_pool19Part0397
    gPool8p19_pool19Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0400 : BasePool := (.leaf ⟨((-6955, 5720, -4360), (680,
    -5515, -8320), (-7160, -6080, 3445)), 1, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0401 : BasePool := (.leaf ⟨((-3245, -7400, -5900),
    (-9400,
    3245, 1100), (1100, 5900, -8005)), 1, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0402 : BasePool := (.node gPool8p19_pool19Part0400
    gPool8p19_pool19Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0403 : BasePool := (.node gPool8p19_pool19Part0399
    gPool8p19_pool19Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0404 : BasePool := (.leaf ⟨((9275, 2900, -2380), (620,
    5075,
    8600), (3700, -8120, 4525)), 1, 0, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0405 : BasePool := (.leaf ⟨((8525, 3380, -4000), (1900,
    5125, 8380), (4880, -7900, 3725)), 1, 0, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0406 : BasePool := (.node gPool8p19_pool19Part0404
    gPool8p19_pool19Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0407 : BasePool := (.leaf ⟨((-5555, 3520, -7540), (4880,
    -5965, -6380), (-6740, -7220, 1595)), 2, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0408 : BasePool := (.leaf ⟨((6005, 8000, -200), (-8000,
    5995, -400), (-200, 400, 9995)), 2, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0409 : BasePool := (.node gPool8p19_pool19Part0407
    gPool8p19_pool19Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0410 : BasePool := (.node gPool8p19_pool19Part0406
    gPool8p19_pool19Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0411 : BasePool := (.node gPool8p19_pool19Part0403
    gPool8p19_pool19Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0412 : BasePool := (.node gPool8p19_pool19Part0396
    gPool8p19_pool19Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0413 : BasePool := (.leaf ⟨((4805, -4060, 7780), (-8540,
    -4205, 3080), (2020, -8120,
    -5485)), 2, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0414 : BasePool := (.leaf ⟨((7885, 5680, -2380), (-6080,
    7795, -1540), (980, 2660, 9595)),
    2, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0415 : BasePool := (.node gPool8p19_pool19Part0413
    gPool8p19_pool19Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0416 : BasePool := (.leaf ⟨((8845, 4540, -1120), (-4060,
    8645, 2980), (2320, -2180, 9485)),
    2, 0, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0417 : BasePool := (.leaf ⟨((-7795, 1280, -6140), (4880,
    -4915, -7220), (-3940, -8620, 3205)), 2,
    0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0418 : BasePool := (.node gPool8p19_pool19Part0416
    gPool8p19_pool19Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0419 : BasePool := (.node gPool8p19_pool19Part0415
    gPool8p19_pool19Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0420 : BasePool := (.leaf ⟨((-9325, 1880, 3100), (200,
    -8275, 5620), (3620, 5300,
    7675)), 2, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0421 : BasePool := (.leaf ⟨((8005, 4420, -4060), (-5380,
    2285, -8120), (-2660, 8680,
    4205)), 2, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0422 : BasePool := (.node gPool8p19_pool19Part0420
    gPool8p19_pool19Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0423 : BasePool := (.leaf ⟨((-8315, 5380, -1420), (2780,
    1805, -9440), (-4820,
    -8240, -2995)), 2, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0424 : BasePool := (.leaf ⟨((-5645, -6560, -5020), (8240,
    -4045, -3980), (580,
    -6380, 7685)), 2, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0425 : BasePool := (.node gPool8p19_pool19Part0423
    gPool8p19_pool19Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0426 : BasePool := (.node gPool8p19_pool19Part0422
    gPool8p19_pool19Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0427 : BasePool := (.node gPool8p19_pool19Part0419
    gPool8p19_pool19Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0428 : BasePool := (.leaf ⟨((-7405, 4220, -5240), (5380,
    -965, -8380), (-4040, -9020, -1555)), 2, 0, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0429 : BasePool := (.leaf ⟨((8635, -2780, 4220), (-580,
    -8845, -4640), (5020, 3760, -7795)), 2, 0, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0430 : BasePool := (.node gPool8p19_pool19Part0428
    gPool8p19_pool19Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0431 : BasePool := (.leaf ⟨((8845, 4060, -2320),
    (4540, -8645, 2180), (-1120, -2980, -9485)), 2, 0, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0432 : BasePool := (.leaf ⟨((-755, -8800, -4700),
    (-6800, -2995, 6700), (-7300, 3700, -5755)), 3, 0, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0433 : BasePool := (.node gPool8p19_pool19Part0431
    gPool8p19_pool19Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0434 : BasePool := (.node gPool8p19_pool19Part0430
    gPool8p19_pool19Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0435 : BasePool := (.leaf ⟨((2995,
    9260, 2320), (9460, -3205, 580), (1280, 2020, -9715)), 3, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0436 : BasePool := (.leaf ⟨((9485, 1120,
    -2980), (-2320, 8845, -4060), (2180, 4540, 8645)), 3, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0437 : BasePool := (.node gPool8p19_pool19Part0435
    gPool8p19_pool19Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0438 : BasePool := (.leaf ⟨((6005,
    4960, -6280), (4640, -8555, -2320), (-6520, -1520, -7435)), 3, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0439 : BasePool := (.leaf ⟨((9485,
    -2180, -2320), (2980, 8645, 4060), (1120, -4540, 8845)), 3, 0, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0440 : BasePool := (.node gPool8p19_pool19Part0438
    gPool8p19_pool19Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0441 : BasePool := (.node gPool8p19_pool19Part0437
    gPool8p19_pool19Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0442 : BasePool := (.node gPool8p19_pool19Part0434
    gPool8p19_pool19Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0443 : BasePool := (.node gPool8p19_pool19Part0427
    gPool8p19_pool19Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0444 : BasePool := (.node gPool8p19_pool19Part0412
    gPool8p19_pool19Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0445 : BasePool := (.leaf ⟨((725, 5800, 8120), (1880,
    -8075,
    5600), (9800, 1120, -1675)), 3,
    0, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0446 : BasePool := (.leaf ⟨((-2605, -3560, -8980), (9640,
    -1555, -2180), (-620, -9220, 3835)), 3, 0,
    24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0447 : BasePool := (.node gPool8p19_pool19Part0445
    gPool8p19_pool19Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0448 : BasePool := (.leaf ⟨((2605, 8660, 4280), (6740,
    -4805, 5620), (6920, 1420, -7085)), 4, 0,
    5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0449 : BasePool := (.leaf ⟨((-4595, -8260, -3280),
    (-2660,
    -2245, 9380), (-8480, 5180, -1165)), 4, 0, 11,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0450 : BasePool := (.node gPool8p19_pool19Part0448
    gPool8p19_pool19Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0451 : BasePool := (.node gPool8p19_pool19Part0447
    gPool8p19_pool19Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0452 : BasePool := (.leaf ⟨((-5365, 2320, -8120), (7280,
    -3605, -5840), (-4280, -9040,
    245)), 4, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0453 : BasePool := (.leaf ⟨((-2885, -8620, -4180),
    (-9580,
    2605, 1240), (20, 4360, -9005)),
    4, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0454 : BasePool := (.node gPool8p19_pool19Part0452
    gPool8p19_pool19Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0455 : BasePool := (.leaf ⟨((-9355, -440, 3520), (440,
    -9995, -80), (3520, 80, 9365)), 4,
    0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0456 : BasePool := (.leaf ⟨((5645, 4480, 6940), (-80,
    8435,
    -5380), (-8260, 2980, 4795)), 4, 0, 15,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0457 : BasePool := (.node gPool8p19_pool19Part0455
    gPool8p19_pool19Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0458 : BasePool := (.node gPool8p19_pool19Part0454
    gPool8p19_pool19Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0459 : BasePool := (.node gPool8p19_pool19Part0451
    gPool8p19_pool19Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0460 : BasePool := (.leaf ⟨((9205, 560, -3880), (3440,
    3595,
    8680), (1880, -9320,
    3115)), 4, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0461 : BasePool := (.leaf ⟨((8525, 5200, -620), (5120,
    -8525, -1100), (-1100, 620, -9925)),
    4, 0, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0462 : BasePool := (.node gPool8p19_pool19Part0460
    gPool8p19_pool19Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0463 : BasePool := (.leaf ⟨((-5965, -7220, 3520), (6380,
    -1595, 7540), (-4880, 6740,
    5555)), 4, 0, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0464 : BasePool := (.leaf ⟨((-9715, 2320, 580), (1280,
    2995,
    9460), (2020, 9260, -3205)),
    4, 0, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0465 : BasePool := (.node gPool8p19_pool19Part0463
    gPool8p19_pool19Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0466 : BasePool := (.node gPool8p19_pool19Part0462
    gPool8p19_pool19Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0467 : BasePool := (.leaf ⟨((1525, 8600, 4880), (9880,
    -1525, -400), (400, 4880,
    -8725)), 4, 0, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0468 : BasePool := (.leaf ⟨((-6805, 6560, -3280), (-6560,
    -7445, -1280), (-3280, 1280,
    9365)), 1, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0469 : BasePool := (.node gPool8p19_pool19Part0467
    gPool8p19_pool19Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0470 : BasePool := (.leaf ⟨((5435, 3620, 7580), (-580,
    -8845, 4640), (8380, -2960,
    -4595)), 1, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0471 : BasePool := (.leaf ⟨((-2675, -8000, 5380), (-7120,
    -2125, -6700), (6500, -5620,
    -5125)), 1, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0472 : BasePool := (.node gPool8p19_pool19Part0470
    gPool8p19_pool19Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0473 : BasePool := (.node gPool8p19_pool19Part0469
    gPool8p19_pool19Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0474 : BasePool := (.node gPool8p19_pool19Part0466
    gPool8p19_pool19Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0475 : BasePool := (.node gPool8p19_pool19Part0459
    gPool8p19_pool19Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0476 : BasePool := (.leaf ⟨((9515, 3080, -280), (3080,
    -9355, 1760), (280, -1760, -9845)), 1, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0477 : BasePool := (.leaf ⟨((-8725, -400, 4880), (-4880,
    1525,
    -8600), (-400, -9880, -1525)), 1, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0478 : BasePool := (.node gPool8p19_pool19Part0476
    gPool8p19_pool19Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0479 : BasePool := (.leaf ⟨((-4795, -5380, -6940),
    (-2980,
    8435, -4480), (8260, -80, -5645)), 1, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0480 : BasePool := (.leaf ⟨((-9845, -1760, 280), (1760,
    -9355,
    3080), (-280, 3080, 9515)), 1, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0481 : BasePool := (.node gPool8p19_pool19Part0479
    gPool8p19_pool19Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0482 : BasePool := (.node gPool8p19_pool19Part0478
    gPool8p19_pool19Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0483 : BasePool := (.leaf ⟨((5645, 8240, -580),
    (-6560, 4045, -6380), (-5020, 3980, 7685)), 1, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0484 : BasePool := (.leaf ⟨((-2005, -6040, -7720),
    (-7960, -3595, 4880), (-5720, 7120, -4085)), 1, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0485 : BasePool := (.node gPool8p19_pool19Part0483
    gPool8p19_pool19Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0486 : BasePool := (.leaf ⟨((7085, 4280,
    -5620), (-6920, 2605, -6740), (-1420, 8660, 4805)), 1, 0, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0487 : BasePool := (.leaf ⟨((-8845, 2780,
    -3760), (-580, -8635, -5020), (-4640, -4220, 7795)), 1, 0, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0488 : BasePool := (.node gPool8p19_pool19Part0486
    gPool8p19_pool19Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0489 : BasePool := (.node gPool8p19_pool19Part0485
    gPool8p19_pool19Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0490 : BasePool := (.node gPool8p19_pool19Part0482
    gPool8p19_pool19Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0491 : BasePool := (.leaf ⟨((-1555, -9220, -3560), (2180,
    -3835, 8980), (-9640, 620, 2605)), 2, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0492 : BasePool := (.leaf ⟨((9605, -580, 2740), (-1180,
    -9715, 2080), (2540, -2320, -9395)), 2, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0493 : BasePool := (.node gPool8p19_pool19Part0491
    gPool8p19_pool19Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0494 : BasePool := (.leaf ⟨((-9355, 1760, -3080), (-1760,
    -9845, -280), (-3080, 280, 9515)), 2, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0495 : BasePool := (.leaf ⟨((-3835, -8980, -2180), (-620,
    2605, -9640), (9220, -3560, -1555)), 2, 0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0496 : BasePool := (.node gPool8p19_pool19Part0494
    gPool8p19_pool19Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0497 : BasePool := (.node gPool8p19_pool19Part0493
    gPool8p19_pool19Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0498 : BasePool := (.leaf ⟨((-6355, -7480, -1940),
    (-7720,
    6035, 2020), (-340, 2780, -9605)), 2, 0, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0499 : BasePool := (.leaf ⟨((5125, 6700, -5380), (-5620,
    -2125, -8000), (-6500, 7120, 2675)), 2, 0, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0500 : BasePool := (.node gPool8p19_pool19Part0498
    gPool8p19_pool19Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0501 : BasePool := (.leaf ⟨((5995, 6160, 5120), (-6640,
    245,
    7480), (4480, -7880, 4235)), 2, 0, 12,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0502 : BasePool := (.leaf ⟨((4525, 3700, 8120), (-2380,
    9275, -2900), (-8600, -620, 5075)), 2, 0, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0503 : BasePool := (.node gPool8p19_pool19Part0501
    gPool8p19_pool19Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0504 : BasePool := (.node gPool8p19_pool19Part0500
    gPool8p19_pool19Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0505 : BasePool := (.node gPool8p19_pool19Part0497
    gPool8p19_pool19Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0506 : BasePool := (.node gPool8p19_pool19Part0490
    gPool8p19_pool19Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0507 : BasePool := (.node gPool8p19_pool19Part0475
    gPool8p19_pool19Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0508 : BasePool := (.node gPool8p19_pool19Part0444
    gPool8p19_pool19Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0509 : BasePool := (.node gPool8p19_pool19Part0381
    gPool8p19_pool19Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p19_pool19Part0510 : BasePool := (.node gPool8p19_pool19Part0254
    gPool8p19_pool19Part0509)

/-- Generated certificate root. -/
noncomputable def pool19 : BasePool := gPool8p19_pool19Part0510

theorem pool19_ok : poolValid 23 29 dirs23 dirs29 pool19 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
