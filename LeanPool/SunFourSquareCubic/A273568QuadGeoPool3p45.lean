/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p45 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool45` for the quad geo pool3p45 case. -/
noncomputable abbrev gPool3p45_pool45Part0000 : BasePool := (.leaf ⟨((-2815, -6530, 2030), (2414,
    1105, 6902), (-6398, 3290, 1711)), 3, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0001 : BasePool := (.leaf ⟨((5375, -4730, -1850), (-2750,
    -4975,
    4730), (-4270, -2750, -5375)), 4, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0002 : BasePool := (.node gPool3p45_pool45Part0000
    gPool3p45_pool45Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0003 : BasePool := (.leaf ⟨((-4577, -2686, 5150), (-4814,
    5423, -1450), (-3250, -4250, -5105)), 4, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0004 : BasePool := (.leaf ⟨((-4495, -3190, -4930), (5770,
    -1247, -4454), (1090, -6554, 3247)), 1, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0005 : BasePool := (.node gPool3p45_pool45Part0003
    gPool3p45_pool45Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0006 : BasePool := (.node gPool3p45_pool45Part0002
    gPool3p45_pool45Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0007 : BasePool := (.leaf ⟨((-5185, 1870,
    -4930), (-5270, -1615, 4930), (170, 6970, 2465)), 3, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0008 : BasePool := (.leaf ⟨((4031, 2030, 5858),
    (2842, -6815, 406), (5510, 2030, -4495)), 1, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0009 : BasePool := (.node gPool3p45_pool45Part0007
    gPool3p45_pool45Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0010 : BasePool := (.leaf ⟨((1131, -7308, 0),
    (7308, 1131, 0), (0, 0, 7395)), 0, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0011 : BasePool := (.leaf ⟨((6815, -2030, 2030), (406,
    -4495,
    -5858), (2842, 5510, -4031)), 3, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0012 : BasePool := (.node gPool3p45_pool45Part0010
    gPool3p45_pool45Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0013 : BasePool := (.node gPool3p45_pool45Part0009
    gPool3p45_pool45Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0014 : BasePool := (.node gPool3p45_pool45Part0006
    gPool3p45_pool45Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0015 : BasePool := (.leaf ⟨((1615, 2330,
    6830), (-1870, 6895, -1910), (-6970, -1310, 2095)), 4, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0016 : BasePool := (.leaf ⟨((-1035, 4020,
    -6120), (-180, 6165, 4080), (7320, 720, -765)), 0, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0017 : BasePool := (.node gPool3p45_pool45Part0015
    gPool3p45_pool45Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0018 : BasePool := (.leaf ⟨((-3247, -5270,
    4046), (-4454, -1615, -5678), (4930, -4930, -2465)), 3, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0019 : BasePool := (.leaf ⟨((-6335, 2030,
    -3230), (1670, 7105, 1190), (3430, 290, -6545)), 3, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0020 : BasePool := (.node gPool3p45_pool45Part0018
    gPool3p45_pool45Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0021 : BasePool := (.node gPool3p45_pool45Part0017
    gPool3p45_pool45Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0022 : BasePool := (.leaf ⟨((-4053,
    2160, 5796), (4896, 5355, 1428), (-3780, 4620, -4365)), 0, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0023 : BasePool := (.leaf ⟨((-5355, 4992,
    -1044), (4080, 3285, -5220), (-3060, -4356, -5133)), 0, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0024 : BasePool := (.node gPool3p45_pool45Part0022
    gPool3p45_pool45Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0025 : BasePool := (.leaf ⟨((4255,
    2210, 5630), (-1190, 7055, -1870), (-5930, 170, 4415)), 4, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0026 : BasePool := (.leaf ⟨((4149, 6120,
    132), (3960, -2805, 5580), (4668, -3060, -4851)), 0, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0027 : BasePool := (.node gPool3p45_pool45Part0025
    gPool3p45_pool45Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0028 : BasePool := (.node gPool3p45_pool45Part0024
    gPool3p45_pool45Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0029 : BasePool := (.node gPool3p45_pool45Part0021
    gPool3p45_pool45Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0030 : BasePool := (.node gPool3p45_pool45Part0014
    gPool3p45_pool45Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0031 : BasePool := (.leaf ⟨((-6645, -1080, -3060),
    (-2088,
    -3915, 5916), (-2484, 6180, 3213)), 0, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0032 : BasePool := (.leaf ⟨((2589, 6480, -2448), (-5040,
    3555, 4080), (4752, 240, 5661)), 0, 2, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0033 : BasePool := (.node gPool3p45_pool45Part0031
    gPool3p45_pool45Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0034 : BasePool := (.leaf ⟨((-5355, -4992, 1044), (-4080,
    3285, -5220), (3060, -4356, -5133)), 0, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0035 : BasePool := (.leaf ⟨((-3915, 5916, -2088), (1380,
    3213, 6516), (6120, 3060, -2805)), 0, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0036 : BasePool := (.node gPool3p45_pool45Part0034
    gPool3p45_pool45Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0037 : BasePool := (.node gPool3p45_pool45Part0033
    gPool3p45_pool45Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0038 : BasePool := (.leaf ⟨((2737, -1190, 6766), (230,
    7295,
    1190), (-6866, -230, 2737)), 1, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0039 : BasePool := (.leaf ⟨((-2305, 2210, -6670), (-6110,
    -4097, 754), (-3470, 5746, 3103)), 1, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0040 : BasePool := (.node gPool3p45_pool45Part0038
    gPool3p45_pool45Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0041 : BasePool := (.leaf ⟨((-4495, -4930, -3190),
    (-1090,
    -3247, 6554), (-5770, 4454, 1247)), 1, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0042 : BasePool := (.leaf ⟨((2833, 4394, 5230), (106,
    5633,
    -4790), (-6830, 1910, 2095)), 3, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0043 : BasePool := (.node gPool3p45_pool45Part0041
    gPool3p45_pool45Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0044 : BasePool := (.node gPool3p45_pool45Part0040
    gPool3p45_pool45Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0045 : BasePool := (.node gPool3p45_pool45Part0037
    gPool3p45_pool45Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0046 : BasePool := (.leaf ⟨((-3857, 3074, -5510), (-2926,
    -6593, -1630), (-5590, 1330, 4655)), 3,
    1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0047 : BasePool := (.leaf ⟨((5185, -670, 5230), (3026,
    6385,
    -2182), (-4318, 3670, 4751)), 3, 2, 17,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0048 : BasePool := (.node gPool3p45_pool45Part0046
    gPool3p45_pool45Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0049 : BasePool := (.leaf ⟨((-6511, -3170, -1498),
    (-3298,
    4465, 4886), (-1190, 4970, -5345)), 3, 2,
    17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0050 : BasePool := (.leaf ⟨((-559, -7370, -238), (6538,
    -385, -3434), (3410, -470, 6545)), 3, 3, 4,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0051 : BasePool := (.node gPool3p45_pool45Part0049
    gPool3p45_pool45Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0052 : BasePool := (.node gPool3p45_pool45Part0048
    gPool3p45_pool45Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0053 : BasePool := (.leaf ⟨((-6415, 3430, -1330), (-1946,
    -895, 7078), (3122, 6490, 1679)),
    3, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0054 : BasePool := (.leaf ⟨((6913, 434, -2590), (1666,
    4913,
    5270), (2030, -5510, 4495)), 4, 1, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0055 : BasePool := (.node gPool3p45_pool45Part0053
    gPool3p45_pool45Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0056 : BasePool := (.leaf ⟨((929, -7310, 622), (5378,
    1105,
    4954), (-4990, -170, 5455)), 4, 2, 3,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0057 : BasePool := (.leaf ⟨((-5425, -1142, 4894), (-2650,
    6769, -1358), (-4270, -2750, -5375)), 4, 5, 9,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0058 : BasePool := (.node gPool3p45_pool45Part0056
    gPool3p45_pool45Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0059 : BasePool := (.node gPool3p45_pool45Part0055
    gPool3p45_pool45Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0060 : BasePool := (.node gPool3p45_pool45Part0052
    gPool3p45_pool45Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0061 : BasePool := (.node gPool3p45_pool45Part0045
    gPool3p45_pool45Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0062 : BasePool := (.node gPool3p45_pool45Part0030
    gPool3p45_pool45Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0063 : BasePool := (.leaf ⟨((1615, 7106, -1258), (4930,
    -145, 5510),
    (5270, -2042, -4769)), 4, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0064 : BasePool := (.leaf ⟨((-3285, 5220, -4080), (-6012,
    -435, 4284),
    (2784, 5220, 4437)), 0, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0065 : BasePool := (.node gPool3p45_pool45Part0063
    gPool3p45_pool45Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0066 : BasePool := (.leaf ⟨((2465, 4118, -5626), (6970,
    -1601, 1882),
    (-170, -5930, -4415)), 1, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0067 : BasePool := (.leaf ⟨((5137, -2890, -4466), (-3430,
    -6545, 290),
    (-4066, 1870, -5887)), 3, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0068 : BasePool := (.node gPool3p45_pool45Part0066
    gPool3p45_pool45Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0069 : BasePool := (.node gPool3p45_pool45Part0065
    gPool3p45_pool45Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0070 : BasePool := (.leaf ⟨((1615, -7106, 1258), (-4930,
    -145, 5510), (-5270, -2042, -4769)), 1, 6, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0071 : BasePool := (.leaf ⟨((-145, 4930, -5510), (-1450,
    -5423, -4814), (-7250, 986, 1073)), 4, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0072 : BasePool := (.node gPool3p45_pool45Part0070
    gPool3p45_pool45Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0073 : BasePool := (.leaf ⟨((2465, -170, -6970), (4930,
    -5185, 1870), (-4930, -5270, -1615)), 3, 0, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0074 : BasePool := (.leaf ⟨((1343, -1190, 7174), (2074,
    7055,
    782), (-6970, 1870, 1615)), 4, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0075 : BasePool := (.node gPool3p45_pool45Part0073
    gPool3p45_pool45Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0076 : BasePool := (.node gPool3p45_pool45Part0072
    gPool3p45_pool45Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0077 : BasePool := (.node gPool3p45_pool45Part0069
    gPool3p45_pool45Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0078 : BasePool := (.leaf ⟨((5355, -2160,
    -4620), (-4896, -4053, -3780), (-1428, 5796, -4365)), 0, 1, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0079 : BasePool := (.leaf ⟨((-5729, 4550,
    1078), (-4522, -5825, 554), (1190, -230, 7295)), 3, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0080 : BasePool := (.node gPool3p45_pool45Part0078
    gPool3p45_pool45Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0081 : BasePool := (.leaf ⟨((2431, -2890,
    6358), (5542, 4895, 106), (-4250, 4730, 3775)), 3, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0082 : BasePool := (.leaf ⟨((4415, 1882, 5626),
    (-5930, 1601, 4118), (-170, -6970, 2465)), 4, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0083 : BasePool := (.node gPool3p45_pool45Part0081
    gPool3p45_pool45Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0084 : BasePool := (.node gPool3p45_pool45Part0080
    gPool3p45_pool45Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0085 : BasePool := (.leaf ⟨((5825, 3502,
    2914), (-3950, 6239, 398), (-2270, -1870, 6785)), 4, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0086 : BasePool := (.leaf ⟨((4495, 5858, -406),
    (5510, -4031, 2842), (2030, -2030, -6815)), 4, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0087 : BasePool := (.node gPool3p45_pool45Part0085
    gPool3p45_pool45Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0088 : BasePool := (.leaf ⟨((5423, -4250,
    2686), (986, -2975, -6698), (4930, 5270, -1615)), 4, 3, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0089 : BasePool := (.leaf ⟨((-3425, -230, 6550),
    (-3950, -5825, -2270), (5230, -4550, 2575)), 1, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0090 : BasePool := (.node gPool3p45_pool45Part0088
    gPool3p45_pool45Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0091 : BasePool := (.node gPool3p45_pool45Part0087
    gPool3p45_pool45Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0092 : BasePool := (.node gPool3p45_pool45Part0084
    gPool3p45_pool45Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0093 : BasePool := (.node gPool3p45_pool45Part0077
    gPool3p45_pool45Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0094 : BasePool := (.leaf ⟨((2255, -4970, 4990), (5570,
    4465, 1930), (-4310, 3170, 5105)), 4, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0095 : BasePool := (.leaf ⟨((-1855, -4010, 5930), (-6110,
    -2305, -3470), (3730, -5770, -2735)), 3, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0096 : BasePool := (.node gPool3p45_pool45Part0094
    gPool3p45_pool45Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0097 : BasePool := (.leaf ⟨((2255, 4990, 4970), (4310,
    -5105, 3170), (5570, 1930, -4465)), 3, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0098 : BasePool := (.leaf ⟨((651, -5832, -4500), (2232,
    -4149, 5700), (-7020, -1860, 1395)), 0, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0099 : BasePool := (.node gPool3p45_pool45Part0097
    gPool3p45_pool45Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0100 : BasePool := (.node gPool3p45_pool45Part0096
    gPool3p45_pool45Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0101 : BasePool := (.leaf ⟨((-4437, 4284, 4080), (5220,
    435,
    5220), (2784, 6012, -3285)), 0, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0102 : BasePool := (.leaf ⟨((-2997, -4296, 5220), (-3480,
    -3915, -5220), (5796, -4572, -435)), 0, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0103 : BasePool := (.node gPool3p45_pool45Part0101
    gPool3p45_pool45Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0104 : BasePool := (.leaf ⟨((4851, -5100, 2268), (-4620,
    -5355, -2160), (3132, 0, -6699)), 0, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0105 : BasePool := (.leaf ⟨((-405, -4236, 6048), (3540,
    -5427, -3564), (6480, 2700, 2325)), 0, 6, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0106 : BasePool := (.node gPool3p45_pool45Part0104
    gPool3p45_pool45Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0107 : BasePool := (.node gPool3p45_pool45Part0103
    gPool3p45_pool45Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0108 : BasePool := (.node gPool3p45_pool45Part0100
    gPool3p45_pool45Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0109 : BasePool := (.leaf ⟨((-5311, 3950, -3298), (5102,
    3425, -4114), (-670, -5230,
    -5185)), 1, 2, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0110 : BasePool := (.leaf ⟨((-3103, -4310, -5146),
    (-1450,
    -5105, 5150), (-6554, 3170,
    1297)), 3, 3, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0111 : BasePool := (.node gPool3p45_pool45Part0109
    gPool3p45_pool45Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0112 : BasePool := (.leaf ⟨((-4495, 2590, -5270), (5858,
    1519, -4250), (-406,
    -6758, -2975)), 4, 1, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0113 : BasePool := (.leaf ⟨((-335, 2270, -7030), (6914,
    2575, 502), (2602, -6550,
    -2239)), 4, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0114 : BasePool := (.node gPool3p45_pool45Part0112
    gPool3p45_pool45Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0115 : BasePool := (.node gPool3p45_pool45Part0111
    gPool3p45_pool45Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0116 : BasePool := (.leaf ⟨((-2639, 3590, -5902), (6902,
    1105, -2414),
    (-290, -6370, -3745)), 4, 2, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0117 : BasePool := (.leaf ⟨((-1105, -6530, -3290), (2414,
    2815, -6398),
    (6902, -2030, 1711)), 4, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0118 : BasePool := (.node gPool3p45_pool45Part0116
    gPool3p45_pool45Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0119 : BasePool := (.leaf ⟨((-2305, -4010, 5770), (890,
    5857, 4426),
    (-6970, 2074, -1343)), 4, 5, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0120 : BasePool := (.leaf ⟨((2465, -4118, 5626), (-170,
    -6001, -4318),
    (6970, 1310, -2095)), 4, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0121 : BasePool := (.node gPool3p45_pool45Part0119
    gPool3p45_pool45Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0122 : BasePool := (.node gPool3p45_pool45Part0118
    gPool3p45_pool45Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0123 : BasePool := (.node gPool3p45_pool45Part0115
    gPool3p45_pool45Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0124 : BasePool := (.node gPool3p45_pool45Part0108
    gPool3p45_pool45Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0125 : BasePool := (.node gPool3p45_pool45Part0093
    gPool3p45_pool45Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0126 : BasePool := (.node gPool3p45_pool45Part0062
    gPool3p45_pool45Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0127 : BasePool := (.leaf ⟨((-2465, -4930, 4930), (-6230,
    3905, 790), (-3130, -3890, -5455)), 3, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0128 : BasePool := (.leaf ⟨((1681, 7058, -1430), (6610,
    -2095, -2570), (-2858, -694, -6785)), 3, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0129 : BasePool := (.node gPool3p45_pool45Part0127
    gPool3p45_pool45Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0130 : BasePool := (.leaf ⟨((4587, -5580, -1584), (-684,
    1485, -7212), (5760, 4620, 405)), 0, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0131 : BasePool := (.leaf ⟨((4053, -4896, -3780), (-2160,
    -5355, 4620), (-5796, -1428, -4365)), 0, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0132 : BasePool := (.node gPool3p45_pool45Part0130
    gPool3p45_pool45Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0133 : BasePool := (.node gPool3p45_pool45Part0129
    gPool3p45_pool45Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0134 : BasePool := (.leaf ⟨((51, -468, 7380), (6732,
    -3051,
    -240), (3060, 6720, 405)), 0, 4, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0135 : BasePool := (.leaf ⟨((3775, 106, 6358), (-4730,
    -4895, 2890), (4250, -5542, -2431)), 1, 5, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0136 : BasePool := (.node gPool3p45_pool45Part0134
    gPool3p45_pool45Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0137 : BasePool := (.leaf ⟨((-7135, 698, 1814), (-1930,
    -3361, -6298), (230, -6550, 3425)), 1, 5, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0138 : BasePool := (.leaf ⟨((-4495, -2030, 5510), (4334,
    3535, 4838), (-3962, 6170, -959)), 3, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0139 : BasePool := (.node gPool3p45_pool45Part0137
    gPool3p45_pool45Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0140 : BasePool := (.node gPool3p45_pool45Part0136
    gPool3p45_pool45Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0141 : BasePool := (.node gPool3p45_pool45Part0133
    gPool3p45_pool45Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0142 : BasePool := (.leaf ⟨((-4465, -5570, -1930), (-446,
    -2095, 7078), (-5878, 4390, 929)), 3, 3,
    12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0143 : BasePool := (.leaf ⟨((-5615, -1822, 4454), (4030,
    -5521, 2822), (2630, 4570, 5185)), 4, 5, 4,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0144 : BasePool := (.node gPool3p45_pool45Part0142
    gPool3p45_pool45Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0145 : BasePool := (.leaf ⟨((-5215, 2974, 4318), (3230,
    -2975, 5950), (4130, 6082, 799)), 4, 6, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0146 : BasePool := (.leaf ⟨((5355, -5100, 0), (-780,
    -819,
    7308), (-5040, -5292, -1131)), 0, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0147 : BasePool := (.node gPool3p45_pool45Part0145
    gPool3p45_pool45Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0148 : BasePool := (.node gPool3p45_pool45Part0144
    gPool3p45_pool45Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0149 : BasePool := (.leaf ⟨((-3535, 2030, 6170), (4334,
    -4495, 3962), (4838, 5510, 959)), 1, 2, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0150 : BasePool := (.leaf ⟨((1343, 7174, 1190), (7126,
    -1057, -1670), (-1450, 1450, -7105)), 3, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0151 : BasePool := (.node gPool3p45_pool45Part0149
    gPool3p45_pool45Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0152 : BasePool := (.leaf ⟨((-4945, -5306, -1442), (2870,
    -4145, 5410), (-4690, 3058, 4831)), 4, 6, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0153 : BasePool := (.leaf ⟨((2465, 170, 6970), (-4930,
    -5185, 1870), (4930, -5270, -1615)), 2, 0, 0,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0154 : BasePool := (.node gPool3p45_pool45Part0152
    gPool3p45_pool45Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0155 : BasePool := (.node gPool3p45_pool45Part0151
    gPool3p45_pool45Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0156 : BasePool := (.node gPool3p45_pool45Part0148
    gPool3p45_pool45Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0157 : BasePool := (.node gPool3p45_pool45Part0141
    gPool3p45_pool45Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0158 : BasePool := (.leaf ⟨((5355, -4896, -1428), (4080,
    5355, -3060),
    (3060, 1428, 6579)), 0, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0159 : BasePool := (.leaf ⟨((-2465, -4046, -5678), (4930,
    3247, -4454), (4930,
    -5270, 1615)), 1, 5, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0160 : BasePool := (.node gPool3p45_pool45Part0158
    gPool3p45_pool45Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0161 : BasePool := (.leaf ⟨((6545, 1870, -2890), (3298,
    -5185, 4114), (-986,
    -4930, -5423)), 3, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0162 : BasePool := (.leaf ⟨((4495, -406, -5858), (2030,
    -6815, 2030), (-5510,
    -2842, -4031)), 3, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0163 : BasePool := (.node gPool3p45_pool45Part0161
    gPool3p45_pool45Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0164 : BasePool := (.node gPool3p45_pool45Part0160
    gPool3p45_pool45Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0165 : BasePool := (.leaf ⟨((527, 986, 7310), (6970,
    -2465,
    -170),
    (2414, 6902, -1105)), 1, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0166 : BasePool := (.leaf ⟨((6239, -3502, -1870), (3298,
    6511, -1190), (2210,
    170, 7055)), 1, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0167 : BasePool := (.node gPool3p45_pool45Part0165
    gPool3p45_pool45Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0168 : BasePool := (.leaf ⟨((4255, -5630, -2210), (5930,
    4415, 170), (1190,
    -1870, 7055)), 1, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0169 : BasePool := (.leaf ⟨((-2015, -3170, 6370), (-1430,
    -6305, -3590), (6970,
    -2210, 1105)), 1, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0170 : BasePool := (.node gPool3p45_pool45Part0168
    gPool3p45_pool45Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0171 : BasePool := (.node gPool3p45_pool45Part0167
    gPool3p45_pool45Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0172 : BasePool := (.node gPool3p45_pool45Part0164
    gPool3p45_pool45Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0173 : BasePool := (.leaf ⟨((5185, -5230, -670), (170,
    1105, -7310), (5270, 5110, 895)), 4, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0174 : BasePool := (.leaf ⟨((4495, 3190, 4930), (5390,
    -4705,
    -1870), (2330, 4730, -5185)), 1, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0175 : BasePool := (.node gPool3p45_pool45Part0173
    gPool3p45_pool45Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0176 : BasePool := (.leaf ⟨((2255, 4970, -4990), (-5570,
    4465, 1930), (4310, 3170, 5105)), 1, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0177 : BasePool := (.leaf ⟨((-5185, 4930, 1870), (2330,
    4495,
    -5390), (-4730, -3190, -4705)), 4, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0178 : BasePool := (.node gPool3p45_pool45Part0176
    gPool3p45_pool45Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0179 : BasePool := (.node gPool3p45_pool45Part0175
    gPool3p45_pool45Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0180 : BasePool := (.leaf ⟨((4275, 1980, -5700),
    (1188, -7125, -1584), (-5916, 0, -4437)), 0, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0181 : BasePool := (.leaf ⟨((-4275, -1980, -5700),
    (6012, -1995, -3816), (-516, -6840, 2763)), 0, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0182 : BasePool := (.node gPool3p45_pool45Part0180
    gPool3p45_pool45Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0183 : BasePool := (.leaf ⟨((-4145, 2410,
    -5630), (-5410, 1745, 4730), (2870, 6770, 785)), 1, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0184 : BasePool := (.leaf ⟨((981, 4608, -5700),
    (-1008, 5781, 4500), (7260, 180, 1395)), 0, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0185 : BasePool := (.node gPool3p45_pool45Part0183
    gPool3p45_pool45Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0186 : BasePool := (.node gPool3p45_pool45Part0182
    gPool3p45_pool45Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0187 : BasePool := (.node gPool3p45_pool45Part0179
    gPool3p45_pool45Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0188 : BasePool := (.node gPool3p45_pool45Part0172
    gPool3p45_pool45Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0189 : BasePool := (.node gPool3p45_pool45Part0157
    gPool3p45_pool45Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0190 : BasePool := (.leaf ⟨((693, 2724, -6840), (-7260,
    1395, -180), (1224, 6732, 2805)), 0, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0191 : BasePool := (.leaf ⟨((-4131, -408, -6120), (5592,
    2781, -3960), (2520, -6840, -1245)), 0, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0192 : BasePool := (.node gPool3p45_pool45Part0190
    gPool3p45_pool45Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0193 : BasePool := (.leaf ⟨((4971, 1260, 5328), (-180,
    -7155, 1860), (5472, -1380, -4779)), 0, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0194 : BasePool := (.leaf ⟨((1941, -5760, -4212), (-6480,
    405, -3540), (2988, 4620, -4941)), 0, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0195 : BasePool := (.node gPool3p45_pool45Part0193
    gPool3p45_pool45Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0196 : BasePool := (.node gPool3p45_pool45Part0192
    gPool3p45_pool45Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0197 : BasePool := (.leaf ⟨((5643, 180, -4776), (-3276,
    -5235, -4068), (-3480, 5220, -3915)), 0, 2, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0198 : BasePool := (.leaf ⟨((1293, 5076, 5220), (4500,
    -4725, 3480), (5724, 2568, -3915)), 0, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0199 : BasePool := (.node gPool3p45_pool45Part0197
    gPool3p45_pool45Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0200 : BasePool := (.leaf ⟨((-1077, -6264, -3780),
    (-1080,
    3915, -6180), (7236, -348, -1485)), 0, 4, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0201 : BasePool := (.leaf ⟨((3915, 2568, 5724), (3480,
    4725,
    -4500), (-5220, 5076, 1293)), 0, 5, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0202 : BasePool := (.node gPool3p45_pool45Part0200
    gPool3p45_pool45Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0203 : BasePool := (.node gPool3p45_pool45Part0199
    gPool3p45_pool45Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0204 : BasePool := (.node gPool3p45_pool45Part0196
    gPool3p45_pool45Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0205 : BasePool := (.leaf ⟨((2325, -1728, 6804), (6480,
    3285, -1380), (-2700, 6396, 2547)),
    0, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0206 : BasePool := (.leaf ⟨((1105, -5950, -4250), (-950,
    4145, -6050), (7250, 1450, -145)), 3, 0,
    15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0207 : BasePool := (.node gPool3p45_pool45Part0205
    gPool3p45_pool45Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0208 : BasePool := (.leaf ⟨((1105, 170, 7310), (1330,
    7265,
    -370), (-7190, 1370, 1055)), 4, 0, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0209 : BasePool := (.leaf ⟨((-387, 6840, 2784), (6984,
    1245,
    -2088), (-2400, 2520, -6525)), 0, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0210 : BasePool := (.node gPool3p45_pool45Part0208
    gPool3p45_pool45Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0211 : BasePool := (.node gPool3p45_pool45Part0207
    gPool3p45_pool45Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0212 : BasePool := (.leaf ⟨((3789, -2700, -5748), (-180,
    6645, -3240), (6348, 1800, 3339)), 0, 2,
    15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0213 : BasePool := (.leaf ⟨((693, -2724, 6840), (7260,
    1395,
    -180), (-1224, 6732, 2805)), 0, 4, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0214 : BasePool := (.node gPool3p45_pool45Part0212
    gPool3p45_pool45Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0215 : BasePool := (.leaf ⟨((-2781, -5592, -3960), (408,
    4131, -6120), (6840, -2520, -1245)), 0, 4,
    8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0216 : BasePool := (.leaf ⟨((3051, -468, 6720), (6732,
    -51,
    -3060), (240, 7380, 405)), 0, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0217 : BasePool := (.node gPool3p45_pool45Part0215
    gPool3p45_pool45Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0218 : BasePool := (.node gPool3p45_pool45Part0214
    gPool3p45_pool45Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0219 : BasePool := (.node gPool3p45_pool45Part0211
    gPool3p45_pool45Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0220 : BasePool := (.node gPool3p45_pool45Part0204
    gPool3p45_pool45Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0221 : BasePool := (.leaf ⟨((-4437, -4284, -4080),
    (-5220,
    435, 5220), (-2784, 6012,
    -3285)), 0, 4, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0222 : BasePool := (.leaf ⟨((3775, -4250, -4730), (-1882,
    -6001, 3890), (-6074, -782,
    -4145)), 1, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0223 : BasePool := (.node gPool3p45_pool45Part0221
    gPool3p45_pool45Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0224 : BasePool := (.leaf ⟨((2305, -2210, 6670), (-5042,
    4369, 3190), (-4894,
    -5542, -145)), 1, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0225 : BasePool := (.leaf ⟨((1727, 86, 7190), (-5914,
    4223,
    1370), (-4090, -6070,
    1055)), 1, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0226 : BasePool := (.node gPool3p45_pool45Part0224
    gPool3p45_pool45Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0227 : BasePool := (.node gPool3p45_pool45Part0223
    gPool3p45_pool45Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0228 : BasePool := (.leaf ⟨((2111, -6202, -3430), (-1610,
    -3905, 6070),
    (-6902, -986, -2465)), 1, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0229 : BasePool := (.leaf ⟨((5537, -4234, -2470), (-3034,
    -5887, 3290),
    (-3850, -1450, -6145)), 1, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0230 : BasePool := (.node gPool3p45_pool45Part0228
    gPool3p45_pool45Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0231 : BasePool := (.leaf ⟨((3311, -3802, -5410), (-1670,
    -6335,
    3430), (-6398, -314, -3695)), 1, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0232 : BasePool := (.leaf ⟨((-5249, 4618, 2410), (3190,
    145,
    6670),
    (4118, 5774, -2095)), 1, 1, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0233 : BasePool := (.node gPool3p45_pool45Part0231
    gPool3p45_pool45Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0234 : BasePool := (.node gPool3p45_pool45Part0230
    gPool3p45_pool45Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0235 : BasePool := (.node gPool3p45_pool45Part0227
    gPool3p45_pool45Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0236 : BasePool := (.leaf ⟨((1105, -170, -7310),
    (7226, -1105, 1118), (-1118, -7310, 1)), 1, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0237 : BasePool := (.leaf ⟨((-2801, 5950, 3382), (1618,
    -2975, 6574), (6650, 3230, -175)), 1, 2, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0238 : BasePool := (.node gPool3p45_pool45Part0236
    gPool3p45_pool45Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0239 : BasePool := (.leaf ⟨((-3263, 6550, 1066), (170,
    -1105, 7310), (6634, 3250, 337)), 1, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0240 : BasePool := (.leaf ⟨((6593, -2410, -2326), (2630,
    545,
    6890), (-2074, -6970, 1343)), 1, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0241 : BasePool := (.node gPool3p45_pool45Part0239
    gPool3p45_pool45Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0242 : BasePool := (.node gPool3p45_pool45Part0238
    gPool3p45_pool45Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0243 : BasePool := (.leaf ⟨((1777, 5350, 4786),
    (-1930, 5105, -4990), (-6914, -50, 2623)), 1, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0244 : BasePool := (.leaf ⟨((-2975, 1270, -6650),
    (6154, 3535, -2078), (2822, -6370, -2479)), 1, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0245 : BasePool := (.node gPool3p45_pool45Part0243
    gPool3p45_pool45Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0246 : BasePool := (.leaf ⟨((-161, 2650,
    -6902), (6698, 2975, 986), (3130, -6230, -2465)), 1, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0247 : BasePool := (.leaf ⟨((145, 6670, 3190),
    (-4894, -2305, 5042), (5542, -2210, 4369)), 1, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0248 : BasePool := (.node gPool3p45_pool45Part0246
    gPool3p45_pool45Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0249 : BasePool := (.node gPool3p45_pool45Part0245
    gPool3p45_pool45Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0250 : BasePool := (.node gPool3p45_pool45Part0242
    gPool3p45_pool45Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0251 : BasePool := (.node gPool3p45_pool45Part0235
    gPool3p45_pool45Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0252 : BasePool := (.node gPool3p45_pool45Part0220
    gPool3p45_pool45Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0253 : BasePool := (.node gPool3p45_pool45Part0189
    gPool3p45_pool45Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0254 : BasePool := (.node gPool3p45_pool45Part0126
    gPool3p45_pool45Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0255 : BasePool := (.leaf ⟨((4303, 2050, -5654), (-3410,
    -4895, -4370), (-4954, 5150,
    -1903)), 1, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0256 : BasePool := (.leaf ⟨((-2639, -3590, 5902), (-6902,
    1105, -2414), (290, -6370,
    -3745)), 1, 3, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0257 : BasePool := (.node gPool3p45_pool45Part0255
    gPool3p45_pool45Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0258 : BasePool := (.leaf ⟨((671, -4510, 5822), (-5822,
    -3905, -2354), (4510,
    -4370, -3905)), 1, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0259 : BasePool := (.leaf ⟨((-2255, -5570, -4310), (6974,
    -1135, -2182), (982,
    -4730, 5599)), 1, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0260 : BasePool := (.node gPool3p45_pool45Part0258
    gPool3p45_pool45Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0261 : BasePool := (.node gPool3p45_pool45Part0257
    gPool3p45_pool45Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0262 : BasePool := (.leaf ⟨((-1105, -1330, 7190), (-5746,
    4655,
    -22), (-4522, -5590, -1729)), 1, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0263 : BasePool := (.leaf ⟨((-6305, -1010, 3730), (-3662,
    3841,
    -5150), (-1234, -6238, -3775)), 1, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0264 : BasePool := (.node gPool3p45_pool45Part0262
    gPool3p45_pool45Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0265 : BasePool := (.leaf ⟨((4975, -2750, -4730), (638,
    6641, -3190), (5434, 1738, 4705)), 1, 4, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0266 : BasePool := (.leaf ⟨((-401, -1682, -7190), (5710,
    4495,
    -1370), (4682, -5626, 1055)), 1, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0267 : BasePool := (.node gPool3p45_pool45Part0265
    gPool3p45_pool45Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0268 : BasePool := (.node gPool3p45_pool45Part0264
    gPool3p45_pool45Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0269 : BasePool := (.node gPool3p45_pool45Part0261
    gPool3p45_pool45Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0270 : BasePool := (.leaf ⟨((1937, 2834,
    -6550), (1534, 6463, 3250), (6970, -2210, 1105)), 1, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0271 : BasePool := (.leaf ⟨((-3295, 782, -6574),
    (-6610, -799, 3218), (-370, 7310, 1055)), 1, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0272 : BasePool := (.node gPool3p45_pool45Part0270
    gPool3p45_pool45Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0273 : BasePool := (.leaf ⟨((2095, 5626, 4318),
    (-6970, 2465, 170), (-1310, -4118, 6001)), 1, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0274 : BasePool := (.leaf ⟨((895, 3850, 6250), (-5110,
    4847, -2254), (-5270, -4046, 3247)), 1, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0275 : BasePool := (.node gPool3p45_pool45Part0273
    gPool3p45_pool45Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0276 : BasePool := (.node gPool3p45_pool45Part0272
    gPool3p45_pool45Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0277 : BasePool := (.leaf ⟨((-3295, -2206,
    6242), (6530, 65, 3470), (-1090, 7058, 1919)), 1, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0278 : BasePool := (.leaf ⟨((-5425, -442, 5006),
    (-3850, -4369, -4558), (3230, -5950, 2975)), 1, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0279 : BasePool := (.node gPool3p45_pool45Part0277
    gPool3p45_pool45Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0280 : BasePool := (.leaf ⟨((6815, -406,
    -2842), (2870, 785, 6770), (-70, -7342, 881)), 1, 6, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0281 : BasePool := (.leaf ⟨((7055, -1666, -1462),
    (2030, 6815, 2030), (890, -2338, 6959)), 1, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0282 : BasePool := (.node gPool3p45_pool45Part0280
    gPool3p45_pool45Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0283 : BasePool := (.node gPool3p45_pool45Part0279
    gPool3p45_pool45Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0284 : BasePool := (.node gPool3p45_pool45Part0276
    gPool3p45_pool45Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0285 : BasePool := (.node gPool3p45_pool45Part0269
    gPool3p45_pool45Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0286 : BasePool := (.leaf ⟨((6719, -2158, -2210), (2210,
    7055, -170), (2158, -506, 7055)), 2, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0287 : BasePool := (.leaf ⟨((1841,
    -6562, -2870), (-50, -2975, 6770), (-7162, -1666, -785)), 2, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0288 : BasePool := (.node gPool3p45_pool45Part0286
    gPool3p45_pool45Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0289 : BasePool := (.leaf ⟨((-1903, -4954, -5150),
    (-5654,
    4303, -2050), (4370, 3410, -4895)), 2, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0290 : BasePool := (.leaf ⟨((3569, 2942, 5770), (670,
    6385,
    -3670), (-6442, 2294, 2815)), 2, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0291 : BasePool := (.node gPool3p45_pool45Part0289
    gPool3p45_pool45Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0292 : BasePool := (.node gPool3p45_pool45Part0288
    gPool3p45_pool45Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0293 : BasePool := (.leaf ⟨((-5839, -502, 4510), (2630,
    5615, 4030), (-3698, 4786, -4255)), 2, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0294 : BasePool := (.leaf ⟨((1601, -6082, -3890), (5710,
    3505, -3130), (4418, -2326, 5455)), 2, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0295 : BasePool := (.node gPool3p45_pool45Part0293
    gPool3p45_pool45Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0296 : BasePool := (.leaf ⟨((-2975, 5950, 3230), (-1618,
    2801, -6650), (-6574, -3382, 175)), 2, 1, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0297 : BasePool := (.leaf ⟨((5311, -5102, -670), (-3950,
    -3425, -5230), (3298, 4114, -5185)), 2, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0298 : BasePool := (.node gPool3p45_pool45Part0296
    gPool3p45_pool45Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0299 : BasePool := (.node gPool3p45_pool45Part0295
    gPool3p45_pool45Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0300 : BasePool := (.node gPool3p45_pool45Part0292
    gPool3p45_pool45Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0301 : BasePool := (.leaf ⟨((3281, -1342, 6490), (-1870,
    -7135, -530), (6358, -1406,
    -3505)), 2, 1, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0302 : BasePool := (.leaf ⟨((1615, 1870, -6970), (-5678,
    -4079, -2410), (-4454, 5878,
    545)), 2, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0303 : BasePool := (.node gPool3p45_pool45Part0301
    gPool3p45_pool45Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0304 : BasePool := (.leaf ⟨((-161, 2650, 6902), (6698,
    2975,
    -986), (-3130, 6230,
    -2465)), 2, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0305 : BasePool := (.leaf ⟨((-7295, -230, 1190), (-554,
    -5825, -4522), (1078, -4550,
    5729)), 2, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0306 : BasePool := (.node gPool3p45_pool45Part0304
    gPool3p45_pool45Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0307 : BasePool := (.node gPool3p45_pool45Part0303
    gPool3p45_pool45Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0308 : BasePool := (.leaf ⟨((-271, 4730, -5678), (2822,
    -5185, -4454),
    (-6830, -2330, -1615)), 2, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0309 : BasePool := (.leaf ⟨((-65, -3470, 6530), (-4094,
    5455, 2858),
    (-6158, -3590, -1969)), 2, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0310 : BasePool := (.node gPool3p45_pool45Part0308
    gPool3p45_pool45Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0311 : BasePool := (.leaf ⟨((5825, 2270, -3950), (2546,
    3695,
    5878), (3778, -5990, 2129)), 2, 2, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0312 : BasePool := (.leaf ⟨((-2465, -2030, -6670),
    (-5474,
    4945,
    518), (4318, 5110, -3151)), 2, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0313 : BasePool := (.node gPool3p45_pool45Part0311
    gPool3p45_pool45Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0314 : BasePool := (.node gPool3p45_pool45Part0310
    gPool3p45_pool45Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0315 : BasePool := (.node gPool3p45_pool45Part0307
    gPool3p45_pool45Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0316 : BasePool := (.node gPool3p45_pool45Part0300
    gPool3p45_pool45Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0317 : BasePool := (.node gPool3p45_pool45Part0285
    gPool3p45_pool45Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0318 : BasePool := (.leaf ⟨((2465, -6970, -170), (5626,
    2095, -4318), (4118, 1310, 6001)), 2, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0319 : BasePool := (.leaf ⟨((-671,
    6970, 2378), (2378, 2465, -6554), (-6970, 170, -2465)), 2, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0320 : BasePool := (.node gPool3p45_pool45Part0318
    gPool3p45_pool45Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0321 : BasePool := (.leaf ⟨((3905,
    -4930, -3890), (-3106, 2465, -6242), (5458, 4930, -769)), 2, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0322 : BasePool := (.leaf ⟨((895, -5270,
    -5110), (-5446, 2975, -4022), (4922, 4250, -3521)), 2, 3, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0323 : BasePool := (.node gPool3p45_pool45Part0321
    gPool3p45_pool45Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0324 : BasePool := (.node gPool3p45_pool45Part0320
    gPool3p45_pool45Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0325 : BasePool := (.leaf ⟨((2273, -1450, 6886), (7030,
    145,
    -2290), (314, 7250, 1423)), 2, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0326 : BasePool := (.leaf ⟨((4705,
    -4730, -3190), (5434, 4975, 638), (1738, -2750, 6641)), 2, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0327 : BasePool := (.node gPool3p45_pool45Part0325
    gPool3p45_pool45Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0328 : BasePool := (.leaf ⟨((-3535,
    2030, -6170), (4334, -4495, -3962), (-4838, -5510, 959)), 2, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0329 : BasePool := (.leaf ⟨((1711, -6230,
    -3598), (6902, 2465, -986), (2030, -3130, 6385)), 2, 3, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0330 : BasePool := (.node gPool3p45_pool45Part0328
    gPool3p45_pool45Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0331 : BasePool := (.node gPool3p45_pool45Part0327
    gPool3p45_pool45Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0332 : BasePool := (.node gPool3p45_pool45Part0324
    gPool3p45_pool45Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0333 : BasePool := (.leaf ⟨((-4913, 3430, 4334), (5270,
    4655, 2290), (-1666, 4610, -5537)), 2, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0334 : BasePool := (.leaf ⟨((6959, -1462, -2030), (890,
    7055, -2030), (2338, 1666, 6815)), 2, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0335 : BasePool := (.node gPool3p45_pool45Part0333
    gPool3p45_pool45Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0336 : BasePool := (.leaf ⟨((4495, 3190, -4930), (2662,
    -6641, -1870), (-5234, -638, -5185)), 2, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0337 : BasePool := (.leaf ⟨((5665, -4370, -1870), (2462,
    209, 6970), (-4066, -5962, 1615)), 2, 4, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0338 : BasePool := (.node gPool3p45_pool45Part0336
    gPool3p45_pool45Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0339 : BasePool := (.node gPool3p45_pool45Part0335
    gPool3p45_pool45Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0340 : BasePool := (.leaf ⟨((4223, -5914, -1370), (86,
    1727,
    -7190), (6070, 4090, 1055)), 2, 4, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0341 : BasePool := (.leaf ⟨((2609, 638, -6890), (-6910,
    -145, -2630), (-362, 7366, 545)), 2, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0342 : BasePool := (.node gPool3p45_pool45Part0340
    gPool3p45_pool45Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0343 : BasePool := (.leaf ⟨((1343, -2074, 6970), (-2326,
    6593, 2410), (-6890, -2630, 545)), 2, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0344 : BasePool := (.leaf ⟨((2689, 898, 6830), (-1090,
    7295,
    -530), (-6802, -814, 2785)), 2, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0345 : BasePool := (.node gPool3p45_pool45Part0343
    gPool3p45_pool45Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0346 : BasePool := (.node gPool3p45_pool45Part0342
    gPool3p45_pool45Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0347 : BasePool := (.node gPool3p45_pool45Part0339
    gPool3p45_pool45Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0348 : BasePool := (.node gPool3p45_pool45Part0332
    gPool3p45_pool45Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0349 : BasePool := (.leaf ⟨((383, 1406, -7250), (-2606,
    -6767, -1450), (-6910, 2630, 145)),
    2, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0350 : BasePool := (.leaf ⟨((4255, -1190, 5930), (5830,
    2737, -3634), (-1610, 6766, 2513)), 2, 5,
    2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0351 : BasePool := (.node gPool3p45_pool45Part0349
    gPool3p45_pool45Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0352 : BasePool := (.leaf ⟨((1615, -7106, -1258), (-1630,
    -1615, 7030), (-7030, -1258, -1919)),
    2, 5, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0353 : BasePool := (.leaf ⟨((2465, 986, -6902), (-3430,
    6545, -290), (6070, 3298, 2639)), 2, 5, 3,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0354 : BasePool := (.node gPool3p45_pool45Part0352
    gPool3p45_pool45Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0355 : BasePool := (.node gPool3p45_pool45Part0351
    gPool3p45_pool45Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0356 : BasePool := (.leaf ⟨((625, -7358, -394), (-5150,
    -719, 5258), (-5270, -170, -5185)),
    2, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0357 : BasePool := (.leaf ⟨((4145, 5306, 3058), (2870,
    -4945, 4690), (5410, -1442, -4831)), 2, 5, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0358 : BasePool := (.node gPool3p45_pool45Part0356
    gPool3p45_pool45Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0359 : BasePool := (.leaf ⟨((-545, -4130, 6110), (7090,
    1393, 1574), (-2030, 5974, 3857)), 2, 5, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0360 : BasePool := (.leaf ⟨((895, 3430, -6490), (-6250,
    -3073, -2486), (-3850, 5786, 2527)), 2, 6, 6,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0361 : BasePool := (.node gPool3p45_pool45Part0359
    gPool3p45_pool45Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0362 : BasePool := (.node gPool3p45_pool45Part0358
    gPool3p45_pool45Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0363 : BasePool := (.node gPool3p45_pool45Part0355
    gPool3p45_pool45Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0364 : BasePool := (.leaf ⟨((-3295, -370, 6610), (-1090,
    7313, -134), (-6530, -1034,
    -3313)), 2, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0365 : BasePool := (.leaf ⟨((1105, -7190, -1330), (-4250,
    463, -6034), (5950, 1666,
    -4063)), 2, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0366 : BasePool := (.node gPool3p45_pool45Part0364
    gPool3p45_pool45Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0367 : BasePool := (.leaf ⟨((-5423, 986, 4930), (5014,
    527,
    5410), (370, 7310,
    -1055)), 3, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0368 : BasePool := (.leaf ⟨((-2015, -6970, -1430),
    (-6358,
    2431, -2890), (3194, 442,
    -6655)), 3, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0369 : BasePool := (.node gPool3p45_pool45Part0367
    gPool3p45_pool45Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0370 : BasePool := (.node gPool3p45_pool45Part0366
    gPool3p45_pool45Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0371 : BasePool := (.leaf ⟨((-6335, 1670, 3430), (3802,
    3311, 5410),
    (-314, 6398, -3695)), 3, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0372 : BasePool := (.leaf ⟨((-527, 2414, 6970), (5986,
    4223,
    -1010), (-4310,
    5570, -2255)), 3, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0373 : BasePool := (.node gPool3p45_pool45Part0371
    gPool3p45_pool45Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0374 : BasePool := (.leaf ⟨((-5423, 986, 4930), (4486,
    4223,
    4090), (-2270,
    5990, -3695)), 3, 1, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0375 : BasePool := (.leaf ⟨((-799, 4318, -5950), (-2750,
    5375, 4270), (6818, 2674,
    1025)), 3, 1, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0376 : BasePool := (.node gPool3p45_pool45Part0374
    gPool3p45_pool45Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0377 : BasePool := (.node gPool3p45_pool45Part0373
    gPool3p45_pool45Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0378 : BasePool := (.node gPool3p45_pool45Part0370
    gPool3p45_pool45Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0379 : BasePool := (.node gPool3p45_pool45Part0363
    gPool3p45_pool45Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0380 : BasePool := (.node gPool3p45_pool45Part0348
    gPool3p45_pool45Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0381 : BasePool := (.node gPool3p45_pool45Part0317
    gPool3p45_pool45Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0382 : BasePool := (.leaf ⟨((-2639, -5902,
    -3590), (-290, -3745, 6370), (-6902, 2414, 1105)), 3, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0383 : BasePool := (.leaf ⟨((-2575, 6550, 2270),
    (-502, 2239, -7030), (-6914, -2602, -335)), 3, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0384 : BasePool := (.node gPool3p45_pool45Part0382
    gPool3p45_pool45Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0385 : BasePool := (.leaf ⟨((6239, 3502,
    -1870), (1870, -5665, -4370), (-3502, 3214, -5665)), 3, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0386 : BasePool := (.leaf ⟨((2737, 1190,
    6766), (-230, 7295, -1190), (-6866, 230, 2737)), 3, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0387 : BasePool := (.node gPool3p45_pool45Part0385
    gPool3p45_pool45Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0388 : BasePool := (.node gPool3p45_pool45Part0384
    gPool3p45_pool45Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0389 : BasePool := (.leaf ⟨((-4561,
    -1190, -5698), (-2198, 7055, 286), (5390, 1870, -4705)), 3, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0390 : BasePool := (.leaf ⟨((-1457, 590,
    -7226), (-7250, -145, 1450), (-26, 7370, 607)), 3, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0391 : BasePool := (.node gPool3p45_pool45Part0389
    gPool3p45_pool45Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0392 : BasePool := (.leaf ⟨((-4063, 1330,
    -6034), (-5950, 1105, 4250), (1666, 7190, 463)), 3, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0393 : BasePool := (.leaf ⟨((-4097, 5930, 1654),
    (-170, -2095, 7090), (6154, 3890, 1297)), 3, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0394 : BasePool := (.node gPool3p45_pool45Part0392
    gPool3p45_pool45Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0395 : BasePool := (.node gPool3p45_pool45Part0391
    gPool3p45_pool45Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0396 : BasePool := (.node gPool3p45_pool45Part0388
    gPool3p45_pool45Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0397 : BasePool := (.leaf ⟨((1793, 70, -7174), (-4970,
    5345,
    -1190), (5174, 5110, 1343)), 3, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0398 : BasePool := (.leaf ⟨((-1871,
    -2290, 6778), (-2878, 6655, 1454), (-6550, -2270, -2575)), 3, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0399 : BasePool := (.node gPool3p45_pool45Part0397
    gPool3p45_pool45Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0400 : BasePool := (.leaf ⟨((2017, -2410, 6694), (7030,
    1745, -1490), (-1094, 6770, 2767)), 3, 3, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0401 : BasePool := (.leaf ⟨((-607, 1450, 7226), (7370,
    145,
    590), (-26, 7250, -1457)), 3, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0402 : BasePool := (.node gPool3p45_pool45Part0400
    gPool3p45_pool45Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0403 : BasePool := (.node gPool3p45_pool45Part0399
    gPool3p45_pool45Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0404 : BasePool := (.leaf ⟨((1871, -1370, 7022), (-3722,
    -6385, -254), (6110, -3470, -2305)), 3, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0405 : BasePool := (.leaf ⟨((-4369, 3190, 5042), (5542,
    -145, 4894), (2210, 6670, -2305)), 3, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0406 : BasePool := (.node gPool3p45_pool45Part0404
    gPool3p45_pool45Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0407 : BasePool := (.leaf ⟨((-671, 2378, 6970), (6970,
    2465,
    -170), (-2378, 6554, -2465)), 3, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0408 : BasePool := (.leaf ⟨((-6655, 2890, 1430), (-442,
    2431, -6970), (-3194, -6358, -2015)), 3, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0409 : BasePool := (.node gPool3p45_pool45Part0407
    gPool3p45_pool45Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0410 : BasePool := (.node gPool3p45_pool45Part0406
    gPool3p45_pool45Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0411 : BasePool := (.node gPool3p45_pool45Part0403
    gPool3p45_pool45Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0412 : BasePool := (.node gPool3p45_pool45Part0396
    gPool3p45_pool45Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0413 : BasePool := (.leaf ⟨((1055, 5410, -4930), (2402,
    -4961, -4930), (-6914, -898,
    -2465)), 3, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0414 : BasePool := (.leaf ⟨((5249, -1682, -4930), (-530,
    -7135, 1870), (-5182, -974,
    -5185)), 3, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0415 : BasePool := (.node gPool3p45_pool45Part0413
    gPool3p45_pool45Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0416 : BasePool := (.leaf ⟨((-335, -3970, -6230), (2402,
    5839, -3850), (6986,
    -2198, 1025)), 3, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0417 : BasePool := (.leaf ⟨((-3199, -5018, -4390), (2650,
    -5425, 4270), (-6118, 274,
    4145)), 3, 4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0418 : BasePool := (.node gPool3p45_pool45Part0416
    gPool3p45_pool45Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0419 : BasePool := (.node gPool3p45_pool45Part0415
    gPool3p45_pool45Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0420 : BasePool := (.leaf ⟨((-5263, -3866, 3470), (-5066,
    4913, -2210),
    (-1150, -3950, -6145)), 3, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0421 : BasePool := (.leaf ⟨((6433, -1294, -3410), (-1694,
    -7183, -470),
    (-3230, 1190, -6545)), 3, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0422 : BasePool := (.node gPool3p45_pool45Part0420
    gPool3p45_pool45Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0423 : BasePool := (.leaf ⟨((-4097, -1654, -5930), (6154,
    -1297,
    -3890), (-170, -7090, 2095)), 3, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0424 : BasePool := (.leaf ⟨((-1105, -4250, -5950), (7190,
    463,
    -1666), (1330, -6034, 4063)), 3, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0425 : BasePool := (.node gPool3p45_pool45Part0423
    gPool3p45_pool45Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0426 : BasePool := (.node gPool3p45_pool45Part0422
    gPool3p45_pool45Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0427 : BasePool := (.node gPool3p45_pool45Part0419
    gPool3p45_pool45Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0428 : BasePool := (.leaf ⟨((385, -6538,
    -3434), (7370, 559, -238), (470, -3410, 6545)), 3, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0429 : BasePool := (.leaf ⟨((2015, 6358, 3194),
    (-6970, 2431, -442), (-1430, -2890, 6655)), 3, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0430 : BasePool := (.node gPool3p45_pool45Part0428
    gPool3p45_pool45Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0431 : BasePool := (.leaf ⟨((5185, 2822, -4454),
    (4730, 271, 5678), (2330, -6830, -1615)), 3, 5, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0432 : BasePool := (.leaf ⟨((-2095, -3890, 5930), (7090,
    -1297, 1654), (170, 6154, 4097)), 3, 5, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0433 : BasePool := (.node gPool3p45_pool45Part0431
    gPool3p45_pool45Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0434 : BasePool := (.node gPool3p45_pool45Part0430
    gPool3p45_pool45Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0435 : BasePool := (.leaf ⟨((545, 3934, -6238),
    (4130, -5345, -3010), (-6110, -3262, -2591)), 3, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0436 : BasePool := (.leaf ⟨((-2975, 5006, 4558),
    (-3230, -5425, 3850), (5950, -442, 4369)), 3, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0437 : BasePool := (.node gPool3p45_pool45Part0435
    gPool3p45_pool45Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0438 : BasePool := (.leaf ⟨((-5185, -3782,
    3674), (-5270, 3551, -3782), (170, -5270, -5185)), 3, 5, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0439 : BasePool := (.leaf ⟨((7105, -1798,
    -986), (1190, 6511, -3298), (1670, 3010, 6545)), 3, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0440 : BasePool := (.node gPool3p45_pool45Part0438
    gPool3p45_pool45Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0441 : BasePool := (.node gPool3p45_pool45Part0437
    gPool3p45_pool45Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0442 : BasePool := (.node gPool3p45_pool45Part0434
    gPool3p45_pool45Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0443 : BasePool := (.node gPool3p45_pool45Part0427
    gPool3p45_pool45Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0444 : BasePool := (.node gPool3p45_pool45Part0412
    gPool3p45_pool45Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0445 : BasePool := (.leaf ⟨((-1855, 682, -7126), (4010,
    -5999, -1618), (-5930, -4270, 1135)), 3, 6, 13,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0446 : BasePool := (.leaf ⟨((4705, -3190, -4730), (4730,
    -1247, 5546), (-3190, -6554, 1247)), 3, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0447 : BasePool := (.node gPool3p45_pool45Part0445
    gPool3p45_pool45Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0448 : BasePool := (.leaf ⟨((-6895, 406, 2642), (-2330,
    -4495, -5390), (1310, -5858, 4319)), 3, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0449 : BasePool := (.leaf ⟨((1615, 6602, 2914), (5270,
    961,
    -5098), (-4930, 3190, -4495)), 3, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0450 : BasePool := (.node gPool3p45_pool45Part0448
    gPool3p45_pool45Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0451 : BasePool := (.node gPool3p45_pool45Part0447
    gPool3p45_pool45Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0452 : BasePool := (.leaf ⟨((5713, -1666, -4390), (4466,
    4063, 4270), (1450, -5950, 4145)), 4, 1,
    2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0453 : BasePool := (.leaf ⟨((-2095, 7090, -170), (-6782,
    -1951, 2210), (2074, 782, 7055)), 4, 1, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0454 : BasePool := (.node gPool3p45_pool45Part0452
    gPool3p45_pool45Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0455 : BasePool := (.leaf ⟨((-5441, 4262, 2630), (-4790,
    -3295, -4570), (-1462, -5066, 5185)), 4, 1, 8,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0456 : BasePool := (.leaf ⟨((4193, -6026, -890), (5974,
    3857, 2030), (-1190, -1870, 7055)), 4, 1, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0457 : BasePool := (.node gPool3p45_pool45Part0455
    gPool3p45_pool45Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0458 : BasePool := (.node gPool3p45_pool45Part0454
    gPool3p45_pool45Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0459 : BasePool := (.node gPool3p45_pool45Part0451
    gPool3p45_pool45Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0460 : BasePool := (.leaf ⟨((799, 782, 7310), (-1010,
    7295,
    -670), (-7282, -926,
    895)), 4, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0461 : BasePool := (.leaf ⟨((2191, -6910, -1462), (6962,
    1855, 1666), (-1190, -1870,
    7055)), 4, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0462 : BasePool := (.node gPool3p45_pool45Part0460
    gPool3p45_pool45Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0463 : BasePool := (.leaf ⟨((145, -6670, -3190), (4894,
    -2305, 5042), (-5542,
    -2210, 4369)), 4, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0464 : BasePool := (.leaf ⟨((-2095, -5570, 4390), (-446,
    -4465, -5878), (7078,
    -1930, 929)), 4, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0465 : BasePool := (.node gPool3p45_pool45Part0463
    gPool3p45_pool45Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0466 : BasePool := (.node gPool3p45_pool45Part0462
    gPool3p45_pool45Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0467 : BasePool := (.leaf ⟨((-2801, -5950, -3382),
    (-1618,
    -2975,
    6574), (-6650, 3230, -175)), 4, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0468 : BasePool := (.leaf ⟨((3151, -5110, -4318), (518,
    4945, -5474),
    (6670, 2030, 2465)), 4, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0469 : BasePool := (.node gPool3p45_pool45Part0467
    gPool3p45_pool45Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0470 : BasePool := (.leaf ⟨((-545, 2030, -7090), (-2254,
    -6815,
    -1778), (-7022, 2030, 1121)), 4, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0471 : BasePool := (.leaf ⟨((3631, 4010, 5042), (-6442,
    2305, 2806),
    (-50, -5770, 4625)), 4, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0472 : BasePool := (.node gPool3p45_pool45Part0470
    gPool3p45_pool45Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0473 : BasePool := (.node gPool3p45_pool45Part0469
    gPool3p45_pool45Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0474 : BasePool := (.node gPool3p45_pool45Part0466
    gPool3p45_pool45Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0475 : BasePool := (.node gPool3p45_pool45Part0459
    gPool3p45_pool45Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0476 : BasePool := (.leaf ⟨((-5375, 4730,
    1850), (5066, 5185, 1462), (-362, 2330, -7009)), 4, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0477 : BasePool := (.leaf ⟨((671, 3850, -6278),
    (7322, -1025, 154), (-790, -6230, -3905)), 4, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0478 : BasePool := (.node gPool3p45_pool45Part0476
    gPool3p45_pool45Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0479 : BasePool := (.leaf ⟨((-527, -1150,
    7286), (-7310, -895, -670), (986, -7250, -1073)), 4, 3, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0480 : BasePool := (.leaf ⟨((4655, 1330, 5590),
    (1630, 6593, -2926), (-5510, 3074, 3857)), 4, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0481 : BasePool := (.node gPool3p45_pool45Part0479
    gPool3p45_pool45Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0482 : BasePool := (.node gPool3p45_pool45Part0478
    gPool3p45_pool45Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0483 : BasePool := (.leaf ⟨((-5105,
    -1450, 5150), (-4250, 5423, -2686), (-3250, -4814, -4577)), 4, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0484 : BasePool := (.leaf ⟨((-1265, 2,
    7286), (-4030, -6161, -698), (6070, -4090, 1055)), 4, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0485 : BasePool := (.node gPool3p45_pool45Part0483
    gPool3p45_pool45Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0486 : BasePool := (.leaf ⟨((-5185,
    -2078, 4846), (4930, -4321, 3422), (1870, 5630, 4415)), 4, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0487 : BasePool := (.leaf ⟨((5887, -1450,
    -4234), (-290, -7105, 2030), (-4466, -1450, -5713)), 4, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0488 : BasePool := (.node gPool3p45_pool45Part0486
    gPool3p45_pool45Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0489 : BasePool := (.node gPool3p45_pool45Part0485
    gPool3p45_pool45Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0490 : BasePool := (.node gPool3p45_pool45Part0482
    gPool3p45_pool45Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0491 : BasePool := (.leaf ⟨((5215, 4130, -3230), (4970,
    -5345, 1190), (-1670, -3010, -6545)), 3, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0492 : BasePool := (.leaf ⟨((4495, 2030, -5510), (1370,
    6385, 3470), (5710, -3130, 3505)), 3, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0493 : BasePool := (.node gPool3p45_pool45Part0491
    gPool3p45_pool45Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0494 : BasePool := (.leaf ⟨((-6385, 3130, -2030), (3470,
    3505, -5510), (-1370, -5710, -4495)), 4, 0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0495 : BasePool := (.leaf ⟨((-2997, 5220, -4296), (5796,
    -435, -4572), (-3480, -5220, -3915)), 0, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0496 : BasePool := (.node gPool3p45_pool45Part0494
    gPool3p45_pool45Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0497 : BasePool := (.node gPool3p45_pool45Part0493
    gPool3p45_pool45Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0498 : BasePool := (.leaf ⟨((-2997, -5220, 4296), (-5796,
    -435, -4572), (3480, -5220, -3915)), 0, 3, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0499 : BasePool := (.leaf ⟨((1245, 504, 7272), (3960,
    6147,
    -1104), (-6120, 4080, 765)), 0, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0500 : BasePool := (.node gPool3p45_pool45Part0498
    gPool3p45_pool45Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0501 : BasePool := (.leaf ⟨((6645, 2484, 2088), (-3060,
    3213, 5916), (1080, -6180, 3915)), 0, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0502 : BasePool := (.leaf ⟨((-1995, -3816, -6012), (6840,
    -2763, -516), (-1980, -5700, 4275)), 0, 6, 16,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0503 : BasePool := (.node gPool3p45_pool45Part0501
    gPool3p45_pool45Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0504 : BasePool := (.node gPool3p45_pool45Part0500
    gPool3p45_pool45Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0505 : BasePool := (.node gPool3p45_pool45Part0497
    gPool3p45_pool45Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0506 : BasePool := (.node gPool3p45_pool45Part0490
    gPool3p45_pool45Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0507 : BasePool := (.node gPool3p45_pool45Part0475
    gPool3p45_pool45Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0508 : BasePool := (.node gPool3p45_pool45Part0444
    gPool3p45_pool45Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0509 : BasePool := (.node gPool3p45_pool45Part0381
    gPool3p45_pool45Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p45_pool45Part0510 : BasePool := (.node gPool3p45_pool45Part0254
    gPool3p45_pool45Part0509)

/-- Generated certificate root. -/
noncomputable def pool45 : BasePool := gPool3p45_pool45Part0510

theorem pool45_ok : poolValid 17 29 dirs17 dirs29 pool45 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
