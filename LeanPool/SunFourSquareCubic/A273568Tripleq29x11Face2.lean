/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x11 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x11f2` for the tripleq29x11face2 case. -/
noncomputable def q29x11f2_part_0000 : Tree := (.leaf [o29x8304, o29x9796,
    o29x9804, o29x8299])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0001 : Tree := (.leaf [o29x8304,o29x9796,o29x9748,o29x8299])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0002 : Tree := (.leaf [o29x9844,o29x8679])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0003 : Tree := (.leaf [o29x9844,o29x8679])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0004 : Tree := (.split [o29x8258, o29x8261, o29x10166,
    o29x9805,
    o29x9817, o29x9786, o29x8295, o29x8296, o29x8339, o29x9802] q29x11f2_part_0000
    q29x11f2_part_0001 q29x11f2_part_0002 q29x11f2_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0005 : Tree := (.leaf [o29x8258,
   o29x8295, o29x8296, o29x9748, o29x8299, o29x8729])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0006 : Tree := (.leaf
    [o29x8230,o29x9748,o29x8679,o29x9833,o29x8299,o29x8729])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0007 : Tree := (.leaf
    [o29x9748,o29x8679,o29x9833,o29x8694,o29x8299,o29x8729])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0008 : Tree := (.leaf
    [o29x8258,o29x9805,o29x8295,o29x8296,o29x9748,o29x8299,o29x9802])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0009 : Tree := (.split [o29x8261, o29x8304, o29x10131,
    o29x8617, o29x9786, o29x8682] q29x11f2_part_0005 q29x11f2_part_0006 q29x11f2_part_0007
    q29x11f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0010 : Tree := (.leaf [o29x8258, o29x8296, o29x8679,
    o29x9833, o29x8339])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0011 : Tree := (.leaf
    [o29x8304,o29x10131,o29x10122,o29x8679,o29x9833])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0012 : Tree := (.leaf [o29x8421,o29x8296,o29x8679,o29x9833])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0013 : Tree := (.leaf [o29x9894,o29x8421,o29x8296,o29x8679])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0014 : Tree := (.split [o29x8710, o29x9897, o29x9982,
    o29x9805, o29x9817, o29x10167, o29x10041, o29x9786] q29x11f2_part_0010 q29x11f2_part_0011
    q29x11f2_part_0012 q29x11f2_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0015 : Tree := (.leaf [o29x9894, o29x8261])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0016 : Tree := (.leaf [o29x8261,o29x9817,o29x8339])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0017 : Tree := (.leaf [o29x9894,o29x9897,o29x8653])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0018 : Tree := (.leaf [o29x9894,o29x9913,o29x8653])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0019 : Tree := (.split [o29x8710, o29x8421, o29x8258,
    o29x9982, o29x9805, o29x10041, o29x8295, o29x8296,
   o29x9844, o29x8679, o29x9802] q29x11f2_part_0015 q29x11f2_part_0016 q29x11f2_part_0017
    q29x11f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0020 : Tree := (.split [o29x8637, o29x9740, o29x8227,
    o29x9772, o29x9773, o29x8257, o29x9774, o29x9741, o29x9895,
    o29x8259, o29x9776, o29x9779, o29x9780, o29x8262, o29x8229, o29x9742, o29x9743, o29x8450,
    o29x9745, o29x8233, o29x9797, o29x9821, o29x8352, o29x9798, o29x9785, o29x8269, o29x9960,
    o29x8290, o29x9789, o29x9753, o29x8242, o29x8248, o29x9842, o29x8438, o29x9792, o29x9761,
    o29x9841, o29x8321, o29x9765, o29x9768] q29x11f2_part_0004 q29x11f2_part_0009 q29x11f2_part_0014
    q29x11f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0021 : Tree := (.leaf [o29x8324])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0022 : Tree := (.leaf [o29x8324,o29x8686])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0023 : Tree := (.leaf [o29x9982,o29x10039])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0024 : Tree := (.leaf [o29x9982])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0025 : Tree := (.split [o29x8637, o29x8227, o29x8259,
   o29x8262, o29x8304, o29x9787, o29x9748, o29x9789, o29x8242, o29x8299, o29x8438, o29x8321]
    q29x11f2_part_0021 q29x11f2_part_0022 q29x11f2_part_0023 q29x11f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0026 : Tree := (.leaf [o29x8227, o29x8259, o29x8262,
   o29x9810, o29x9835, o29x8324, o29x8438, o29x8321])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0027 : Tree := (.leaf
    [o29x8227,o29x10170,o29x10171,o29x8872])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0028 : Tree := (.leaf
    [o29x10170,o29x10171,o29x8872,o29x8472])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0029 : Tree := (.leaf
    [o29x8637,o29x8227,o29x8259,o29x8262,o29x9978,o29x8438,o29x8321])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0030 : Tree := (.split [o29x10020, o29x9899, o29x8304,
    o29x9827, o29x8677, o29x9787, o29x9748, o29x9789,
   o29x10169, o29x8242, o29x8686, o29x8299, o29x10039] q29x11f2_part_0026 q29x11f2_part_0027
    q29x11f2_part_0028 q29x11f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0031 : Tree := (.leaf [o29x8227, o29x8262, o29x9982,
    o29x9789, o29x8694, o29x8299])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0032 : Tree := (.leaf
    [o29x10170,o29x8872,o29x10104,o29x8299,o29x8567])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0033 : Tree := (.leaf
    [o29x10170,o29x10172,o29x10041,o29x8682,o29x8567])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0034 : Tree := (.leaf
    [o29x8262,o29x9982,o29x10172,o29x10041,o29x9789,o29x8694])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0035 : Tree := (.split [o29x8637, o29x10171, o29x9897,
    o29x8304, o29x8472, o29x8677, o29x9787, o29x9978,
   o29x10039] q29x11f2_part_0031 q29x11f2_part_0032 q29x11f2_part_0033 q29x11f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0036 : Tree := (.leaf [o29x8259, o29x8304])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0037 : Tree := (.leaf
    [o29x8259,o29x8304,o29x9787,o29x8299,o29x10039])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0038 : Tree := (.leaf [o29x10171,o29x8304,o29x10172])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0039 : Tree := (.leaf [o29x8259,o29x10172,o29x9842])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0040 : Tree := (.split [o29x8637, o29x8227, o29x9897,
    o29x8262, o29x9982, o29x10041, o29x9978, o29x9789,
   o29x8694, o29x8438, o29x8321] q29x11f2_part_0036 q29x11f2_part_0037 q29x11f2_part_0038
    q29x11f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0041 : Tree := (.split [o29x8710, o29x9834, o29x9740,
    o29x8257, o29x9774, o29x9741, o29x8228, o29x10035,
   o29x9776, o29x9779, o29x9780, o29x8229, o29x10131, o29x9742, o29x8607, o29x9743, o29x9744,
   o29x8233, o29x8426, o29x9821, o29x9784, o29x9817, o29x8603, o29x9785, o29x8617, o29x8269,
   o29x9786, o29x10168, o29x8273, o29x9829, o29x8679, o29x8290, o29x9833, o29x9753, o29x8729,
   o29x8339, o29x8835, o29x9950, o29x9761, o29x9841] q29x11f2_part_0025 q29x11f2_part_0030
    q29x11f2_part_0035 q29x11f2_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0042 : Tree := (.leaf [o29x10131])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0043 : Tree := (.leaf [o29x10171,o29x10131])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0044 : Tree := (.leaf [o29x10171,o29x10131])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0045 : Tree := (.leaf [o29x9894,o29x9921])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0046 : Tree := (.split [o29x9740, o29x8227, o29x9774,
    o29x9776, o29x8262,
   o29x8607, o29x8713, o29x8233, o29x10168, o29x9747, o29x9856, o29x9789, o29x9833, o29x8337,
   o29x9842, o29x8438, o29x8390, o29x9841, o29x8321] q29x11f2_part_0042 q29x11f2_part_0043
    q29x11f2_part_0044 q29x11f2_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0047 : Tree := (.leaf [o29x8227,
   o29x8262, o29x8233])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0048 : Tree := (.leaf [o29x10170,o29x9787])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0049 : Tree := (.leaf [o29x10170])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0050 : Tree := (.leaf [o29x8227,o29x8262,o29x8778])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0051 : Tree := (.split [o29x9740, o29x10171, o29x9776,
    o29x8684, o29x10131, o29x8607, o29x9744, o29x8713,
   o29x8268, o29x9753, o29x8337, o29x10180, o29x10039, o29x8567, o29x9841] q29x11f2_part_0047
    q29x11f2_part_0048 q29x11f2_part_0049 q29x11f2_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0052 : Tree := (.leaf [o29x8268])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0053 : Tree := (.leaf [o29x8268])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0055 : Tree := (.leaf [o29x8268])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0056 : Tree := (.split [o29x9959,o29x8684,o29x8617]
    q29x11f2_part_0052 q29x11f2_part_0053 q29x11f2_part_0054 q29x11f2_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0058 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0059 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0060 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0061 : Tree := (.split [o29x9959,o29x9740,o29x8684,o29x8268]
    q29x11f2_part_0057 q29x11f2_part_0058 q29x11f2_part_0059 q29x11f2_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0062 : Tree := (.split [o29x8710, o29x8637, o29x9834,
    o29x8257, o29x8421, o29x9895, o29x10035, o29x9897,
   o29x9982, o29x8349, o29x10173, o29x10172, o29x9743, o29x8352, o29x10122, o29x9977, o29x9785,
   o29x8677, o29x10174, o29x8659, o29x10175, o29x10041, o29x8404, o29x9960, o29x10176, o29x9996,
   o29x10177, o29x8679, o29x10019, o29x8437, o29x10043, o29x8694, o29x10178, o29x10179, o29x8745,
   o29x8653, o29x9761, o29x8683] q29x11f2_part_0046 q29x11f2_part_0051 q29x11f2_part_0056
    q29x11f2_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0063 : Tree := (.leaf [o29x9745, o29x9916])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0064 : Tree := (.leaf [o29x10035,o29x8337])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0065 : Tree := (.leaf [o29x9896,o29x8337,o29x9916,o29x8691])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0066 : Tree := (.leaf
    [o29x9896,o29x8829,o29x9915,o29x9916,o29x9814])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0067 : Tree := (.split [o29x8258, o29x8259,
   o29x9776, o29x8690, o29x8233, o29x8294, o29x8296, o29x9913, o29x9802, o29x9921]
    q29x11f2_part_0063 q29x11f2_part_0064 q29x11f2_part_0065 q29x11f2_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0069 : Tree := (.leaf [o29x9833])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0070 : Tree := (.leaf [o29x9932])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0071 : Tree := (.leaf [o29x9932,o29x9916])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0072 : Tree := (.split [o29x10035, o29x8259, o29x9776,
    o29x10172, o29x8233, o29x10122, o29x8296, o29x9753,
   o29x8337, o29x9792, o29x9921] q29x11f2_part_0068 q29x11f2_part_0069 q29x11f2_part_0070
    q29x11f2_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0073 : Tree := (.leaf [o29x8832, o29x9913, o29x8343])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0074 : Tree := (.leaf [o29x8832,o29x8343])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0075 : Tree := (.leaf [o29x8444,o29x8684,o29x9913,o29x8343])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0076 : Tree := (.leaf [o29x8444,o29x9913,o29x8343])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0077 : Tree := (.split [o29x10035, o29x9896, o29x8294,
    o29x10122, o29x9932, o29x8739, o29x8296, o29x8337,
   o29x9916, o29x10179, o29x8745, o29x9921] q29x11f2_part_0073 q29x11f2_part_0074 q29x11f2_part_0075
    q29x11f2_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0078 : Tree := (.leaf [o29x8540, o29x8546, o29x8829,
   o29x9814])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0079 : Tree := (.leaf [o29x9932])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0080 : Tree := (.leaf [o29x8540,o29x8546,o29x9915])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0081 : Tree := (.leaf [o29x8540,o29x8546,o29x9915,o29x9814])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0082 : Tree := (.split [o29x9896, o29x8425, o29x8832,
    o29x8296, o29x8636, o29x9913, o29x9916, o29x8696,
   o29x10182, o29x8691, o29x8745, o29x9921, o29x8343] q29x11f2_part_0078 q29x11f2_part_0079
    q29x11f2_part_0080 q29x11f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0083 : Tree := (.split [o29x9836, o29x8637, o29x9740,
    o29x8227, o29x8257, o29x9774, o29x9894, o29x8421,
   o29x9741, o29x9895, o29x9897, o29x9780, o29x8262, o29x9742, o29x9743, o29x8427, o29x9805,
   o29x8352, o29x8386, o29x9785, o29x8447, o29x8448, o29x10181, o29x10041, o29x8269, o29x9907,
   o29x9844, o29x9960, o29x9996, o29x8679, o29x8277, o29x9789, o29x8437, o29x8248, o29x9842,
   o29x8438, o29x8653, o29x9761, o29x8778, o29x9841, o29x8321] q29x11f2_part_0067 q29x11f2_part_0072
    q29x11f2_part_0077 q29x11f2_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0084 : Tree := (.split [o29x9771, o29x8255, o29x8256,
    o29x9775, o29x9777, o29x9826, o29x9778,
    o29x8662, o29x10154, o29x8456, o29x10155, o29x9851, o29x10156, o29x10015, o29x8288, o29x8266,
    o29x9783, o29x8377, o29x8464, o29x9816, o29x8665, o29x8515, o29x10157, o29x8267, o29x8666,
    o29x8289, o29x8668, o29x10158, o29x8433, o29x9799, o29x10159, o29x10160, o29x9822, o29x10161,
    o29x9800, o29x9801, o29x8276, o29x8669, o29x9811, o29x8278, o29x10002, o29x10162, o29x8670,
    o29x8844, o29x9757, o29x10163, o29x9790, o29x8469, o29x10164, o29x8671, o29x8394, o29x8672,
    o29x8674, o29x8675, o29x8608, o29x8367, o29x10165, o29x8285, o29x8856, o29x8253]
    q29x11f2_part_0020 q29x11f2_part_0041 q29x11f2_part_0062 q29x11f2_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0085 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0086 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0087 : Tree := (.leaf [o29x10191,o29x10104,o29x8815])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0088 : Tree := (.leaf [o29x9783,o29x10104,o29x9831])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0089 : Tree := (.split [o29x9771, o29x9740, o29x8228,
    o29x9777, o29x9742, o29x10190, o29x9784, o29x8289,
   o29x9799, o29x9787, o29x9810, o29x8299, o29x9761] q29x11f2_part_0085 q29x11f2_part_0086
    q29x11f2_part_0087 q29x11f2_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0090 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0091 : Tree := (.leaf [o29x9777, o29x9742, o29x10190,
    o29x9784,
   o29x8289, o29x9787, o29x9757, o29x8815])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0092 : Tree := (.leaf
    [o29x9742,o29x8289,o29x9787,o29x8815,o29x9861,o29x8923])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0093 : Tree := (.leaf
    [o29x9897,o29x10097,o29x10192,o29x10123,o29x9861])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0094 : Tree := (.leaf
    [o29x9897,o29x9777,o29x9742,o29x9783,o29x8472,o29x8289,o29x9787,o29x8923])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0095 : Tree := (.split [o29x9771, o29x8574, o29x8510,
    o29x10191, o29x8363, o29x8589, o29x9799, o29x9810,
   o29x10037, o29x10104, o29x8299, o29x8932] q29x11f2_part_0091 q29x11f2_part_0092
    q29x11f2_part_0093 q29x11f2_part_0094)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0096 : Tree := (.leaf [o29x8472, o29x9831, o29x8299,
    o29x9761])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0097 : Tree := (.leaf [o29x10191,o29x8299])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0098 : Tree := (.leaf
    [o29x8574,o29x9897,o29x10191,o29x8472,o29x9810,o29x8694])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0099 : Tree := (.leaf
    [o29x9897,o29x8472,o29x9822,o29x8694,o29x8682])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0100 : Tree := (.split [o29x9771, o29x9740, o29x8228,
    o29x9777, o29x9742, o29x10190, o29x9783, o29x9784,
   o29x8289, o29x9799, o29x9787, o29x10104] q29x11f2_part_0096 q29x11f2_part_0097 q29x11f2_part_0098
    q29x11f2_part_0099)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0101 : Tree := (.split [o29x10035, o29x9775, o29x9826,
   o29x9778, o29x9899, o29x9779, o29x8445, o29x8304, o29x8456, o29x8607, o29x8872, o29x9743,
   o29x9851, o29x9744, o29x9821, o29x8351, o29x9827, o29x8377, o29x9817, o29x8515, o29x8666,
   o29x8268, o29x9800, o29x8273, o29x10188, o29x9801, o29x8678, o29x8290, o29x9753, o29x8337,
   o29x8844, o29x9819, o29x8469, o29x10189, o29x9792, o29x8835, o29x8601, o29x8358, o29x9950]
    q29x11f2_part_0089 q29x11f2_part_0090 q29x11f2_part_0095 q29x11f2_part_0100)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0102 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0103 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0104 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0105 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0106 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0107 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0108 : Tree := (.split [o29x9959, o29x9899, o29x9938,
    o29x8492, o29x10071, o29x10200, o29x10102, o29x8877,
   o29x10123] q29x11f2_part_0104 q29x11f2_part_0105 q29x11f2_part_0106 q29x11f2_part_0107)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0109 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0110 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0111 : Tree := (.leaf
    [o29x9771,o29x8492,o29x10071,o29x10200,o29x10102,o29x10123,o29x10098])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0112 : Tree := (.leaf
    [o29x9771,o29x8492,o29x10123,o29x10098])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0113 : Tree := (.split [o29x9899, o29x8684, o29x9938,
    o29x8510, o29x8377, o29x10201, o29x9799, o29x10159,
   o29x10188, o29x8308, o29x10202, o29x8695, o29x8469, o29x10203] q29x11f2_part_0109
    q29x11f2_part_0110 q29x11f2_part_0111 q29x11f2_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0114 : Tree := (.split [o29x10035, o29x8574, o29x9826,
    o29x9778, o29x9779, o29x8304, o29x8456, o29x8607,
   o29x8872, o29x10193, o29x9851, o29x9821, o29x8351, o29x9827, o29x10191, o29x8609, o29x10194,
   o29x8363, o29x8667, o29x9810, o29x9800, o29x8273, o29x8692, o29x10195, o29x8678, o29x10177,
   o29x8290, o29x10037, o29x10104, o29x8239, o29x10192, o29x9753, o29x8337, o29x8844, o29x10196,
   o29x10197, o29x8839, o29x10198, o29x10189, o29x9792, o29x10199, o29x8815, o29x9861, o29x8932,
   o29x8452] q29x11f2_part_0102 q29x11f2_part_0103 q29x11f2_part_0108 q29x11f2_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0115 : Tree := (.leaf [o29x9827, o29x9810, o29x10198])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0116 : Tree := (.leaf
    [o29x9959,o29x9810,o29x10102,o29x10198])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0117 : Tree := (.leaf [o29x9959,o29x8555,o29x8682])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0118 : Tree := (.leaf
    [o29x8421,o29x9783,o29x8472,o29x10198,o29x8682])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0119 : Tree := (.split [o29x10035, o29x9897, o29x9778,
    o29x8456, o29x8510, o29x10071, o29x10192,
   o29x10092, o29x10206, o29x10197, o29x8469, o29x8932] q29x11f2_part_0115 q29x11f2_part_0116
    q29x11f2_part_0117 q29x11f2_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0120 : Tree := (.leaf [o29x9778,
   o29x8456, o29x10200])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0121 : Tree := (.leaf [o29x9778,o29x8456,o29x10200])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0122 : Tree := (.leaf [o29x10200])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0123 : Tree := (.leaf [o29x9778,o29x8456])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0124 : Tree := (.split [o29x9959, o29x8555, o29x10071,
    o29x10192, o29x10206, o29x8682] q29x11f2_part_0120 q29x11f2_part_0121 q29x11f2_part_0122
    q29x11f2_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0125 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0129 : Tree := (.split
    [o29x9959,o29x8491,o29x8421,o29x8400,o29x10071,o29x8682] q29x11f2_part_0125 q29x11f2_part_0126
    q29x11f2_part_0127 q29x11f2_part_0128)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0130 : Tree := (.leaf [o29x9897, o29x9778, o29x8584,
    o29x8456, o29x9783,
   o29x10192])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0131 : Tree := (.leaf [o29x9959,o29x10192])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0132 : Tree := (.leaf [o29x9959,o29x8491])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0133 : Tree := (.leaf [o29x9959,o29x8491])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0134 : Tree := (.split [o29x8317, o29x8421, o29x10035,
    o29x8517, o29x8400, o29x8472, o29x10071, o29x8685,
   o29x10207, o29x8469, o29x8682] q29x11f2_part_0130 q29x11f2_part_0131 q29x11f2_part_0132
    q29x11f2_part_0133)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0135 : Tree := (.split [o29x9771, o29x8574, o29x8260,
    o29x9899, o29x9779, o29x8304, o29x9938, o29x8492,
   o29x8607, o29x10193, o29x10097, o29x10191, o29x8609, o29x8667, o29x8589, o29x8600, o29x10201,
   o29x10117, o29x9875, o29x9933, o29x9800, o29x9856, o29x8484, o29x8925, o29x10195, o29x9811,
   o29x10177, o29x8290, o29x10037, o29x10104, o29x8467, o29x10123, o29x8843, o29x10098,
   o29x10196, o29x8696, o29x8686, o29x8705, o29x10204, o29x10189, o29x10120, o29x9861, o29x10205,
   o29x8452] q29x11f2_part_0119 q29x11f2_part_0124 q29x11f2_part_0129 q29x11f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0136 : Tree := (.leaf [o29x9740,
   o29x9787, o29x9822])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0137 : Tree := (.leaf [o29x8574,o29x10097,o29x9787])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0138 : Tree := (.leaf [o29x8574,o29x10097,o29x8400])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0139 : Tree := (.leaf [o29x9740,o29x10097,o29x9822])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0140 : Tree := (.split [o29x8228,
   o29x9775, o29x9777, o29x9778, o29x8304, o29x8349, o29x10172, o29x10190, o29x9744, o29x9821,
   o29x9784, o29x8377, o29x8289, o29x10041, o29x8268, o29x8337, o29x8682] q29x11f2_part_0136
    q29x11f2_part_0137 q29x11f2_part_0138 q29x11f2_part_0139)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0141 : Tree := (.leaf [o29x9777,
   o29x9742, o29x8289, o29x9810, o29x8932])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0142 : Tree := (.leaf
    [o29x9810,o29x10192,o29x9861,o29x8932])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0143 : Tree := (.leaf
    [o29x8421,o29x8584,o29x8492,o29x10192,o29x8682,o29x9861,o29x8932])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0144 : Tree := (.leaf
    [o29x8421,o29x8293,o29x8584,o29x8400,o29x8682])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0145 : Tree := (.split [o29x9775, o29x8574, o29x9778,
    o29x8304, o29x8872, o29x10097, o29x9851, o29x9821,
   o29x10191, o29x8363, o29x8239, o29x8337, o29x10123, o29x8844, o29x10189] q29x11f2_part_0141
    q29x11f2_part_0142 q29x11f2_part_0143 q29x11f2_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0146 : Tree := (.leaf [o29x9959, o29x9778, o29x8304])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0147 : Tree := (.leaf
    [o29x9778,o29x8304,o29x8492,o29x9851,o29x10191,o29x10192,o29x9861])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0148 : Tree := (.leaf
    [o29x9959,o29x8304,o29x8492,o29x8697,o29x9884])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0149 : Tree := (.leaf
    [o29x9959,o29x8492,o29x8337,o29x9955,o29x8697])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0150 : Tree := (.split [o29x8421, o29x8574, o29x8584,
    o29x8517, o29x10097, o29x8400, o29x8609, o29x8667,
   o29x10032, o29x8619, o29x10117, o29x10123, o29x8685, o29x8696, o29x8682, o29x8705, o29x10205]
    q29x11f2_part_0146 q29x11f2_part_0147 q29x11f2_part_0148 q29x11f2_part_0149)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0151 : Tree := (.leaf [o29x9778, o29x8349, o29x8352,
    o29x8268])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0152 : Tree := (.leaf [o29x9778,o29x8239])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0153 : Tree := (.leaf [o29x10117,o29x8697])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0154 : Tree := (.leaf [o29x8349,o29x8352,o29x9752])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0155 : Tree := (.split [o29x9959, o29x8421, o29x9895,
    o29x8574, o29x9896, o29x8400, o29x8337, o29x8682] q29x11f2_part_0151 q29x11f2_part_0152
    q29x11f2_part_0153 q29x11f2_part_0154)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0156 : Tree := (.split [o29x9771, o29x10035, o29x9897,
    o29x8260, o29x9899, o29x8684, o29x9779, o29x8445,
   o29x9938, o29x8456, o29x8607, o29x9743, o29x8510, o29x9783, o29x8665, o29x8666, o29x8472,
   o29x9799, o29x9875, o29x9800, o29x9856, o29x8678, o29x10177, o29x10037, o29x10104, o29x8694,
   o29x8712, o29x10208, o29x8686, o29x8469, o29x9792, o29x8653, o29x9950] q29x11f2_part_0140
    q29x11f2_part_0145 q29x11f2_part_0150 q29x11f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0157 : Tree := (.split [o29x8710, o29x9834, o29x10170,
    o29x10171, o29x9741, o29x10020, o29x9776, o29x10131,
   o29x10155, o29x8713, o29x8232, o29x8845, o29x8426, o29x10183, o29x8499, o29x9903, o29x8267,
   o29x8500, o29x8677, o29x10175, o29x8617, o29x9983, o29x9786, o29x10168, o29x9978, o29x8568,
   o29x9934, o29x8612, o29x8276, o29x8693, o29x8679, o29x8437, o29x8502, o29x10162, o29x10184,
   o29x10185, o29x10178, o29x8722, o29x10180, o29x9791, o29x8729, o29x8699, o29x10186, o29x8441,
   o29x10187, o29x8606, o29x8926, o29x10039, o29x8567] q29x11f2_part_0101 q29x11f2_part_0114
    q29x11f2_part_0135 q29x11f2_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0158 : Tree := (.leaf [o29x9750])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0159 : Tree := (.leaf [o29x10117,o29x9884])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0160 : Tree := (.leaf [o29x8491,o29x8492,o29x9955])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0161 : Tree := (.leaf
    [o29x10117,o29x9750,o29x9916,o29x9884])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0162 : Tree := (.split [o29x8710,
   o29x10175, o29x8617, o29x8404, o29x8679, o29x8605, o29x10043, o29x10215] q29x11f2_part_0158
    q29x11f2_part_0159 q29x11f2_part_0160 q29x11f2_part_0161)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0163 : Tree := (.leaf [o29x8491])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0164 : Tree := (.leaf [o29x8491])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0165 : Tree := (.leaf [o29x8491])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0166 : Tree := (.leaf [o29x8491])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0167 : Tree := (.split [o29x8710, o29x8422, o29x8492,
    o29x10175, o29x8617, o29x10117, o29x8679, o29x9955,
   o29x9884] q29x11f2_part_0163 q29x11f2_part_0164 q29x11f2_part_0165 q29x11f2_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0168 : Tree := (.leaf [o29x8710])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0169 : Tree := (.leaf [o29x8710])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0170 : Tree := (.leaf [o29x10021,o29x8719])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0171 : Tree := (.leaf [o29x8710])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0172 : Tree := (.split [o29x8491, o29x8397, o29x8422,
    o29x8574, o29x8425, o29x9868, o29x10131, o29x8492,
   o29x10036, o29x8482, o29x10175, o29x8617, o29x9876, o29x8612, o29x10216, o29x9955, o29x8844,
   o29x9768, o29x10125] q29x11f2_part_0168 q29x11f2_part_0169 q29x11f2_part_0170 q29x11f2_part_0171)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0173 : Tree := (.leaf [o29x10175])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0174 : Tree := (.leaf [o29x8492])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0175 : Tree := (.leaf [o29x8492])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0176 : Tree := (.leaf [o29x8492])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0177 : Tree := (.split [o29x8710, o29x8491, o29x8422,
    o29x8425, o29x9906, o29x10132, o29x8605, o29x9955,
   o29x9916] q29x11f2_part_0173 q29x11f2_part_0174 q29x11f2_part_0175 q29x11f2_part_0176)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0178 : Tree := (.split [o29x8257, o29x9897,
   o29x8260, o29x8456, o29x8819, o29x9743, o29x8586, o29x8472, o29x8448, o29x8677, o29x8659,
   o29x9904, o29x8619, o29x9944, o29x9800, o29x8511, o29x10212, o29x8591, o29x8437, o29x8469,
   o29x8708, o29x8608, o29x8620, o29x10213, o29x9956, o29x8709, o29x10214] q29x11f2_part_0162
    q29x11f2_part_0167 q29x11f2_part_0172 q29x11f2_part_0177)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0179 : Tree := (.leaf [o29x8710])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0180 : Tree := (.leaf [o29x8710])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0181 : Tree := (.leaf [o29x10054,o29x10185,o29x10134])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0182 : Tree := (.leaf [o29x8710])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0183 : Tree := (.split [o29x8257, o29x9741,
   o29x8260, o29x10155, o29x8591, o29x8679] q29x11f2_part_0179 q29x11f2_part_0180 q29x11f2_part_0181
    q29x11f2_part_0182)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0184 : Tree := (.leaf [o29x9741,
   o29x8260, o29x10219, o29x10220])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0185 : Tree := (.leaf
    [o29x10219,o29x10220,o29x10221,o29x10191,o29x8878,o29x9766,o29x10222])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0186 : Tree := (.leaf
    [o29x10021,o29x8556,o29x10220,o29x10056,o29x8591,o29x8878])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0187 : Tree := (.leaf [o29x8260,o29x10021,o29x8591])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0188 : Tree := (.split [o29x8257, o29x10155, o29x10054,
    o29x10185, o29x10218, o29x10134] q29x11f2_part_0184 q29x11f2_part_0185 q29x11f2_part_0186
    q29x11f2_part_0187)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0189 : Tree := (.leaf [o29x8257, o29x8260, o29x8609,
    o29x10218])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0190 : Tree := (.leaf
    [o29x8257,o29x10155,o29x10220,o29x10218])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0191 : Tree := (.leaf [o29x8425,o29x8609,o29x8518,o29x8625])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0192 : Tree := (.leaf [o29x8257,o29x8422,o29x8425])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0193 : Tree := (.split [o29x10021, o29x9868, o29x10054,
    o29x10056, o29x8591, o29x9970, o29x10223, o29x10134] q29x11f2_part_0189 q29x11f2_part_0190
    q29x11f2_part_0191 q29x11f2_part_0192)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0194 : Tree := (.leaf [o29x10021, o29x8529,
   o29x8608, o29x9768])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0195 : Tree := (.leaf [o29x10021,o29x10185,o29x10134])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0196 : Tree := (.leaf
    [o29x10021,o29x8529,o29x9970,o29x10134])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0197 : Tree := (.leaf [o29x10021,o29x8529,o29x8608])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0198 : Tree := (.split [o29x8257, o29x8422, o29x8260,
    o29x8619, o29x8591] q29x11f2_part_0194 q29x11f2_part_0195 q29x11f2_part_0196 q29x11f2_part_0197)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0199 : Tree := (.split [o29x8491, o29x8397, o29x8574,
    o29x8503, o29x9779, o29x10131, o29x8492, o29x8611,
   o29x10036, o29x8266, o29x10217, o29x8482, o29x8472, o29x8603, o29x9904, o29x10175, o29x8617,
   o29x9944, o29x9800, o29x8715, o29x8612, o29x10130, o29x10104, o29x9955, o29x8843, o29x10066,
   o29x9791, o29x8620, o29x9956, o29x8709, o29x8723, o29x10125] q29x11f2_part_0183
    q29x11f2_part_0188 q29x11f2_part_0193 q29x11f2_part_0198)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0200 : Tree := (.leaf [o29x9965, o29x8260, o29x9800,
    o29x8608, o29x10134,
   o29x9976])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0201 : Tree := (.leaf
    [o29x8260,o29x8518,o29x9800,o29x9970,o29x10134])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0202 : Tree := (.leaf
    [o29x9965,o29x10056,o29x8518,o29x9906,o29x9970,o29x10134,o29x9976])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0203 : Tree := (.leaf
    [o29x9965,o29x8260,o29x8518,o29x10132,o29x9970,o29x8608,o29x9976])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0204 : Tree := (.split [o29x8257, o29x8422, o29x8424,
    o29x9779, o29x8529, o29x10175,
   o29x8625, o29x8709, o29x8723] q29x11f2_part_0200 q29x11f2_part_0201 q29x11f2_part_0202
    q29x11f2_part_0203)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0205 : Tree := (.leaf [o29x8257,
   o29x8422, o29x8529])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0206 : Tree := (.leaf [o29x8422])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0207 : Tree := (.leaf [o29x8422,o29x8529])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0208 : Tree := (.leaf [o29x8422,o29x8529,o29x9976])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0209 : Tree := (.split [o29x9779, o29x8587, o29x8609,
    o29x10056, o29x10175, o29x8518, o29x9906, o29x9800,
   o29x8625, o29x9970, o29x10223, o29x10094, o29x8709, o29x8723, o29x10134] q29x11f2_part_0205
    q29x11f2_part_0206 q29x11f2_part_0207 q29x11f2_part_0208)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0210 : Tree := (.leaf [o29x9965])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0211 : Tree := (.leaf [o29x8784,o29x8890,o29x10223])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0212 : Tree := (.leaf [o29x8478,o29x8784])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0213 : Tree := (.leaf [o29x9965])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0214 : Tree := (.split [o29x8422, o29x9867, o29x9779,
    o29x8529, o29x8609, o29x10116, o29x10056, o29x10175,
   o29x8518, o29x9906, o29x8625, o29x9970, o29x8723, o29x10134, o29x9976] q29x11f2_part_0210
    q29x11f2_part_0211 q29x11f2_part_0212 q29x11f2_part_0213)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0215 : Tree := (.leaf [o29x8257, o29x8663,
   o29x10175])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0216 : Tree := (.leaf [o29x8609,o29x10175,o29x8723])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0217 : Tree := (.leaf [o29x8609,o29x8723])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0218 : Tree := (.leaf [o29x8609])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0219 : Tree := (.split [o29x8422, o29x8424, o29x9965,
    o29x8529, o29x8448, o29x10056, o29x8518, o29x9906,
   o29x10132, o29x8625, o29x9970, o29x8691, o29x10124, o29x9976] q29x11f2_part_0215
    q29x11f2_part_0216 q29x11f2_part_0217 q29x11f2_part_0218)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0220 : Tree := (.split [o29x8491, o29x8397, o29x8574,
    o29x8425, o29x8503, o29x10021, o29x9868, o29x10131,
   o29x8492, o29x8456, o29x8611, o29x10036, o29x8482, o29x8603, o29x9904, o29x8617, o29x8619,
   o29x9944, o29x8719, o29x8715, o29x8612, o29x8621, o29x10130, o29x8591, o29x9955, o29x8620,
   o29x10121, o29x10125] q29x11f2_part_0204 q29x11f2_part_0209 q29x11f2_part_0214
    q29x11f2_part_0219)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0221 : Tree := (.leaf [o29x8710])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0222 : Tree := (.leaf [o29x8710])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0223 : Tree := (.leaf [o29x8625,o29x10125])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0224 : Tree := (.leaf [o29x8710])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0225 : Tree := (.split [o29x9894,
   o29x8260, o29x8605, o29x9970, o29x8691, o29x9956, o29x9768] q29x11f2_part_0221 q29x11f2_part_0222
    q29x11f2_part_0223 q29x11f2_part_0224)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0226 : Tree := (.leaf [o29x8677, o29x10175, o29x8617,
    o29x9800, o29x9970])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0227 : Tree := (.leaf
    [o29x10175,o29x8617,o29x9800,o29x8715])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0228 : Tree := (.leaf
    [o29x10175,o29x8617,o29x8715,o29x8625,o29x9970])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0229 : Tree := (.leaf [o29x8625,o29x9970,o29x8691,o29x9768])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0230 : Tree := (.split [o29x8260, o29x10021, o29x10131,
    o29x8482, o29x8605, o29x9956, o29x10125] q29x11f2_part_0226 q29x11f2_part_0227
    q29x11f2_part_0228 q29x11f2_part_0229)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0231 : Tree := (.leaf [o29x8260, o29x8518, o29x9956])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0232 : Tree := (.leaf
    [o29x8260,o29x10131,o29x8518,o29x8617,o29x8715,o29x8612])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0233 : Tree := (.leaf [o29x10131,o29x8518,o29x10127])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0234 : Tree := (.leaf [o29x8518])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0235 : Tree := (.split [o29x10021, o29x8482, o29x8605,
    o29x8625, o29x9970, o29x8691, o29x10125] q29x11f2_part_0231 q29x11f2_part_0232
    q29x11f2_part_0233 q29x11f2_part_0234)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0236 : Tree := (.leaf [o29x8260,o29x9768])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0237 : Tree := (.leaf
    [o29x8260,o29x10021,o29x9768,o29x10125])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0238 : Tree := (.leaf [o29x10021,o29x8518,o29x10125])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0239 : Tree := (.leaf [o29x9874,o29x9768])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0240 : Tree := (.split
    [o29x9894,o29x8605,o29x8625,o29x9970,o29x8691,o29x9956] q29x11f2_part_0236 q29x11f2_part_0237
    q29x11f2_part_0238 q29x11f2_part_0239)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0241 : Tree := (.split [o29x8491, o29x8257, o29x8397,
    o29x8422, o29x8424, o29x9965, o29x8425, o29x8492,
   o29x8456, o29x8819, o29x8663, o29x10036, o29x8529, o29x8472, o29x9872, o29x8448, o29x9904,
   o29x9906, o29x8619, o29x9876, o29x9944, o29x8719, o29x8511, o29x10132, o29x8435, o29x8591,
   o29x10058, o29x9831, o29x9955, o29x8608, o29x8620, o29x8709, o29x9976] q29x11f2_part_0225
    q29x11f2_part_0230 q29x11f2_part_0235 q29x11f2_part_0240)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0242 : Tree := (.split [o29x9959, o29x9771, o29x9834,
    o29x8255, o29x8256, o29x8421, o29x10035, o29x9775,
   o29x10020, o29x9776, o29x9896, o29x8584, o29x9899, o29x8684, o29x8517, o29x8607, o29x8426,
   o29x8400, o29x10032, o29x8401, o29x8600, o29x10040, o29x9932, o29x9799, o29x9877, o29x8693,
   o29x8678, o29x10177, o29x10209, o29x10123, o29x8685, o29x8694, o29x8697, o29x8686, o29x10210,
   o29x8682, o29x8699, o29x9820, o29x10211, o29x8700, o29x8701] q29x11f2_part_0178
    q29x11f2_part_0199 q29x11f2_part_0220 q29x11f2_part_0241)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0243 : Tree := (.leaf [o29x9816, o29x9814])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0244 : Tree := (.leaf [o29x8444])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0245 : Tree := (.leaf [o29x8444])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0246 : Tree := (.leaf [o29x8642])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0247 : Tree := (.split [o29x9774, o29x8540, o29x8546,
    o29x8832, o29x8520, o29x8636,
   o29x9915, o29x10182, o29x9790, o29x8343] q29x11f2_part_0243 q29x11f2_part_0244 q29x11f2_part_0245
    q29x11f2_part_0246)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0248 : Tree := (.leaf [o29x8540, o29x9785,
   o29x10182, o29x8343])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0249 : Tree := (.leaf [o29x9959,o29x9834,o29x8684])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0250 : Tree := (.leaf [o29x9959,o29x9834,o29x8684])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0251 : Tree := (.leaf [o29x8540,o29x8636,o29x8741])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0252 : Tree := (.split [o29x8444, o29x9774, o29x10156,
    o29x8520, o29x9790] q29x11f2_part_0248 q29x11f2_part_0249 q29x11f2_part_0250 q29x11f2_part_0251)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0253 : Tree := (.leaf [o29x8520])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0254 : Tree := (.leaf [o29x9959,o29x9834])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0255 : Tree := (.leaf [o29x9959,o29x9834])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0256 : Tree := (.leaf [o29x8520,o29x8642])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0257 : Tree := (.split
    [o29x8444,o29x8540,o29x8530,o29x10209,o29x9919,o29x8544,o29x8741] q29x11f2_part_0253
    q29x11f2_part_0254 q29x11f2_part_0255 q29x11f2_part_0256)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0258 : Tree := (.leaf [o29x8832, o29x8636])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0259 : Tree := (.leaf [o29x8444,o29x8636])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0260 : Tree := (.leaf [o29x8444,o29x9814])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0261 : Tree := (.leaf [o29x8444,o29x8636])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0262 : Tree := (.split [o29x9774, o29x8540, o29x8546,
    o29x10156, o29x8520, o29x8642, o29x9915, o29x8410,
   o29x9919, o29x8741] q29x11f2_part_0258 q29x11f2_part_0259 q29x11f2_part_0260 q29x11f2_part_0261)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0263 : Tree := (.split [o29x9836, o29x8637, o29x9771,
    o29x9740, o29x8227, o29x8421, o29x8422, o29x9775, o29x8293,
   o29x8260, o29x9899, o29x8349, o29x9783, o29x9805, o29x8352, o29x10228, o29x8386, o29x8665,
   o29x10157, o29x9828, o29x8738, o29x10174, o29x8402, o29x9799, o29x8739, o29x9907, o29x8296,
   o29x10161, o29x9801, o29x8669, o29x9811, o29x8679, o29x8278, o29x9752, o29x8641, o29x8688,
   o29x9913, o29x8680, o29x8248, o29x10229, o29x8691, o29x8745, o29x8438, o29x8740, o29x9841,
   o29x8674, o29x8676] q29x11f2_part_0247 q29x11f2_part_0252 q29x11f2_part_0257 q29x11f2_part_0262)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0264 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0265 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0266 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0267 : Tree := (.leaf [o29x9913])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0268 : Tree := (.split [o29x9740, o29x8349, o29x8688]
    q29x11f2_part_0264 q29x11f2_part_0265 q29x11f2_part_0266 q29x11f2_part_0267)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0269 : Tree := (.leaf [o29x9740,o29x8349])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0270 : Tree := (.leaf [o29x8349])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0271 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0272 : Tree := (.leaf [o29x8349,o29x8688])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0273 : Tree := (.split [o29x9776,o29x10175,o29x9944]
    q29x11f2_part_0269 q29x11f2_part_0270 q29x11f2_part_0271 q29x11f2_part_0272)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0274 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0275 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0276 : Tree := (.leaf [o29x8491,o29x9904])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0277 : Tree := (.leaf [o29x8491])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0278 : Tree := (.split
    [o29x9776,o29x9944,o29x8688,o29x9884,o29x8691] q29x11f2_part_0274 q29x11f2_part_0275
    q29x11f2_part_0276 q29x11f2_part_0277)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0279 : Tree := (.leaf [o29x9740])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0280 : Tree := (.leaf [o29x9740])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0281 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0282 : Tree := (.leaf [o29x9740])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0283 : Tree := (.split
    [o29x8402,o29x9944,o29x8669,o29x8641,o29x8688,o29x9913] q29x11f2_part_0279 q29x11f2_part_0280
    q29x11f2_part_0281 q29x11f2_part_0282)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0284 : Tree := (.split [o29x9959, o29x8710, o29x8637,
    o29x9771, o29x9834, o29x8421, o29x9775, o29x8293,
   o29x8260, o29x9899, o29x8684, o29x8456, o29x10174, o29x9906, o29x9799, o29x10161, o29x8678,
   o29x10230, o29x8309, o29x9919, o29x8745] q29x11f2_part_0268 q29x11f2_part_0273 q29x11f2_part_0278
    q29x11f2_part_0283)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0285 : Tree := (.leaf [o29x8546, o29x9907, o29x8669])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0286 : Tree := (.leaf [o29x9771,o29x10137])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0287 : Tree := (.leaf [o29x9771,o29x10137])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0288 : Tree := (.leaf [o29x8546,o29x9907])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0289 : Tree := (.split [o29x8710, o29x8637, o29x10035,
    o29x8684, o29x10228, o29x8665, o29x9870, o29x10161, o29x10230,
   o29x9913] q29x11f2_part_0285 q29x11f2_part_0286 q29x11f2_part_0287 q29x11f2_part_0288)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0290 : Tree := (.leaf [o29x8637, o29x10230])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0291 : Tree := (.leaf [o29x8637,o29x10230])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0292 : Tree := (.leaf [o29x8492,o29x9913])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0293 : Tree := (.leaf [o29x8637,o29x10230])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0294 : Tree := (.split [o29x8710, o29x8491, o29x9771,
    o29x10035, o29x9776, o29x8684, o29x10137] q29x11f2_part_0290 q29x11f2_part_0291
    q29x11f2_part_0292 q29x11f2_part_0293)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0295 : Tree := (.leaf [o29x8710])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0296 : Tree := (.leaf [o29x8710,o29x8492])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0297 : Tree := (.leaf
    [o29x8492,o29x10036,o29x8541,o29x8870])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0298 : Tree := (.leaf
    [o29x8492,o29x10036,o29x8541,o29x8870])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0299 : Tree := (.split [o29x8491, o29x9771, o29x9931,
    o29x10035, o29x10020, o29x9776, o29x8684, o29x9783,
   o29x8529, o29x9904, o29x9913, o29x9955, o29x10023] q29x11f2_part_0295 q29x11f2_part_0296
    q29x11f2_part_0297 q29x11f2_part_0298)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0300 : Tree := (.leaf [o29x10035, o29x9907, o29x10161])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0301 : Tree := (.leaf
    [o29x8684,o29x8665,o29x10161,o29x9955])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0302 : Tree := (.leaf
    [o29x9931,o29x10035,o29x8684,o29x8541,o29x10161])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0303 : Tree := (.leaf [o29x8541,o29x9910,o29x9955])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0304 : Tree := (.split [o29x8710, o29x8397, o29x8546,
    o29x9870, o29x8484, o29x9909, o29x9934, o29x8485,
   o29x10137, o29x9913, o29x8922] q29x11f2_part_0300 q29x11f2_part_0301 q29x11f2_part_0302
    q29x11f2_part_0303)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0305 : Tree := (.split [o29x9959, o29x9834, o29x8421,
    o29x8422, o29x9775, o29x9965, o29x8293, o29x9898,
   o29x9899, o29x8456, o29x8663, o29x8586, o29x9805, o29x8499, o29x8530, o29x8430, o29x8738,
   o29x9906, o29x8739, o29x9944, o29x8511, o29x8435, o29x10231, o29x8678, o29x8720, o29x9882,
   o29x8688, o29x10209, o29x8743, o29x9806, o29x9884, o29x8744, o29x10229, o29x8691, o29x9919,
   o29x8745, o29x10232, o29x9925, o29x9929, o29x8418, o29x8599, o29x9930, o29x9893]
    q29x11f2_part_0289 q29x11f2_part_0294 q29x11f2_part_0299 q29x11f2_part_0304)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0306 : Tree := (.leaf [o29x9771, o29x10157, o29x10161,
    o29x10182])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0307 : Tree := (.leaf
    [o29x9771,o29x10161,o29x10234,o29x8745])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0308 : Tree := (.leaf
    [o29x8456,o29x9870,o29x10161,o29x8745])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0309 : Tree := (.leaf [o29x9771,o29x9870,o29x10182])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0310 : Tree := (.split [o29x8637, o29x9740, o29x9775,
   o29x8520, o29x8504, o29x9799, o29x8642, o29x8296, o29x9801, o29x8669, o29x9811, o29x10233,
   o29x8248, o29x9814, o29x8358] q29x11f2_part_0306 q29x11f2_part_0307 q29x11f2_part_0308
    q29x11f2_part_0309)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0311 : Tree := (.leaf [o29x9771, o29x8642, o29x8248])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0312 : Tree := (.leaf [o29x9834,o29x10235])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0313 : Tree := (.leaf [o29x9834,o29x8642])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0314 : Tree := (.leaf [o29x8642,o29x8248])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0315 : Tree := (.split [o29x9959, o29x8637, o29x9740,
    o29x8456, o29x8499, o29x8665, o29x9870, o29x9799,
   o29x10161, o29x9801] q29x11f2_part_0311 q29x11f2_part_0312 q29x11f2_part_0313 q29x11f2_part_0314)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0316 : Tree := (.leaf [o29x9740, o29x8541, o29x8352,
    o29x8642, o29x9910, o29x9801, o29x8248])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0317 : Tree := (.leaf
    [o29x9834,o29x8541,o29x8352,o29x8642,o29x10161,o29x8485,o29x8678])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0318 : Tree := (.leaf
    [o29x9834,o29x8541,o29x8485,o29x9910,o29x8678,o29x8922])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0319 : Tree := (.leaf
    [o29x9740,o29x8541,o29x8642,o29x8485,o29x9910,o29x9801,o29x9936])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0320 : Tree := (.split [o29x9959, o29x8456, o29x8499,
    o29x9870, o29x8430, o29x9909, o29x10137, o29x8743,
   o29x9806] q29x11f2_part_0316 q29x11f2_part_0317 q29x11f2_part_0318 q29x11f2_part_0319)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0321 : Tree := (.leaf [o29x9931, o29x8520, o29x9799,
    o29x8669, o29x8278, o29x8673])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0322 : Tree := (.leaf
    [o29x9775,o29x8456,o29x8669,o29x9811,o29x8278,o29x10233,o29x9806])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0323 : Tree := (.leaf [o29x9775,o29x8456,o29x9944])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0324 : Tree := (.leaf [o29x9931,o29x9938,o29x8669,o29x8278])
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0325 : Tree := (.split [o29x9740, o29x8541, o29x9870,
    o29x8430, o29x8504, o29x8642, o29x9909, o29x9935,
   o29x9910, o29x9801, o29x10137, o29x9939, o29x9936, o29x8248, o29x9814, o29x8358]
    q29x11f2_part_0321 q29x11f2_part_0322 q29x11f2_part_0323 q29x11f2_part_0324)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0326 : Tree := (.split [o29x8710, o29x8444, o29x8227,
    o29x8421, o29x8422, o29x8540, o29x8546, o29x8293,
   o29x8260, o29x9898, o29x9899, o29x8328, o29x8586, o29x9805, o29x10228, o29x8386, o29x8530,
   o29x10174, o29x8402, o29x9906, o29x8269, o29x9907, o29x8385, o29x8511, o29x9934, o29x9882,
   o29x8688, o29x8409, o29x9913, o29x9915, o29x8410, o29x10229, o29x8691, o29x9919, o29x8438,
   o29x8440, o29x8544, o29x9937, o29x8741, o29x9841] q29x11f2_part_0310 q29x11f2_part_0315
    q29x11f2_part_0320 q29x11f2_part_0325)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0327 : Tree := (.split [o29x8257, o29x9894, o29x9895,
    o29x9896, o29x9897, o29x8425, o29x8479, o29x9743,
   o29x10155, o29x10183, o29x9958, o29x8515, o29x9989, o29x10167, o29x9977, o29x8447, o29x8448,
   o29x8659, o29x9905, o29x10041, o29x8404, o29x9983, o29x9932, o29x10033, o29x9978, o29x9933,
   o29x9822, o29x10132, o29x8692, o29x10034, o29x8621, o29x10216, o29x9960, o29x10177, o29x8605,
   o29x8437, o29x8512, o29x10002, o29x10105, o29x9916, o29x8670, o29x8844, o29x10224, o29x8696,
   o29x10225, o29x8697, o29x9918, o29x8686, o29x8653, o29x9761, o29x9921, o29x8706, o29x8675,
   o29x10124, o29x8700, o29x8620, o29x10226, o29x10227, o29x9956, o29x9768, o29x9891]
    q29x11f2_part_0263 q29x11f2_part_0284 q29x11f2_part_0305 q29x11f2_part_0326)
/-- Generated certificate helper. -/
noncomputable def q29x11f2_part_0328 : Tree := (.split [] q29x11f2_part_0084
    q29x11f2_part_0157 q29x11f2_part_0242 q29x11f2_part_0327)

/-- Generated certificate tree. -/
noncomputable def q29x11f2 : Tree := q29x11f2_part_0328
theorem okq29x11f2 : (covered 29 dirs29 (5, 3, 3) (0, 1, 0) (1, 0, 1) q29x11f2 |||
  (sunMask% [
      "22z17/8z172/108000000080008000008z22/4z72/200048z33/2z14/210004002z35/80800609",
      "8016020008z11/6001z10/90040016z26/181z166/1002z13/8z100/108z111/82z166/10004z2",
      "2/1z37/4z44/82z47/200000004z42/160202088z13/4041z41/82z20/2z38/402000004z30/42",
      "z20/2z24/84044040a00010282000000100101000202z22/28200000101z14/2080001z127/252",
      "26z43/5036z10/48d80000013000000000600000000582002z171/cz39/1z65/2z503/2002z102",
      "/200404000101z54/1z153/81z49/4001z54/8002z36/208z14/402z46/208404002101z31/202",
      "z20/1z172/82004z34/4z17/202z70/40008z12/2z177/241048z16/10402z10/1008z19/4z10/",
      "2z692/8z196/40002z38/24z12/14z30/4008z142/2z16/1000810048000000024z30/2z209/2z",
      "52/21z30/2z23/48020001z65/804z12/1z158/2z87/8z75/2z30/1z67/4z16/4z590/8z32/28z",
      "40/4z242/2z70/8az23/1450884z109/2000048z27/2001az29/2z36/8z873/100205z40/841az",
      "25/83z16/az11/1z1742/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
