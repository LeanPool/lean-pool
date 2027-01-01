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


/-- Subdivision tree `q29x11f4` for the tripleq29x11face4 case. -/
noncomputable def q29x11f4_part_0000 : Tree := (.leaf [o29x8304, o29x8456,
    o29x9796, o29x9803])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0001 : Tree := (.leaf [o29x8304,o29x9796,o29x8235,o29x9803])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0002 : Tree := (.leaf [o29x9844,o29x8679])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0003 : Tree := (.leaf [o29x9844,o29x8679])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0004 : Tree := (.split [o29x9775, o29x9779, o29x8288,
    o29x8351,
    o29x8446, o29x9799, o29x8270, o29x9800, o29x8844, o29x9756] q29x11f4_part_0000
    q29x11f4_part_0001 q29x11f4_part_0002 q29x11f4_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0005 : Tree := (.leaf [o29x9775,
   o29x9799, o29x8235, o29x9800, o29x9803, o29x9807])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0006 : Tree := (.leaf
    [o29x9746,o29x8235,o29x9844,o29x8765,o29x9803,o29x9807])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0007 : Tree := (.leaf
    [o29x9775,o29x8446,o29x9799,o29x8235,o29x9800,o29x8844,o29x9803])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0008 : Tree := (.leaf
    [o29x8235,o29x9844,o29x8765,o29x10143,o29x9803,o29x9807])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0009 : Tree := (.split [o29x9779, o29x8658, o29x9796,
    o29x9838, o29x8270, o29x10144] q29x11f4_part_0005 q29x11f4_part_0006 q29x11f4_part_0007
    q29x11f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0010 : Tree := (.leaf [o29x8421, o29x9779])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0011 : Tree := (.leaf [o29x9779,o29x8351,o29x9756])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0012 : Tree := (.leaf [o29x8421,o29x8437,o29x9915])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0013 : Tree := (.leaf [o29x8421,o29x8546,o29x9915])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0014 : Tree := (.split [o29x9836, o29x9894, o29x9775,
    o29x8510, o29x8446, o29x8448, o29x9799, o29x9800,
   o29x9844, o29x8679, o29x8844] q29x11f4_part_0010 q29x11f4_part_0011 q29x11f4_part_0012
    q29x11f4_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0015 : Tree := (.leaf [o29x9775, o29x9799, o29x9844,
    o29x8765, o29x9756])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0016 : Tree := (.leaf
    [o29x8658,o29x9796,o29x8773,o29x9844,o29x8765])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0017 : Tree := (.leaf [o29x9894,o29x8421,o29x9799,o29x9844])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0018 : Tree := (.leaf [o29x9894,o29x9799,o29x9844,o29x8765])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0019 : Tree := (.split [o29x9836, o29x8546, o29x8510,
    o29x8351, o29x8446, o29x8448, o29x8761, o29x8270] q29x11f4_part_0015 q29x11f4_part_0016
    q29x11f4_part_0017 q29x11f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0020 : Tree := (.split [o29x9771, o29x9740, o29x8227,
    o29x8255, o29x8256, o29x8257, o29x9774, o29x9741, o29x9895,
    o29x8259, o29x9776, o29x8261, o29x9780, o29x8262, o29x8229, o29x9938, o29x9743, o29x9745,
    o29x10156, o29x8233, o29x8377, o29x8464, o29x8267, o29x8289, o29x8668, o29x9822, o29x8276,
    o29x9813, o29x8278, o29x9753, o29x8242, o29x8279, o29x8248, o29x9790, o29x8438, o29x9761,
    o29x9841, o29x8674, o29x9765, o29x9768] q29x11f4_part_0004 q29x11f4_part_0009 q29x11f4_part_0014
    q29x11f4_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0021 : Tree := (.leaf [o29x9818])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0022 : Tree := (.leaf [o29x9818,o29x9846])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0023 : Tree := (.leaf [o29x8510])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0024 : Tree := (.leaf [o29x8510,o29x8524])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0025 : Tree := (.split [o29x9771, o29x9740, o29x9776,
   o29x9780, o29x9796, o29x8235, o29x8271, o29x8276, o29x9753, o29x9790, o29x9803, o29x9841]
    q29x11f4_part_0021 q29x11f4_part_0022 q29x11f4_part_0023 q29x11f4_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0026 : Tree := (.leaf [o29x9740, o29x9776, o29x9780,
   o29x8307, o29x8454, o29x9818, o29x9790, o29x9841])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0027 : Tree := (.leaf
    [o29x9740,o29x8374,o29x8372,o29x10236])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0028 : Tree := (.leaf
    [o29x9771,o29x9740,o29x9776,o29x9780,o29x8432,o29x9790,o29x9841])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0029 : Tree := (.leaf
    [o29x8374,o29x8372,o29x10236,o29x9905])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0030 : Tree := (.split [o29x8326, o29x8328, o29x9796,
    o29x8301, o29x10158, o29x8235, o29x8271, o29x8276,
   o29x8366, o29x9753, o29x8524, o29x9803, o29x9846] q29x11f4_part_0026 q29x11f4_part_0027
    q29x11f4_part_0028 q29x11f4_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0031 : Tree := (.leaf [o29x9776, o29x9796])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0032 : Tree := (.leaf
    [o29x9776,o29x9796,o29x8271,o29x8524,o29x9803])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0033 : Tree := (.leaf [o29x9776,o29x8804,o29x8674])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0034 : Tree := (.leaf [o29x8374,o29x9796,o29x8804])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0035 : Tree := (.split [o29x9771, o29x9740, o29x8546,
    o29x9780, o29x8510, o29x8448, o29x8432, o29x8276,
   o29x9790, o29x10143, o29x9841] q29x11f4_part_0031 q29x11f4_part_0032 q29x11f4_part_0033
    q29x11f4_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0036 : Tree := (.leaf [o29x9740, o29x9780, o29x8510,
    o29x8276, o29x10143, o29x9803])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0037 : Tree := (.leaf
    [o29x8372,o29x10236,o29x8580,o29x10100,o29x9803])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0038 : Tree := (.leaf
    [o29x9780,o29x8510,o29x8804,o29x8448,o29x8276,o29x10143])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0039 : Tree := (.leaf
    [o29x8372,o29x10236,o29x8448,o29x10100,o29x10144])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0040 : Tree := (.split [o29x9771, o29x8374, o29x8546,
    o29x9796, o29x9905, o29x10158, o29x8432, o29x8271,
   o29x8524] q29x11f4_part_0036 q29x11f4_part_0037 q29x11f4_part_0038 q29x11f4_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0041 : Tree := (.split [o29x9836, o29x8227, o29x8323,
    o29x8257, o29x9774, o29x9741, o29x8297, o29x8228,
   o29x8259, o29x8261, o29x8262, o29x8231, o29x9743, o29x9745, o29x8658, o29x10156, o29x9837,
   o29x8233, o29x8351, o29x8377, o29x9845, o29x8267, o29x9838, o29x8668, o29x10249, o29x8298,
   o29x8270, o29x9822, o29x8354, o29x8275, o29x9844, o29x9813, o29x8765, o29x8242, o29x9756,
   o29x9757, o29x8248, o29x8842, o29x8438, o29x9807] q29x11f4_part_0025 q29x11f4_part_0030
    q29x11f4_part_0035 q29x11f4_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0042 : Tree := (.leaf [o29x8229, o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0043 : Tree := (.leaf [o29x8297,o29x10339])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0044 : Tree := (.leaf
    [o29x8540,o29x9816,o29x8653,o29x8440,o29x8675])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0045 : Tree := (.leaf
    [o29x8540,o29x10339,o29x8440,o29x9921])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0046 : Tree := (.split [o29x9775, o29x8259,
   o29x9776, o29x9867, o29x9743, o29x10155, o29x9799, o29x8437, o29x8844, o29x8691]
    q29x11f4_part_0042 q29x11f4_part_0043 q29x11f4_part_0044 q29x11f4_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0048 : Tree := (.leaf [o29x8765])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0049 : Tree := (.leaf [o29x8642,o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0050 : Tree := (.leaf [o29x8642])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0051 : Tree := (.split [o29x8297, o29x8259, o29x9776,
    o29x9743, o29x8804, o29x8773, o29x9799, o29x8242,
   o29x8279, o29x8691, o29x10339] q29x11f4_part_0047 q29x11f4_part_0048 q29x11f4_part_0049
    q29x11f4_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0052 : Tree := (.leaf [o29x9896, o29x9897, o29x9816,
   o29x8675])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0053 : Tree := (.leaf [o29x8642])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0054 : Tree := (.leaf [o29x9896,o29x9897,o29x8653,o29x8675])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0055 : Tree := (.leaf [o29x9896,o29x9897,o29x8653])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0056 : Tree := (.split [o29x8540, o29x9898, o29x9867,
    o29x10157, o29x9799, o29x9811, o29x8437, o29x8844,
   o29x9918, o29x8691, o29x10340, o29x9921, o29x10341] q29x11f4_part_0052 q29x11f4_part_0053
    q29x11f4_part_0054 q29x11f4_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0057 : Tree := (.leaf [o29x10157, o29x8437, o29x10340])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0058 : Tree := (.leaf [o29x10157,o29x10340])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0059 : Tree := (.leaf [o29x9931,o29x8437,o29x10340])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0060 : Tree := (.leaf
    [o29x9931,o29x10052,o29x8437,o29x10340])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0061 : Tree := (.split [o29x8297, o29x8540, o29x10155,
    o29x8773, o29x9799, o29x8642, o29x9877, o29x8691,
   o29x10339, o29x8440, o29x10341, o29x8840] q29x11f4_part_0057 q29x11f4_part_0058
    q29x11f4_part_0059 q29x11f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0062 : Tree := (.split [o29x9836, o29x9771, o29x9740,
    o29x8227, o29x8257, o29x9774, o29x9894, o29x8421,
   o29x9741, o29x9895, o29x8546, o29x9780, o29x8262, o29x10156, o29x8233, o29x10183, o29x9903,
   o29x8446, o29x8267, o29x8447, o29x8448, o29x8668, o29x10181, o29x10041, o29x8433, o29x9822,
   o29x8487, o29x9844, o29x10337, o29x8276, o29x8679, o29x8278, o29x9913, o29x9915, o29x8248,
   o29x9790, o29x10338, o29x8438, o29x9761, o29x9841, o29x8674] q29x11f4_part_0046
    q29x11f4_part_0051 q29x11f4_part_0056 q29x11f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0063 : Tree := (.leaf [o29x8658])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0064 : Tree := (.leaf [o29x8374,o29x8658])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0065 : Tree := (.leaf [o29x8421,o29x8691])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0066 : Tree := (.leaf [o29x8374,o29x8658])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0067 : Tree := (.split [o29x9740, o29x8227, o29x8257,
    o29x8259, o29x9780,
   o29x10343, o29x9743, o29x9837, o29x8234, o29x8298, o29x8354, o29x8276, o29x8765, o29x10224,
   o29x9790, o29x8438, o29x10339, o29x9841, o29x8674] q29x11f4_part_0063 q29x11f4_part_0064
    q29x11f4_part_0065 q29x11f4_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0068 : Tree := (.leaf [o29x9740,
   o29x9780, o29x9743])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0069 : Tree := (.leaf [o29x8372,o29x8271])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0070 : Tree := (.leaf [o29x9740,o29x9780,o29x10338])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0071 : Tree := (.leaf [o29x8372])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0072 : Tree := (.split [o29x8374, o29x8227, o29x8259,
    o29x10052, o29x8231, o29x10343, o29x8658, o29x9837,
   o29x10159, o29x8242, o29x8524, o29x10100, o29x8438, o29x10339, o29x10344] q29x11f4_part_0068
    q29x11f4_part_0069 q29x11f4_part_0070 q29x11f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0077 : Tree := (.split
    [o29x8460,o29x8227,o29x10052,o29x10159] q29x11f4_part_0073 q29x11f4_part_0074 q29x11f4_part_0075
    q29x11f4_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0078 : Tree := (.leaf [o29x10159])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0079 : Tree := (.leaf [o29x10159])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0080 : Tree := (.leaf [o29x10159])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0082 : Tree := (.split [o29x8460,o29x10052,o29x9838]
    q29x11f4_part_0078 q29x11f4_part_0079 q29x11f4_part_0080 q29x11f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0083 : Tree := (.split [o29x9836, o29x9771, o29x8323,
    o29x9774, o29x9894, o29x9741, o29x8297, o29x8546,
   o29x8510, o29x10156, o29x8376, o29x8233, o29x8804, o29x9828, o29x8666, o29x9993, o29x8760,
   o29x8448, o29x8773, o29x8668, o29x8520, o29x10158, o29x9876, o29x8487, o29x9844, o29x8846,
   o29x8278, o29x8605, o29x8512, o29x8774, o29x9913, o29x9915, o29x8248, o29x10342, o29x8356,
   o29x10143, o29x10341, o29x8840] q29x11f4_part_0067 q29x11f4_part_0072 q29x11f4_part_0077
    q29x11f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0084 : Tree := (.split [o29x8637, o29x9772, o29x9773,
    o29x8258, o29x8293, o29x8260, o29x9778,
    o29x8662, o29x8263, o29x9742, o29x8830, o29x9804, o29x8294, o29x8490, o29x9782, o29x10166,
    o29x9797, o29x9821, o29x8829, o29x9783, o29x9961, o29x8832, o29x9784, o29x8665, o29x9798,
    o29x9785, o29x8677, o29x10174, o29x8268, o29x8379, o29x8269, o29x8833, o29x8295, o29x9907,
    o29x8296, o29x9801, o29x8636, o29x9960, o29x8669, o29x9789, o29x8689, o29x8834, o29x10184,
    o29x10332, o29x10333, o29x9842, o29x9814, o29x8835, o29x8836, o29x9843, o29x9802, o29x10269,
    o29x8321, o29x10334, o29x10335, o29x9764, o29x10336, o29x9767, o29x8837, o29x9795]
    q29x11f4_part_0020 q29x11f4_part_0041 q29x11f4_part_0062 q29x11f4_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0085 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0086 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0087 : Tree := (.leaf [o29x8665,o29x8580,o29x8641])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0088 : Tree := (.leaf [o29x8353,o29x8580,o29x10295])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0089 : Tree := (.split [o29x8637, o29x8227, o29x9741,
    o29x8260, o29x8445, o29x8232, o29x8267, o29x9798,
   o29x8307, o29x8296, o29x8271, o29x8248, o29x9803] q29x11f4_part_0085 q29x11f4_part_0086
    q29x11f4_part_0087 q29x11f4_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0090 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0091 : Tree := (.leaf [o29x9905, o29x8641, o29x8248,
    o29x9803])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0092 : Tree := (.leaf [o29x8353,o29x9803])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0093 : Tree := (.leaf
    [o29x8546,o29x9905,o29x8269,o29x10143,o29x10144])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0094 : Tree := (.leaf
    [o29x10090,o29x8546,o29x8353,o29x9905,o29x8307,o29x10143])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0095 : Tree := (.split [o29x8637, o29x8227, o29x9741,
    o29x8260, o29x8445, o29x10156, o29x8665, o29x8267,
   o29x9798, o29x8296, o29x8271, o29x8580] q29x11f4_part_0091 q29x11f4_part_0092 q29x11f4_part_0093
    q29x11f4_part_0094)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0096 : Tree := (.leaf [o29x8260, o29x8445, o29x8232,
    o29x8267,
   o29x9798, o29x8271, o29x10295, o29x8835])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0097 : Tree := (.leaf
    [o29x8232,o29x9798,o29x8271,o29x10295,o29x9857,o29x9957])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0098 : Tree := (.leaf
    [o29x8546,o29x8260,o29x8232,o29x8665,o29x9798,o29x9905,o29x8271,o29x10044])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0099 : Tree := (.leaf
    [o29x8546,o29x8581,o29x8383,o29x9857,o29x8687])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0100 : Tree := (.split [o29x8637, o29x10090, o29x9982,
    o29x9852, o29x8353, o29x10006, o29x8307, o29x8296,
   o29x8580, o29x10051, o29x10112, o29x9803] q29x11f4_part_0096 q29x11f4_part_0097
    q29x11f4_part_0098 q29x11f4_part_0099)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0101 : Tree := (.split [o29x8297, o29x8258, o29x8293,
   o29x8662, o29x8328, o29x8261, o29x8263, o29x8231, o29x10190, o29x9796, o29x9804, o29x9837,
   o29x8233, o29x10236, o29x9821, o29x8351, o29x8332, o29x8377, o29x9817, o29x8301, o29x10174,
   o29x8295, o29x8298, o29x10159, o29x8334, o29x9964, o29x9813, o29x8669, o29x8242, o29x10348,
   o29x9939, o29x10312, o29x9757, o29x8279, o29x8859, o29x8842, o29x8341, o29x9802, o29x10334]
    q29x11f4_part_0089 q29x11f4_part_0090 q29x11f4_part_0095 q29x11f4_part_0100)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0102 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0103 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0104 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0105 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0106 : Tree := (.leaf [o29x8637,o29x9986,o29x8687,o29x8638])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0107 : Tree := (.leaf
    [o29x8637,o29x9986,o29x8560,o29x8360,o29x8474,o29x8687,o29x8638])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0108 : Tree := (.split [o29x10052, o29x8328, o29x9982,
    o29x8450, o29x9821, o29x10327, o29x8268, o29x8296,
   o29x8334, o29x10351, o29x10293, o29x10088, o29x8395, o29x10334] q29x11f4_part_0104
    q29x11f4_part_0105 q29x11f4_part_0106 q29x11f4_part_0107)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0109 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0110 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0111 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0112 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0113 : Tree := (.split [o29x8460, o29x8328, o29x8450,
    o29x9986, o29x8560, o29x8360, o29x8474, o29x10240,
   o29x8687] q29x11f4_part_0109 q29x11f4_part_0110 q29x11f4_part_0111 q29x11f4_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0114 : Tree := (.split [o29x8297, o29x10090, o29x8293,
    o29x8662, o29x8261, o29x8396, o29x8263, o29x9796,
   o29x9804, o29x9837, o29x10236, o29x8332, o29x9852, o29x8377, o29x9817, o29x8301, o29x8353,
   o29x10099, o29x10248, o29x8307, o29x8295, o29x8298, o29x10153, o29x8751, o29x9964, o29x8846,
   o29x8580, o29x9813, o29x10051, o29x9755, o29x8383, o29x8242, o29x8812, o29x10295, o29x9857,
   o29x10312, o29x8279, o29x10112, o29x8859, o29x9957, o29x10301, o29x9802, o29x10349, o29x10279,
   o29x10350] q29x11f4_part_0102 q29x11f4_part_0103 q29x11f4_part_0108 q29x11f4_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0115 : Tree := (.leaf [o29x8227,
   o29x8269, o29x8271])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0116 : Tree := (.leaf [o29x10090,o29x8581,o29x8271])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0117 : Tree := (.leaf [o29x8227,o29x8581,o29x8269])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0118 : Tree := (.leaf [o29x10090,o29x8581,o29x9871])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0119 : Tree := (.split [o29x9741,
   o29x8258, o29x8260, o29x8662, o29x8445, o29x8231, o29x9796, o29x10156, o29x8804, o29x9821,
   o29x8377, o29x8267, o29x9798, o29x8448, o29x10159, o29x10339, o29x10144] q29x11f4_part_0115
    q29x11f4_part_0116 q29x11f4_part_0117 q29x11f4_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0120 : Tree := (.leaf [o29x8260,
   o29x10156, o29x9798, o29x8307, o29x10112])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0121 : Tree := (.leaf
    [o29x8307,o29x8383,o29x9857,o29x10112])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0122 : Tree := (.leaf
    [o29x9894,o29x8260,o29x9966,o29x9871,o29x10144])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0123 : Tree := (.leaf
    [o29x9894,o29x9966,o29x9986,o29x8383,o29x9857,o29x10112,o29x10144])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0124 : Tree := (.split [o29x8258, o29x10090, o29x8662,
    o29x8581, o29x8263, o29x9796, o29x10236, o29x9852,
   o29x8377, o29x8353, o29x9755, o29x10312, o29x8859, o29x8687, o29x9802] q29x11f4_part_0120
    q29x11f4_part_0121 q29x11f4_part_0122 q29x11f4_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0125 : Tree := (.leaf [o29x8662, o29x10156, o29x9828,
    o29x10159])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0126 : Tree := (.leaf [o29x8662,o29x9755])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0127 : Tree := (.leaf [o29x10156,o29x9828,o29x8241])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0128 : Tree := (.leaf [o29x8552,o29x9922])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0129 : Tree := (.split [o29x8460, o29x9894, o29x8422,
    o29x10090, o29x8540, o29x9871, o29x10339, o29x10144] q29x11f4_part_0125 q29x11f4_part_0126
    q29x11f4_part_0127 q29x11f4_part_0128)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0130 : Tree := (.leaf [o29x8460, o29x8662, o29x9796])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0131 : Tree := (.leaf
    [o29x8662,o29x8263,o29x9796,o29x9986,o29x8353,o29x8383,o29x9857])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0132 : Tree := (.leaf
    [o29x8460,o29x9986,o29x10339,o29x8488,o29x9922])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0133 : Tree := (.leaf
    [o29x8460,o29x9796,o29x9986,o29x9922,o29x8416])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0134 : Tree := (.split [o29x9894, o29x10090, o29x9966,
    o29x10049, o29x8581, o29x10099, o29x9871, o29x9943,
   o29x10248, o29x8552, o29x10312, o29x8859, o29x8687, o29x10114, o29x10144, o29x10322]
    q29x11f4_part_0130 q29x11f4_part_0131 q29x11f4_part_0132 q29x11f4_part_0133)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0135 : Tree := (.split [o29x8637, o29x8297, o29x8546,
    o29x8293, o29x10052, o29x8328, o29x8261, o29x9982,
   o29x10190, o29x8450, o29x9804, o29x9837, o29x8233, o29x9783, o29x8665, o29x10174, o29x9905,
   o29x8295, o29x8298, o29x8296, o29x8746, o29x9964, o29x8846, o29x9881, o29x10051, o29x9915,
   o29x8279, o29x8842, o29x10321, o29x8638, o29x10352, o29x9846, o29x10334] q29x11f4_part_0119
    q29x11f4_part_0124 q29x11f4_part_0129 q29x11f4_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0136 : Tree := (.leaf [o29x8301, o29x8307, o29x10350])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0137 : Tree := (.leaf
    [o29x8460,o29x8307,o29x8474,o29x10350])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0138 : Tree := (.leaf
    [o29x9894,o29x8665,o29x9905,o29x10350,o29x10144])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0139 : Tree := (.leaf [o29x8460,o29x10076,o29x10144])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0140 : Tree := (.split [o29x8297, o29x8546, o29x8662,
    o29x9982, o29x9804, o29x8560, o29x8383, o29x8279,
   o29x10112, o29x8917, o29x8629, o29x10279, o29x10334] q29x11f4_part_0136 q29x11f4_part_0137
    q29x11f4_part_0138 q29x11f4_part_0139)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0141 : Tree := (.leaf [o29x8662,
   o29x9804, o29x8360])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0142 : Tree := (.leaf [o29x8662,o29x9804,o29x8360])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0143 : Tree := (.leaf [o29x8662,o29x9804])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0144 : Tree := (.leaf [o29x8360])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0145 : Tree := (.split [o29x8460, o29x10076, o29x8560,
    o29x8383, o29x8629, o29x10144] q29x11f4_part_0141 q29x11f4_part_0142 q29x11f4_part_0143
    q29x11f4_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0146 : Tree := (.leaf [o29x8546, o29x9966, o29x8662,
    o29x9804, o29x8665,
   o29x8383])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0147 : Tree := (.leaf [o29x8460,o29x8383])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0148 : Tree := (.leaf [o29x8460,o29x10003])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0149 : Tree := (.leaf [o29x8460,o29x10003])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0150 : Tree := (.split [o29x9824, o29x9894, o29x8297,
    o29x10049, o29x9871, o29x8560, o29x9905, o29x10114,
   o29x10144, o29x8676, o29x10334] q29x11f4_part_0146 q29x11f4_part_0147 q29x11f4_part_0148
    q29x11f4_part_0149)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0151 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0152 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0153 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0154 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0155 : Tree := (.split
    [o29x8460,o29x10003,o29x9894,o29x9871,o29x8560,o29x10144] q29x11f4_part_0151 q29x11f4_part_0152
    q29x11f4_part_0153 q29x11f4_part_0154)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0156 : Tree := (.split [o29x8637, o29x10090, o29x9777,
    o29x8328, o29x8261, o29x8396, o29x8581, o29x8450,
   o29x9796, o29x9986, o29x9837, o29x8353, o29x10099, o29x10141, o29x10327, o29x10248, o29x10006,
   o29x8504, o29x8295, o29x8298, o29x8552, o29x8746, o29x9979, o29x8751, o29x8636, o29x8846,
   o29x8580, o29x9813, o29x10051, o29x10273, o29x10266, o29x8626, o29x9857, o29x8246, o29x10312,
   o29x8247, o29x8859, o29x9957, o29x9920, o29x8687, o29x10267, o29x8638, o29x10322, o29x9846]
    q29x11f4_part_0140 q29x11f4_part_0145 q29x11f4_part_0150 q29x11f4_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0157 : Tree := (.split [o29x9836, o29x8374, o29x8372,
    o29x8323, o29x8228, o29x8259, o29x8326, o29x9742,
   o29x10343, o29x8658, o29x8294, o29x8427, o29x9962, o29x9784, o29x10228, o29x9845, o29x8386,
   o29x8760, o29x9838, o29x10005, o29x10158, o29x8432, o29x8387, o29x8270, o29x8354, o29x10113,
   o29x8385, o29x10075, o29x9844, o29x10150, o29x9789, o29x9913, o29x10345, o29x9980, o29x8384,
   o29x8747, o29x8524, o29x10100, o29x10346, o29x10347, o29x8356, o29x8836, o29x8671, o29x10241,
   o29x10268, o29x9793, o29x10275, o29x9807, o29x10344] q29x11f4_part_0101 q29x11f4_part_0114
    q29x11f4_part_0135 q29x11f4_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0158 : Tree := (.leaf [o29x8829, o29x8675])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0159 : Tree := (.leaf [o29x9931])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0160 : Tree := (.leaf [o29x9932])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0161 : Tree := (.leaf [o29x9931])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0162 : Tree := (.split [o29x8257, o29x9896, o29x9897,
    o29x10157, o29x9977, o29x9811,
   o29x10340, o29x8653, o29x8673, o29x8321] q29x11f4_part_0158 q29x11f4_part_0159 q29x11f4_part_0160
    q29x11f4_part_0161)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0163 : Tree := (.leaf [o29x9896, o29x8668,
   o29x10340, o29x8673])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0164 : Tree := (.leaf [o29x8460,o29x8323,o29x10052])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0165 : Tree := (.leaf [o29x9896,o29x9811,o29x9919])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0166 : Tree := (.leaf [o29x8460,o29x8323,o29x10052])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0167 : Tree := (.split [o29x9931, o29x8257, o29x9742,
    o29x9977, o29x8741] q29x11f4_part_0163 q29x11f4_part_0164 q29x11f4_part_0165 q29x11f4_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0168 : Tree := (.leaf [o29x10157, o29x9811])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0169 : Tree := (.leaf [o29x9931,o29x9811])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0170 : Tree := (.leaf [o29x9931,o29x9811])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0171 : Tree := (.leaf [o29x9931,o29x8675])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0172 : Tree := (.split [o29x8257, o29x9896, o29x9897,
    o29x8349, o29x9977, o29x9932, o29x9919, o29x9886,
   o29x8653, o29x8741] q29x11f4_part_0168 q29x11f4_part_0169 q29x11f4_part_0170 q29x11f4_part_0171)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0173 : Tree := (.leaf [o29x9977])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0174 : Tree := (.leaf [o29x8460,o29x8323])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0175 : Tree := (.leaf [o29x9977,o29x9932])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0176 : Tree := (.leaf [o29x8460,o29x8323])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0177 : Tree := (.split
    [o29x9931,o29x9896,o29x10057,o29x8436,o29x9917,o29x9919,o29x8741] q29x11f4_part_0173
    q29x11f4_part_0174 q29x11f4_part_0175 q29x11f4_part_0176)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0178 : Tree := (.split [o29x9836, o29x8637, o29x9771,
    o29x9740, o29x8227, o29x9894, o29x9895, o29x8258, o29x8293,
   o29x8260, o29x8328, o29x10156, o29x8845, o29x10183, o29x9783, o29x8832, o29x8352, o29x8665,
   o29x8446, o29x9828, o29x8666, o29x9872, o29x10040, o29x8433, o29x9799, o29x8833, o29x8296,
   o29x9877, o29x9801, o29x9844, o29x8636, o29x9960, o29x8669, o29x10356, o29x8437, o29x8241,
   o29x9831, o29x10233, o29x9842, o29x10207, o29x8438, o29x9759, o29x9761, o29x8414, o29x9921,
   o29x10341, o29x9841] q29x11f4_part_0162 q29x11f4_part_0167 q29x11f4_part_0172 q29x11f4_part_0177)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0181 : Tree := (.leaf [o29x8437])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0183 : Tree := (.split [o29x8227, o29x10156, o29x10356]
    q29x11f4_part_0179 q29x11f4_part_0180 q29x11f4_part_0181 q29x11f4_part_0182)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0184 : Tree := (.leaf [o29x8227,o29x10156])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0185 : Tree := (.leaf [o29x10156])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0186 : Tree := (.leaf [o29x10156,o29x10356])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0188 : Tree := (.split [o29x8259,o29x8760,o29x8763]
    q29x11f4_part_0184 q29x11f4_part_0185 q29x11f4_part_0186 q29x11f4_part_0187)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0189 : Tree := (.leaf [o29x8227])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0190 : Tree := (.leaf [o29x8227])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0191 : Tree := (.leaf [o29x8227])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0193 : Tree := (.split
    [o29x9872,o29x8763,o29x9801,o29x10356,o29x8437,o29x9831] q29x11f4_part_0189 q29x11f4_part_0190
    q29x11f4_part_0191 q29x11f4_part_0192)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0195 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0196 : Tree := (.leaf [o29x10003])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0197 : Tree := (.leaf [o29x10003,o29x8430])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0198 : Tree := (.split
    [o29x8259,o29x8763,o29x10356,o29x9921,o29x8416] q29x11f4_part_0194 q29x11f4_part_0195
    q29x11f4_part_0196 q29x11f4_part_0197)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0199 : Tree := (.split [o29x8460, o29x9836, o29x8637,
    o29x9771, o29x8323, o29x9894, o29x8258, o29x8293,
   o29x9826, o29x10052, o29x8328, o29x9804, o29x8666, o29x8431, o29x8833, o29x8296, o29x8636,
   o29x8864, o29x8741, o29x10341, o29x9794] q29x11f4_part_0183 q29x11f4_part_0188 q29x11f4_part_0193
    q29x11f4_part_0198)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0200 : Tree := (.leaf [o29x8637, o29x8832, o29x8833,
    o29x10341])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0201 : Tree := (.leaf
    [o29x8637,o29x8833,o29x10357,o29x10341])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0202 : Tree := (.leaf [o29x8637,o29x8541,o29x8673])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0203 : Tree := (.leaf
    [o29x9804,o29x8541,o29x8833,o29x10341])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0204 : Tree := (.split [o29x9771, o29x8227, o29x8258,
   o29x9977, o29x9932, o29x9799, o29x9933, o29x8296, o29x9801, o29x8636, o29x8669, o29x9939,
   o29x8740, o29x9761, o29x8675] q29x11f4_part_0200 q29x11f4_part_0201 q29x11f4_part_0202
    q29x11f4_part_0203)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0205 : Tree := (.leaf [o29x8637, o29x9932, o29x9761])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0206 : Tree := (.leaf [o29x8323,o29x8753])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0207 : Tree := (.leaf [o29x9932,o29x9761])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0208 : Tree := (.leaf [o29x8323,o29x9932])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0209 : Tree := (.split [o29x8460, o29x9771, o29x8227,
    o29x9804, o29x9962, o29x8541, o29x9783, o29x8833,
   o29x8296, o29x8669] q29x11f4_part_0205 q29x11f4_part_0206 q29x11f4_part_0207 q29x11f4_part_0208)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0210 : Tree := (.leaf [o29x8444, o29x9977, o29x8296,
    o29x9801, o29x9960, o29x10182])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0211 : Tree := (.leaf
    [o29x8258,o29x9804,o29x9801,o29x8636,o29x9960,o29x8740,o29x8292])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0212 : Tree := (.leaf [o29x8444,o29x8450,o29x9801,o29x9960])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0213 : Tree := (.leaf [o29x8258,o29x9804,o29x8763])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0214 : Tree := (.split [o29x8227, o29x8541, o29x9870,
    o29x9904, o29x9932, o29x9933, o29x8511, o29x9909,
   o29x9910, o29x8408, o29x8669, o29x9939, o29x8358, o29x9937, o29x9761, o29x8675]
    q29x11f4_part_0210 q29x11f4_part_0211 q29x11f4_part_0212 q29x11f4_part_0213)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0215 : Tree := (.leaf [o29x8227, o29x9870, o29x9828,
    o29x9932, o29x9909, o29x8669, o29x9761])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0216 : Tree := (.leaf
    [o29x8323,o29x9870,o29x9828,o29x9932,o29x8833,o29x9945,o29x8636])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0217 : Tree := (.leaf
    [o29x8227,o29x9870,o29x9932,o29x9945,o29x9909,o29x8669,o29x9937])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0218 : Tree := (.leaf
    [o29x8323,o29x9870,o29x9945,o29x9909,o29x8636,o29x9888])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0219 : Tree := (.split [o29x8460, o29x9804, o29x9962,
    o29x8541, o29x9904, o29x9910, o29x8408, o29x9963,
   o29x8292] q29x11f4_part_0215 q29x11f4_part_0216 q29x11f4_part_0217 q29x11f4_part_0218)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0220 : Tree := (.split [o29x9836, o29x9931, o29x9740,
    o29x9894, o29x9895, o29x9896, o29x9897, o29x8293,
   o29x9826, o29x8425, o29x9899, o29x8328, o29x8845, o29x10183, o29x10063, o29x8446, o29x8666,
   o29x9872, o29x8431, o29x10057, o29x8433, o29x9822, o29x8385, o29x9934, o29x9935, o29x10356,
   o29x8436, o29x8437, o29x8409, o29x9916, o29x9917, o29x9936, o29x9919, o29x8438, o29x9886,
   o29x8653, o29x8414, o29x9921, o29x8741, o29x9841] q29x11f4_part_0204 q29x11f4_part_0209
    q29x11f4_part_0214 q29x11f4_part_0219)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0221 : Tree := (.leaf [o29x9897, o29x8433, o29x9801])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0222 : Tree := (.leaf [o29x8637,o29x8408])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0223 : Tree := (.leaf [o29x9897,o29x8433])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0224 : Tree := (.leaf [o29x8637,o29x8408])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0225 : Tree := (.split [o29x9836, o29x9771, o29x8297,
    o29x10052, o29x8845, o29x8541, o29x9783, o29x8833, o29x8864,
   o29x8437] q29x11f4_part_0221 q29x11f4_part_0222 q29x11f4_part_0223 q29x11f4_part_0224)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0226 : Tree := (.leaf [o29x9771, o29x8864])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0227 : Tree := (.leaf [o29x9771,o29x8864])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0228 : Tree := (.leaf [o29x9771,o29x8864])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0229 : Tree := (.leaf [o29x9986,o29x8437])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0230 : Tree := (.split [o29x9836, o29x10003, o29x8637,
    o29x8297, o29x8259, o29x10052, o29x8408] q29x11f4_part_0226 q29x11f4_part_0227
    q29x11f4_part_0228 q29x11f4_part_0229)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0231 : Tree := (.leaf [o29x8297, o29x8433, o29x8833])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0232 : Tree := (.leaf
    [o29x10052,o29x9783,o29x8833,o29x8488])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0233 : Tree := (.leaf [o29x9870,o29x9909,o29x8488])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0234 : Tree := (.leaf
    [o29x8444,o29x8297,o29x10052,o29x9870,o29x8833])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0235 : Tree := (.split [o29x9836, o29x9866, o29x9897,
    o29x8541, o29x8385, o29x9945, o29x9979, o29x9910,
   o29x8408, o29x8437, o29x9888] q29x11f4_part_0231 q29x11f4_part_0232 q29x11f4_part_0233
    q29x11f4_part_0234)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0236 : Tree := (.leaf [o29x9836])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0237 : Tree := (.leaf [o29x9836,o29x9986])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0238 : Tree := (.leaf
    [o29x9986,o29x8493,o29x9870,o29x10050])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0239 : Tree := (.leaf
    [o29x9986,o29x8493,o29x9870,o29x10050])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0240 : Tree := (.split [o29x10003, o29x8637, o29x8444,
    o29x8297, o29x8259, o29x8326, o29x10052, o29x8665,
   o29x9942, o29x8430, o29x8437, o29x8488, o29x8631] q29x11f4_part_0236 q29x11f4_part_0237
    q29x11f4_part_0238 q29x11f4_part_0239)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0241 : Tree := (.split [o29x8460, o29x8323, o29x9894,
    o29x9895, o29x8258, o29x8423, o29x9826, o29x8425,
   o29x8328, o29x9804, o29x10048, o29x9962, o29x10063, o29x8446, o29x8431, o29x10057, o29x9904,
   o29x10040, o29x8763, o29x9877, o29x9935, o29x8521, o29x10216, o29x8636, o29x9912, o29x10356,
   o29x8436, o29x8409, o29x9963, o29x8414, o29x9921, o29x8741, o29x10341, o29x8292, o29x8416,
   o29x10027, o29x8496, o29x8505, o29x8599, o29x9890, o29x8634, o29x9891, o29x9930]
    q29x11f4_part_0225 q29x11f4_part_0230 q29x11f4_part_0235 q29x11f4_part_0240)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0242 : Tree := (.split [o29x9774, o29x8421, o29x8422,
    o29x8540, o29x8546, o29x9898, o29x10149, o29x8233,
   o29x8294, o29x9961, o29x8772, o29x8664, o29x8386, o29x9993, o29x8472, o29x8448, o29x10181,
   o29x8761, o29x8520, o29x10041, o29x8432, o29x8504, o29x8269, o29x9907, o29x9876, o29x8642,
   o29x8272, o29x10153, o29x8780, o29x8407, o29x8846, o29x10176, o29x10009, o29x8720, o29x8278,
   o29x8689, o29x9913, o29x10043, o29x9915, o29x8248, o29x9918, o29x9814, o29x8691, o29x8390,
   o29x9920, o29x10114, o29x8440, o29x9843, o29x9802, o29x10353, o29x9922, o29x8706, o29x9846,
   o29x10354, o29x8471, o29x8869, o29x10047, o29x9765, o29x10355, o29x8841, o29x8418]
    q29x11f4_part_0178 q29x11f4_part_0199 q29x11f4_part_0220 q29x11f4_part_0241)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0243 : Tree := (.leaf [o29x8237])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0244 : Tree := (.leaf [o29x8552,o29x8416])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0245 : Tree := (.leaf [o29x8552,o29x8237,o29x8440,o29x8416])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0246 : Tree := (.leaf [o29x10003,o29x9986,o29x8488])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0247 : Tree := (.split [o29x9836,
   o29x8760, o29x9838, o29x9876, o29x9844, o29x10176, o29x8512, o29x8871] q29x11f4_part_0243
    q29x11f4_part_0244 q29x11f4_part_0245 q29x11f4_part_0246)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0248 : Tree := (.leaf [o29x10003])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0249 : Tree := (.leaf [o29x10003])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0250 : Tree := (.leaf [o29x10003])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0251 : Tree := (.leaf [o29x10003])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0252 : Tree := (.split [o29x9836, o29x9895, o29x9986,
    o29x8760, o29x9838, o29x8552, o29x9844, o29x8488,
   o29x8416] q29x11f4_part_0248 q29x11f4_part_0249 q29x11f4_part_0250 q29x11f4_part_0251)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0253 : Tree := (.leaf [o29x8760])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0254 : Tree := (.leaf [o29x9986])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0255 : Tree := (.leaf [o29x9986])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0256 : Tree := (.leaf [o29x9986])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0257 : Tree := (.split [o29x9836, o29x10003, o29x9895,
    o29x9898, o29x8431, o29x8407, o29x10176, o29x8488,
   o29x8440] q29x11f4_part_0253 q29x11f4_part_0254 q29x11f4_part_0255 q29x11f4_part_0256)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0258 : Tree := (.leaf [o29x9836])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0259 : Tree := (.leaf [o29x9836])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0260 : Tree := (.leaf [o29x9836])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0261 : Tree := (.leaf [o29x8526,o29x10025])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0262 : Tree := (.split [o29x10003, o29x9866, o29x9895,
    o29x10090, o29x9898, o29x8398, o29x8658, o29x9986,
   o29x8493, o29x8760, o29x9838, o29x10064, o29x8404, o29x10150, o29x8720, o29x8488, o29x9802,
   o29x9765, o29x8656] q29x11f4_part_0258 q29x11f4_part_0259 q29x11f4_part_0260 q29x11f4_part_0261)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0263 : Tree := (.split [o29x9774, o29x8546,
   o29x9777, o29x9804, o29x10078, o29x8233, o29x10063, o29x9993, o29x8430, o29x9943, o29x9905,
   o29x10041, o29x10158, o29x8295, o29x8763, o29x9935, o29x8863, o29x10013, o29x9913, o29x10334,
   o29x10087, o29x10335, o29x10047, o29x8852, o29x8655, o29x8841, o29x10263] q29x11f4_part_0247
    q29x11f4_part_0252 q29x11f4_part_0257 q29x11f4_part_0262)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0264 : Tree := (.leaf [o29x9836])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0265 : Tree := (.leaf [o29x9836])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0266 : Tree := (.leaf [o29x9836])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0267 : Tree := (.leaf [o29x8528,o29x10241,o29x8661])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0268 : Tree := (.split [o29x9774, o29x8228,
   o29x9777, o29x8294, o29x10013, o29x9844] q29x11f4_part_0264 q29x11f4_part_0265 q29x11f4_part_0266
    q29x11f4_part_0267)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0269 : Tree := (.leaf [o29x8228,
   o29x9777, o29x8749, o29x8362])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0270 : Tree := (.leaf
    [o29x8749,o29x8362,o29x8350,o29x8353,o29x10239,o29x8769,o29x8252])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0271 : Tree := (.leaf [o29x9777,o29x8526,o29x10013])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0272 : Tree := (.leaf
    [o29x8526,o29x10246,o29x8749,o29x8532,o29x10013,o29x10239])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0273 : Tree := (.split [o29x9774, o29x8294, o29x8528,
    o29x10241, o29x8327, o29x8661] q29x11f4_part_0269 q29x11f4_part_0270 q29x11f4_part_0271
    q29x11f4_part_0272)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0274 : Tree := (.leaf [o29x8526, o29x9942,
   o29x10335, o29x9765])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0275 : Tree := (.leaf [o29x8526,o29x10241,o29x8661])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0276 : Tree := (.leaf [o29x8526,o29x9942,o29x10335])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0277 : Tree := (.leaf
    [o29x8526,o29x9942,o29x10241,o29x8661])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0278 : Tree := (.split [o29x9774, o29x9895, o29x9777,
    o29x9943, o29x10013] q29x11f4_part_0274 q29x11f4_part_0275 q29x11f4_part_0276
    q29x11f4_part_0277)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0279 : Tree := (.leaf [o29x9774, o29x9777, o29x10099,
    o29x8327])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0280 : Tree := (.leaf [o29x9774,o29x8294,o29x8749,o29x8327])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0281 : Tree := (.leaf [o29x9774,o29x9895,o29x9898])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0282 : Tree := (.leaf
    [o29x9898,o29x10099,o29x10024,o29x10118])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0283 : Tree := (.split [o29x8526, o29x8398, o29x8528,
    o29x8532, o29x10013, o29x10241, o29x8768, o29x8661] q29x11f4_part_0279 q29x11f4_part_0280
    q29x11f4_part_0281 q29x11f4_part_0282)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0284 : Tree := (.split [o29x10003, o29x9866, o29x10090,
    o29x10069, o29x8261, o29x8658, o29x9986, o29x10146,
   o29x8493, o29x9782, o29x8316, o29x8430, o29x8760, o29x9838, o29x10064, o29x9905, o29x10249,
   o29x8295, o29x8763, o29x10091, o29x8580, o29x10150, o29x8776, o29x8488, o29x10267, o29x8545,
   o29x9793, o29x10047, o29x8841, o29x10263, o29x10152, o29x8656] q29x11f4_part_0268
    q29x11f4_part_0273 q29x11f4_part_0278 q29x11f4_part_0283)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0285 : Tree := (.leaf [o29x9836])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0286 : Tree := (.leaf [o29x9836])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0287 : Tree := (.leaf [o29x9836])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0288 : Tree := (.leaf [o29x10118,o29x8656])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0289 : Tree := (.split [o29x8421,
   o29x9777, o29x10176, o29x8797, o29x9921, o29x9765, o29x8841] q29x11f4_part_0285
    q29x11f4_part_0286 q29x11f4_part_0287 q29x11f4_part_0288)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0290 : Tree := (.leaf [o29x8760, o29x9838, o29x10158,
    o29x8295, o29x8797])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0291 : Tree := (.leaf
    [o29x8760,o29x9838,o29x8295,o29x10091])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0292 : Tree := (.leaf
    [o29x10118,o29x8797,o29x9921,o29x9765])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0293 : Tree := (.leaf
    [o29x8760,o29x9838,o29x10091,o29x10118,o29x8797])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0294 : Tree := (.split [o29x9777, o29x8526, o29x8658,
    o29x10064, o29x10176, o29x8841, o29x8656] q29x11f4_part_0290 q29x11f4_part_0291
    q29x11f4_part_0292 q29x11f4_part_0293)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0295 : Tree := (.leaf [o29x9777,o29x9765])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0296 : Tree := (.leaf [o29x9777,o29x8526,o29x9765,o29x8656])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0297 : Tree := (.leaf [o29x8401,o29x9765])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0298 : Tree := (.leaf [o29x8526,o29x10024,o29x8656])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0299 : Tree := (.split
    [o29x8421,o29x10176,o29x10118,o29x8797,o29x9921,o29x8841] q29x11f4_part_0295 q29x11f4_part_0296
    q29x11f4_part_0297 q29x11f4_part_0298)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0300 : Tree := (.leaf [o29x9777, o29x10024, o29x8841])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0301 : Tree := (.leaf
    [o29x9777,o29x8658,o29x10024,o29x9838,o29x10091,o29x10150])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0302 : Tree := (.leaf [o29x10024])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0303 : Tree := (.leaf [o29x8658,o29x10024,o29x8613])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0304 : Tree := (.split [o29x8526, o29x10064, o29x10176,
    o29x10118, o29x8797, o29x9921, o29x8656] q29x11f4_part_0300 q29x11f4_part_0301
    q29x11f4_part_0302 q29x11f4_part_0303)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0305 : Tree := (.split [o29x10003, o29x9866, o29x9774,
    o29x9895, o29x8423, o29x10053, o29x9898, o29x9804,
   o29x10078, o29x9986, o29x10048, o29x8493, o29x9942, o29x8430, o29x8431, o29x9943, o29x9905,
   o29x8402, o29x10041, o29x8404, o29x8763, o29x10025, o29x9935, o29x8407, o29x10013, o29x8453,
   o29x9912, o29x8641, o29x8488, o29x10335, o29x10047, o29x10263, o29x9974] q29x11f4_part_0289
    q29x11f4_part_0294 q29x11f4_part_0299 q29x11f4_part_0304)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0306 : Tree := (.leaf [o29x8423, o29x9777, o29x8295,
    o29x10335,
   o29x8661, o29x9974])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0307 : Tree := (.leaf
    [o29x9777,o29x10024,o29x8295,o29x8797,o29x8661])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0308 : Tree := (.leaf
    [o29x8423,o29x9777,o29x10024,o29x8407,o29x8797,o29x10335,o29x9974])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0309 : Tree := (.leaf
    [o29x8423,o29x8431,o29x10024,o29x8532,o29x8797,o29x8661,o29x9974])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0310 : Tree := (.split [o29x9774, o29x9895, o29x10053,
    o29x8261, o29x9942,
   o29x8760, o29x10118, o29x10263, o29x10152] q29x11f4_part_0306 q29x11f4_part_0307
    q29x11f4_part_0308 q29x11f4_part_0309)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0311 : Tree := (.leaf [o29x9774,
   o29x9895, o29x9942])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0312 : Tree := (.leaf [o29x9895])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0313 : Tree := (.leaf [o29x9895,o29x9942,o29x9974])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0314 : Tree := (.leaf [o29x9895,o29x9942])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0315 : Tree := (.split [o29x8261, o29x10115, o29x10099,
    o29x8760, o29x8431, o29x10024, o29x8532, o29x8295,
   o29x10118, o29x10241, o29x8768, o29x10095, o29x10263, o29x10152, o29x8661] q29x11f4_part_0311
    q29x11f4_part_0312 q29x11f4_part_0313 q29x11f4_part_0314)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0316 : Tree := (.leaf [o29x9774, o29x10048,
   o29x8760])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0317 : Tree := (.leaf [o29x10099,o29x8760,o29x10152])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0318 : Tree := (.leaf [o29x10099])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0319 : Tree := (.leaf [o29x10099,o29x10152])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0320 : Tree := (.split [o29x9895, o29x8423, o29x10053,
    o29x9942, o29x8431, o29x10024, o29x8532, o29x10041,
   o29x8407, o29x10118, o29x8797, o29x9921, o29x8471, o29x9974] q29x11f4_part_0316
    q29x11f4_part_0317 q29x11f4_part_0318 q29x11f4_part_0319)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0321 : Tree := (.leaf [o29x8423])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0322 : Tree := (.leaf [o29x10151,o29x10257,o29x8768])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0323 : Tree := (.leaf [o29x8423])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0324 : Tree := (.leaf [o29x9984,o29x10151])
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0325 : Tree := (.split [o29x9895, o29x8690, o29x8261,
    o29x9942, o29x10099, o29x8760, o29x8431, o29x10024,
   o29x8590, o29x8532, o29x10118, o29x10241, o29x10152, o29x8661, o29x9974] q29x11f4_part_0321
    q29x11f4_part_0322 q29x11f4_part_0323 q29x11f4_part_0324)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0326 : Tree := (.split [o29x10003, o29x9866, o29x10090,
    o29x9898, o29x10069, o29x8526, o29x8398, o29x8658,
   o29x9804, o29x9986, o29x10146, o29x8493, o29x8430, o29x9838, o29x9943, o29x10064, o29x8402,
   o29x8763, o29x10025, o29x10091, o29x10013, o29x10150, o29x10009, o29x8776, o29x8488,
   o29x10047, o29x8632, o29x8656] q29x11f4_part_0310 q29x11f4_part_0315 q29x11f4_part_0320
    q29x11f4_part_0325)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0327 : Tree := (.split [o29x8460, o29x8637, o29x8323,
    o29x9772, o29x9773, o29x9894, o29x8297, o29x8258,
   o29x8259, o29x8326, o29x8540, o29x9966, o29x10052, o29x8328, o29x10049, o29x9837, o29x9845,
   o29x9871, o29x10141, o29x8738, o29x10006, o29x9874, o29x8739, o29x8642, o29x8296, o29x10075,
   o29x8636, o29x8846, o29x8436, o29x8687, o29x10114, o29x8638, o29x10144, o29x10275, o29x8283,
   o29x9922, o29x9846, o29x10358, o29x8867, o29x10277, o29x10316] q29x11f4_part_0263
    q29x11f4_part_0284 q29x11f4_part_0305 q29x11f4_part_0326)
/-- Generated certificate helper. -/
noncomputable def q29x11f4_part_0328 : Tree := (.split [] q29x11f4_part_0084
    q29x11f4_part_0157 q29x11f4_part_0242 q29x11f4_part_0327)

/-- Generated certificate tree. -/
noncomputable def q29x11f4 : Tree := q29x11f4_part_0328
theorem okq29x11f4 : (covered 29 dirs29 (5, 3, 3) (0, 0, 1) (1, 1, 0) q29x11f4 |||
  (sunMask% [
      "34292z59/a0c91024800001c9z13/41240480002z69/4z109/22z28/1z33/4008z105/201z41/c",
      "z12/1000008z44/82z33/4z21/4z151/201010000404z46/2z50/406020001808z40/8080004z1",
      "02/12z18/4z88/8008z11/8z214/cz86/84z79/400082000000021z37/1z164/10080000000808",
      "14000000250a8z10/281000001000081000000a8z11/a001z34/1008z21/4z29/c004z13/104z1",
      "43/8z13/200000002z26/2200008z37/60000008880804z23/101008z15/402z24/2z25/81z52/",
      "100000002z45/20008z44/80000000002z36/181000000002082060020810020404z19/1010010",
      "3z22/106001z14/8z616/4008z11/8z78/18004z25/20088z73/13044z10/18020000000008020",
      "008z14/1z249/8002z40/11z11/12z18/8000004z162/2z307/3001z18/10048000000024z30/2",
      "z15/8z98/8z179/2z16/2z81/4z40/2z92/2z199/802z11/2z80/4400004z24/90000040000000",
      "002z566/8z47/28z25/4z2206/2z74/34000000000901000014az117/100088z37/8008a0008z4",
      "0/2z234/21005z48/308az16/100a041z17/1z437/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
