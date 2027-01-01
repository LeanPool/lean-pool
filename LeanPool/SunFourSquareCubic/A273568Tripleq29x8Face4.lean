/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x8 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x8f4` for the tripleq29x8face4 case. -/
noncomputable def q29x8f4_part_0000 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0001 : Tree := (.leaf [o29x8288, o29x7620, o29x7696])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0002 : Tree := (.leaf [o29x7624,o29x7711])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0003 : Tree := (.leaf [o29x8288,o29x8447,o29x7620,o29x7696])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0004 : Tree := (.leaf [o29x7624,o29x7711])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0005 : Tree := (.split [o29x7558, o29x8297, o29x7643,
    o29x7594, o29x7560, o29x8231, o29x7561, o29x7598,
   o29x8520, o29x8298, o29x7667, o29x8270, o29x8354, o29x7569, o29x8274, o29x7571, o29x8012,
   o29x7581] q29x8f4_part_0001 q29x8f4_part_0002 q29x8f4_part_0003 q29x8f4_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0006 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0007 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0008 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0009 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0010 : Tree := (.split [o29x7788, o29x7738, o29x8690,
    o29x7594, o29x7758, o29x8510, o29x8667, o29x8447,
   o29x8520, o29x7796, o29x7620, o29x8010, o29x8073, o29x8012, o29x8673, o29x8676] q29x8f4_part_0006
    q29x8f4_part_0007 q29x8f4_part_0008 q29x8f4_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0011 : Tree := (.leaf [o29x7758, o29x8288, o29x7796,
    o29x8012])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0012 : Tree := (.leaf [o29x7803,o29x7711])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0013 : Tree := (.leaf [o29x8710,o29x7803,o29x7758])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0014 : Tree := (.leaf [o29x7803,o29x7711,o29x8841])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0015 : Tree := (.split [o29x8297, o29x8546, o29x7738,
    o29x8231, o29x7561, o29x8510, o29x8447, o29x8761,
   o29x8520, o29x7795, o29x8298, o29x7667, o29x8270, o29x8080, o29x8073, o29x7581, o29x8840,
   o29x8767] q29x8f4_part_0011 q29x8f4_part_0012 q29x8f4_part_0013 q29x8f4_part_0014)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0016 : Tree := (.split [o29x8227, o29x8255, o29x8257,
    o29x8422,
    o29x8228, o29x7645, o29x8259, o29x7623, o29x8261, o29x8229, o29x7595, o29x7753, o29x8232,
    o29x7661, o29x8150, o29x8265, o29x7563, o29x7701, o29x8266, o29x8330, o29x8352, o29x7599,
    o29x8464, o29x7565, o29x7601, o29x8289, o29x7602, o29x8234, o29x8275, o29x8276, o29x7572,
    o29x8277, o29x8242, o29x7608, o29x8680, o29x8089, o29x8083, o29x7684, o29x8838, o29x8279,
    o29x7575, o29x7576, o29x8839, o29x8002, o29x8341, o29x8441, o29x8320, o29x8004, o29x7717,
    o29x8608, o29x8367] q29x8f4_part_0000 q29x8f4_part_0005 q29x8f4_part_0010 q29x8f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0017 : Tree := (.leaf [o29x7595, o29x8289])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0018 : Tree := (.leaf [o29x7680,o29x7595])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0019 : Tree := (.leaf [o29x7595,o29x8289,o29x7795])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0020 : Tree := (.leaf [o29x7680,o29x7595,o29x7795])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0021 : Tree := (.split [o29x7558, o29x8255, o29x7624,
    o29x7560, o29x7598, o29x8301, o29x7601,
   o29x8235, o29x7569, o29x8276, o29x8012] q29x8f4_part_0017 q29x8f4_part_0018 q29x8f4_part_0019
    q29x8f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0023 : Tree := (.leaf [o29x8374])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0025 : Tree := (.leaf [o29x8374])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0026 : Tree := (.split [o29x7680, o29x8255, o29x8326,
    o29x8328, o29x7624, o29x7560, o29x8301, o29x7795,
   o29x8235, o29x7569, o29x8524, o29x7626, o29x8841] q29x8f4_part_0022 q29x8f4_part_0023
    q29x8f4_part_0024 q29x8f4_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0027 : Tree := (.leaf [o29x7624, o29x7595, o29x8150,
    o29x8266, o29x8289])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0028 : Tree := (.leaf
    [o29x7673,o29x7624,o29x7595,o29x8647,o29x7682])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0029 : Tree := (.leaf [o29x7755,o29x7595,o29x8289,o29x8841])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0030 : Tree := (.leaf [o29x7673,o29x7755,o29x7624,o29x7595])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0031 : Tree := (.split [o29x8255, o29x8546, o29x8510,
    o29x7601, o29x7795, o29x8276, o29x7959, o29x7608,
   o29x8680, o29x8441] q29x8f4_part_0027 q29x8f4_part_0028 q29x8f4_part_0029 q29x8f4_part_0030)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0032 : Tree := (.leaf [o29x8255, o29x8510])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0033 : Tree := (.leaf [o29x8372,o29x8346])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0034 : Tree := (.leaf [o29x8510])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0035 : Tree := (.leaf [o29x8372,o29x7755,o29x8346])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0036 : Tree := (.split [o29x7680, o29x8374, o29x8326,
    o29x7673, o29x8546, o29x8328, o29x7624, o29x8647,
   o29x8301, o29x8524, o29x7654, o29x8841] q29x8f4_part_0032 q29x8f4_part_0033 q29x8f4_part_0034
    q29x8f4_part_0035)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0037 : Tree := (.split [o29x8227, o29x8323, o29x8257,
    o29x8297, o29x8228, o29x7643, o29x7645, o29x8259,
   o29x7623, o29x8261, o29x7594, o29x8231, o29x7561, o29x7753, o29x7847, o29x8232, o29x7661,
   o29x8265, o29x7662, o29x7563, o29x8508, o29x7701, o29x8330, o29x8352, o29x7599, o29x7565,
   o29x7602, o29x8298, o29x7667, o29x8354, o29x8274, o29x8275, o29x7711, o29x8080, o29x7571,
   o29x7572, o29x8242, o29x8084, o29x8279, o29x7575, o29x7576, o29x8842, o29x8341, o29x7717,
   o29x7735] q29x8f4_part_0021 q29x8f4_part_0026 q29x8f4_part_0031 q29x8f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0038 : Tree := (.leaf [o29x8229, o29x7565, o29x7602,
    o29x8619, o29x8279, o29x8012])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0039 : Tree := (.leaf
    [o29x8297,o29x7565,o29x7602,o29x8279,o29x8012])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0040 : Tree := (.leaf [o29x8540,o29x8619,o29x8068,o29x8417])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0041 : Tree := (.leaf
    [o29x8540,o29x7602,o29x8619,o29x8279,o29x8068])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0042 : Tree := (.split [o29x8259, o29x7595, o29x7562,
    o29x8515, o29x8402, o29x8234, o29x7767,
   o29x8407, o29x8688, o29x8083, o29x7684, o29x8010, o29x8691, o29x8004, o29x8673] q29x8f4_part_0038
    q29x8f4_part_0039 q29x8f4_part_0040 q29x8f4_part_0041)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0043 : Tree := (.leaf [o29x8261,
   o29x7667])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0044 : Tree := (.leaf [o29x8261,o29x7667])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0045 : Tree := (.leaf [o29x8688])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0046 : Tree := (.leaf [o29x8261,o29x7667])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0047 : Tree := (.split [o29x8297, o29x8259, o29x7755,
    o29x7623, o29x7595, o29x8402, o29x7602, o29x8234,
   o29x8242, o29x8083, o29x8279, o29x8691, o29x8356, o29x8004, o29x8840] q29x8f4_part_0043
    q29x8f4_part_0044 q29x8f4_part_0045 q29x8f4_part_0046)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0048 : Tree := (.leaf [o29x8234])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0049 : Tree := (.leaf [o29x8234])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0052 : Tree := (.split [o29x8540, o29x7595, o29x7992,
    o29x8402, o29x8619, o29x7794, o29x7767, o29x8407,
   o29x8688, o29x8844, o29x8010, o29x8219, o29x8691, o29x8440, o29x8673, o29x8068] q29x8f4_part_0048
    q29x8f4_part_0049 q29x8f4_part_0050 q29x8f4_part_0051)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0053 : Tree := (.leaf [o29x7595, o29x7992, o29x8010])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0054 : Tree := (.leaf [o29x7595,o29x7602,o29x8080,o29x8054])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0055 : Tree := (.leaf [o29x7595,o29x7992,o29x8010])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0056 : Tree := (.leaf [o29x7943])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0057 : Tree := (.split [o29x8297, o29x8540, o29x8402,
    o29x8407, o29x8688, o29x8083, o29x8691, o29x8356,
   o29x8440, o29x8068, o29x8840, o29x8417] q29x8f4_part_0053 q29x8f4_part_0054 q29x8f4_part_0055
    q29x8f4_part_0056)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0058 : Tree := (.split [o29x8710, o29x8227, o29x7803,
    o29x8257, o29x8421, o29x8422, o29x8228, o29x8546,
   o29x7738, o29x7745, o29x7594, o29x7758, o29x7753, o29x8232, o29x7661, o29x8352, o29x8377,
   o29x8267, o29x7601, o29x8447, o29x8520, o29x7795, o29x8007, o29x7796, o29x7797, o29x8487,
   o29x8276, o29x7620, o29x7608, o29x8680, o29x8843, o29x8838, o29x8839, o29x7613, o29x8438,
   o29x8073] q29x8f4_part_0042 q29x8f4_part_0047 q29x8f4_part_0052 q29x8f4_part_0057)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0059 : Tree := (.leaf [o29x8255, o29x7595,
   o29x8289])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0060 : Tree := (.leaf
    [o29x7673,o29x7624,o29x7571,o29x7999,o29x8524,o29x7576])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0061 : Tree := (.leaf [o29x8710,o29x8421,o29x7595])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0062 : Tree := (.leaf [o29x8374,o29x8421,o29x7673,o29x8524])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0063 : Tree := (.split [o29x8227,
   o29x8257, o29x7643, o29x8259, o29x7753, o29x8232, o29x8150, o29x7563, o29x7601, o29x8234,
   o29x8298, o29x7667, o29x8270, o29x8354, o29x7796, o29x8275, o29x8276, o29x7959, o29x8084,
   o29x8838, o29x8279, o29x8848, o29x8341, o29x8849, o29x7585] q29x8f4_part_0059 q29x8f4_part_0060
    q29x8f4_part_0061 q29x8f4_part_0062)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0064 : Tree := (.leaf [o29x7624, o29x7565, o29x8084,
    o29x7576,
   o29x7654])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0065 : Tree := (.leaf [o29x7680,o29x7565,o29x8084,o29x7654])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0066 : Tree := (.leaf [o29x7844,o29x8084])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0067 : Tree := (.leaf [o29x7680,o29x7844])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0068 : Tree := (.split [o29x8374, o29x8227, o29x8228,
    o29x8259, o29x8326, o29x7673, o29x8328, o29x8445,
   o29x8231, o29x7753, o29x8232, o29x8647, o29x7667, o29x8354, o29x8274, o29x8275, o29x7571,
   o29x7682, o29x8279, o29x8524, o29x8341] q29x8f4_part_0064 q29x8f4_part_0065 q29x8f4_part_0066
    q29x8f4_part_0067)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0069 : Tree := (.leaf [o29x8232])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0070 : Tree := (.leaf [o29x8232])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0071 : Tree := (.leaf [o29x8275])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0072 : Tree := (.leaf [o29x8068])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0073 : Tree := (.split
    [o29x8460,o29x8710,o29x8227,o29x8328,o29x8407] q29x8f4_part_0069 q29x8f4_part_0070
    q29x8f4_part_0071 q29x8f4_part_0072)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0074 : Tree := (.leaf
    [o29x8460,o29x7788,o29x7880,o29x8326,o29x8270,o29x8407,o29x8070])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0075 : Tree := (.split [o29x8323, o29x8422, o29x8297,
    o29x7645, o29x7755, o29x7623, o29x8546, o29x7738,
   o29x7681, o29x7594, o29x8510, o29x8376, o29x7661, o29x8265, o29x8845, o29x8772, o29x8352,
   o29x7718, o29x8666, o29x8153, o29x8773, o29x8761, o29x8520, o29x7602, o29x8432, o29x7795,
   o29x7676, o29x7797, o29x8080, o29x8487, o29x8846, o29x8083, o29x8356, o29x8394, o29x8169,
   o29x8840, o29x8847, o29x7694, o29x7735, o29x8345, o29x7698, o29x8841] q29x8f4_part_0063
    q29x8f4_part_0068 q29x8f4_part_0073 q29x8f4_part_0074)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0076 : Tree := (.split [o29x7709, o29x7588, o29x7627,
    o29x8258, o29x7589, o29x7590, o29x7591,
    o29x8293, o29x8260, o29x7593, o29x8263, o29x7835, o29x8349, o29x7596, o29x8830, o29x8294,
    o29x8490, o29x8831, o29x8832, o29x7600, o29x8006, o29x8677, o29x7967, o29x8268, o29x8379,
    o29x7603, o29x7664, o29x8833, o29x7665, o29x8295, o29x8137, o29x8296, o29x7629, o29x8144,
    o29x8636, o29x7604, o29x8689, o29x7609, o29x8834, o29x7961, o29x8170, o29x7800, o29x7985,
    o29x8146, o29x7686, o29x8034, o29x8147, o29x8835, o29x8836, o29x7615, o29x8148, o29x8321,
    o29x7708, o29x8640, o29x8837, o29x8286] q29x8f4_part_0016 q29x8f4_part_0037 q29x8f4_part_0058
    q29x8f4_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0077 : Tree := (.leaf [o29x7627])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0079 : Tree := (.leaf [o29x7627])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0081 : Tree := (.split [o29x7700, o29x8227, o29x7590,
    o29x8445,
   o29x7847, o29x8232, o29x8329, o29x7565, o29x8235, o29x7569, o29x8275, o29x7961, o29x8389]
    q29x8f4_part_0077 q29x8f4_part_0078 q29x8f4_part_0079 q29x8f4_part_0080)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0082 : Tree := (.leaf [o29x8227, o29x8362])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0083 : Tree := (.leaf [o29x8362,o29x7900])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0084 : Tree := (.leaf [o29x8227,o29x8362,o29x8296])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0085 : Tree := (.leaf [o29x8362,o29x7900,o29x8296])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0086 : Tree := (.split [o29x8315, o29x7700, o29x8361,
    o29x8232, o29x8329, o29x7565, o29x8353, o29x8235,
   o29x7569, o29x8360, o29x7706] q29x8f4_part_0082 q29x8f4_part_0083 q29x8f4_part_0084
    q29x8f4_part_0085)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0087 : Tree := (.leaf [o29x7588, o29x7576])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0088 : Tree := (.leaf [o29x7700,o29x7969])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0089 : Tree := (.leaf [o29x7588,o29x8546,o29x7576])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0090 : Tree := (.leaf [o29x7969])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0091 : Tree := (.split [o29x8227, o29x7627, o29x7590,
    o29x7755, o29x8260, o29x8445, o29x7847, o29x8232,
   o29x7565, o29x7961, o29x8084, o29x8640] q29x8f4_part_0087 q29x8f4_part_0088 q29x8f4_part_0089
    q29x8f4_part_0090)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0092 : Tree := (.leaf [o29x8260, o29x8445, o29x8232,
    o29x8362, o29x8835])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0093 : Tree := (.leaf [o29x7746,o29x8232,o29x8362,o29x7900])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0094 : Tree := (.leaf [o29x8546,o29x8260,o29x8232,o29x8362])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0095 : Tree := (.leaf [o29x8546,o29x8362,o29x7900,o29x7961])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0096 : Tree := (.split [o29x7700, o29x7755, o29x7969,
    o29x8353, o29x8296, o29x7971, o29x7706, o29x8375,
   o29x8449, o29x7658] q29x8f4_part_0092 q29x8f4_part_0093 q29x8f4_part_0094 q29x8f4_part_0095)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0097 : Tree := (.split [o29x7709, o29x7680, o29x7910,
    o29x8297, o29x8258,
   o29x7589, o29x7645, o29x7591, o29x8293, o29x8328, o29x7624, o29x8261, o29x7594, o29x8263,
   o29x8231, o29x7956, o29x8349, o29x7561, o29x7661, o29x8265, o29x7662, o29x8330, o29x8316,
   o29x8352, o29x7599, o29x8301, o29x7602, o29x8268, o29x7664, o29x7676, o29x7571, o29x8324,
   o29x8279, o29x7654, o29x8340, o29x8341, o29x7615, o29x8358, o29x7626, o29x8394, o29x7584,
   o29x8847, o29x7735, o29x8346, o29x8347] q29x8f4_part_0081 q29x8f4_part_0086 q29x8f4_part_0091
    q29x8f4_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0098 : Tree := (.leaf [o29x8232, o29x8358])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0099 : Tree := (.leaf [o29x7743,o29x8389,o29x8395])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0100 : Tree := (.leaf [o29x8232,o29x8358])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0101 : Tree := (.leaf [o29x7743,o29x8163,o29x8389,o29x8395])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0102 : Tree := (.split [o29x8315,
   o29x8258, o29x7645, o29x8361, o29x8329, o29x8265, o29x7662, o29x8330, o29x7761, o29x8268,
   o29x7664, o29x7665, o29x8235, o29x7676, o29x8334, o29x8360, o29x8341, o29x7615] q29x8f4_part_0098
    q29x8f4_part_0099 q29x8f4_part_0100 q29x8f4_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0103 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0104 : Tree := (.leaf [o29x8637, o29x8358])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0105 : Tree := (.leaf [o29x7743,o29x8493,o29x8360,o29x8687])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0106 : Tree := (.leaf [o29x8637,o29x7961,o29x8358])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0107 : Tree := (.leaf [o29x7720,o29x8637,o29x8493])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0108 : Tree := (.split [o29x7645, o29x7755, o29x7969,
    o29x8450, o29x7662, o29x8330, o29x7989, o29x7761,
   o29x8163, o29x8268, o29x7665, o29x8296, o29x7676, o29x8334, o29x7838, o29x8681, o29x8394,
   o29x8420] q29x8f4_part_0104 q29x8f4_part_0105 q29x8f4_part_0106 q29x8f4_part_0107)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0109 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0110 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0111 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0112 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0113 : Tree := (.split [o29x8460, o29x7969, o29x8450,
    o29x7871, o29x8265, o29x8493, o29x7761, o29x8560,
   o29x8163, o29x8360, o29x8082, o29x7750, o29x8687, o29x8395, o29x8768, o29x8420] q29x8f4_part_0109
    q29x8f4_part_0110 q29x8f4_part_0111 q29x8f4_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0114 : Tree := (.split [o29x7680, o29x7700, o29x7910,
    o29x8297, o29x7589, o29x7880, o29x7591, o29x8293,
   o29x7624, o29x8261, o29x8396, o29x7594, o29x8263, o29x8349, o29x7561, o29x7746, o29x7661,
   o29x7663, o29x8362, o29x8316, o29x7900, o29x8352, o29x7834, o29x7599, o29x8301, o29x8353,
   o29x7602, o29x7675, o29x7704, o29x7971, o29x7571, o29x8383, o29x8324, o29x8812, o29x8087,
   o29x7654, o29x8340, o29x8373, o29x7626, o29x7706, o29x8375, o29x7584, o29x8162, o29x8855,
   o29x7735, o29x8347, o29x7658, o29x8837, o29x8856, o29x8252, o29x8759] q29x8f4_part_0102
    q29x8f4_part_0103 q29x8f4_part_0108 q29x8f4_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0115 : Tree := (.leaf [o29x8227, o29x8301, o29x7654,
    o29x8367])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0116 : Tree := (.leaf
    [o29x8232,o29x8301,o29x8628,o29x8367,o29x8346])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0117 : Tree := (.leaf [o29x8227,o29x8581])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0118 : Tree := (.leaf [o29x8581,o29x8253])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0119 : Tree := (.split [o29x7680, o29x7627,
   o29x7589, o29x7590, o29x7591, o29x8260, o29x7624, o29x8445, o29x8263, o29x7847, o29x8647,
   o29x7662, o29x8316, o29x8268, o29x7664, o29x7571, o29x8341, o29x8835, o29x7615, o29x7735,
   o29x8640] q29x8f4_part_0115 q29x8f4_part_0116 q29x8f4_part_0117 q29x8f4_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0120 : Tree := (.leaf [o29x8260, o29x8232, o29x8812,
    o29x8341, o29x8861, o29x8640])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0121 : Tree := (.leaf [o29x7700,o29x8362,o29x7900])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0122 : Tree := (.leaf [o29x7627,o29x7893,o29x8260,o29x8640])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0123 : Tree := (.leaf [o29x7720,o29x7893,o29x8362])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0124 : Tree := (.split [o29x7680, o29x7910, o29x8258,
    o29x7591, o29x7624, o29x8396, o29x8263, o29x8316,
   o29x8353, o29x8268, o29x7664, o29x7665, o29x7675, o29x7676, o29x7571, o29x8858, o29x8859,
   o29x8628, o29x8687, o29x7626, o29x7706, o29x8449, o29x8855, o29x7735, o29x8860] q29x8f4_part_0120
    q29x8f4_part_0121 q29x8f4_part_0122 q29x8f4_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0125 : Tree := (.leaf
    [o29x8460,o29x7788,o29x8422,o29x7590,o29x7665,o29x8636,o29x7892])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0126 : Tree := (.leaf [o29x7624])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0127 : Tree := (.leaf [o29x7624])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0128 : Tree := (.leaf [o29x8436])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0129 : Tree := (.leaf [o29x8436])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0130 : Tree := (.split
    [o29x7720,o29x7788,o29x7680,o29x7847,o29x7892] q29x8f4_part_0126 q29x8f4_part_0127
    q29x8f4_part_0128 q29x8f4_part_0129)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0131 : Tree := (.split [o29x7709, o29x8297, o29x7880,
    o29x7645, o29x7755, o29x8546, o29x8293, o29x7969,
   o29x7633, o29x8261, o29x7594, o29x8450, o29x8233, o29x8265, o29x7791, o29x8829, o29x7989,
   o29x7761, o29x8352, o29x8665, o29x7987, o29x7984, o29x7602, o29x8298, o29x8137, o29x8296,
   o29x8080, o29x8846, o29x7604, o29x7838, o29x7961, o29x8857, o29x8279, o29x8249, o29x7574,
   o29x8842, o29x8638, o29x8394, o29x8165, o29x8169, o29x8856] q29x8f4_part_0119 q29x8f4_part_0124
    q29x8f4_part_0125 q29x8f4_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0132 : Tree := (.leaf [o29x7661, o29x8268])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0133 : Tree := (.leaf [o29x7661,o29x8268])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0134 : Tree := (.leaf [o29x7661,o29x8268])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0135 : Tree := (.leaf [o29x8139])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0136 : Tree := (.split [o29x7645, o29x7591, o29x8546,
    o29x8293, o29x8362, o29x7762, o29x8352,
   o29x7675, o29x7604, o29x7838, o29x8383, o29x7584, o29x8418] q29x8f4_part_0132 q29x8f4_part_0133
    q29x8f4_part_0134 q29x8f4_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0137 : Tree := (.leaf [o29x7645,
   o29x8352, o29x8301, o29x8360, o29x7735])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0138 : Tree := (.leaf
    [o29x7663,o29x7808,o29x8352,o29x8301,o29x8360,o29x7952])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0139 : Tree := (.leaf [o29x7756,o29x7808,o29x8642,o29x7838])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0140 : Tree := (.leaf [o29x7756,o29x7808,o29x8436,o29x7952])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0141 : Tree := (.split [o29x7591, o29x8362, o29x8331,
    o29x7762, o29x7974, o29x7675, o29x8082, o29x8383,
   o29x8488, o29x7892, o29x8139, o29x8768, o29x8856, o29x8252, o29x7978] q29x8f4_part_0137
    q29x8f4_part_0138 q29x8f4_part_0139 q29x8f4_part_0140)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0142 : Tree := (.leaf [o29x8362, o29x8352, o29x8814,
    o29x8394])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0143 : Tree := (.leaf [o29x8749,o29x8362,o29x8768])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0144 : Tree := (.leaf [o29x8416])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0145 : Tree := (.leaf [o29x8749,o29x8362,o29x8768])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0146 : Tree := (.split [o29x7645, o29x7756, o29x7762,
    o29x7768, o29x7604, o29x7838, o29x8436, o29x7952,
   o29x8139, o29x8856, o29x8418] q29x8f4_part_0142 q29x8f4_part_0143 q29x8f4_part_0144
    q29x8f4_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0147 : Tree := (.leaf [o29x7675])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0148 : Tree := (.leaf [o29x7675])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0149 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0150 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0151 : Tree := (.split [o29x7756, o29x8749, o29x8362,
    o29x7762, o29x7808, o29x8642, o29x7768, o29x8082,
   o29x8436, o29x7952, o29x8488, o29x7892, o29x8139, o29x8768, o29x8631, o29x8758, o29x8418]
    q29x8f4_part_0147 q29x8f4_part_0148 q29x8f4_part_0149 q29x8f4_part_0150)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0152 : Tree := (.split [o29x7720, o29x8637, o29x7680,
    o29x7893, o29x7910, o29x7589, o29x7880, o29x7755,
   o29x7624, o29x8261, o29x8450, o29x8264, o29x8265, o29x8493, o29x8316, o29x7761, o29x7599,
   o29x8353, o29x7648, o29x8163, o29x7602, o29x8504, o29x8296, o29x8687, o29x8638, o29x8165,
   o29x7706, o29x8395, o29x8375, o29x8162, o29x8855, o29x7658, o29x8208, o29x8656, o29x8420,
   o29x7736] q29x8f4_part_0136 q29x8f4_part_0141 q29x8f4_part_0146 q29x8f4_part_0151)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0153 : Tree := (.split [o29x8374, o29x8372, o29x8323,
    o29x8228, o29x7643, o29x8259, o29x8326, o29x7673,
   o29x7623, o29x8155, o29x7593, o29x7835, o29x8294, o29x8490, o29x7563, o29x7701, o29x8350,
   o29x8427, o29x8386, o29x8760, o29x8092, o29x7652, o29x8850, o29x8432, o29x7795, o29x7667,
   o29x8387, o29x7638, o29x8270, o29x8140, o29x8354, o29x7716, o29x8385, o29x8274, o29x7629,
   o29x7682, o29x8157, o29x8089, o29x8384, o29x8747, o29x8524, o29x8356, o29x8836, o29x8671,
   o29x8070, o29x8778, o29x8097, o29x8851, o29x8505, o29x8852, o29x8853, o29x8841, o29x8359,
   o29x8777, o29x8775, o29x8854] q29x8f4_part_0097 q29x8f4_part_0114 q29x8f4_part_0131
    q29x8f4_part_0152)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0154 : Tree := (.leaf [o29x7595, o29x7992, o29x7596,
    o29x8619, o29x8276])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0155 : Tree := (.leaf [o29x7595,o29x7992,o29x7596])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0156 : Tree := (.leaf [o29x8423,o29x7992,o29x8619])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0157 : Tree := (.leaf [o29x8423,o29x7790])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0158 : Tree := (.split [o29x8257, o29x8228, o29x7824,
    o29x8349, o29x7762, o29x8267,
   o29x8863, o29x7620, o29x7609, o29x8680, o29x8844, o29x8010, o29x8696, o29x8673, o29x8321]
    q29x8f4_part_0154 q29x8f4_part_0155 q29x8f4_part_0156 q29x8f4_part_0157)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0159 : Tree := (.leaf [o29x8228, o29x8267, o29x8680,
    o29x8844,
   o29x8010, o29x8356])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0160 : Tree := (.leaf [o29x8460])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0161 : Tree := (.leaf
    [o29x8228,o29x8423,o29x8267,o29x7727,o29x8680,o29x8010,o29x8673])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0162 : Tree := (.leaf [o29x8460])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0163 : Tree := (.split [o29x8257, o29x7589, o29x7745,
    o29x8349, o29x8268, o29x8863, o29x7620, o29x8752,
   o29x8843, o29x8696, o29x8321, o29x8840] q29x8f4_part_0159 q29x8f4_part_0160 q29x8f4_part_0161
    q29x8f4_part_0162)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0164 : Tree := (.leaf [o29x7992,
   o29x8515, o29x8267, o29x8530, o29x8619])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0166 : Tree := (.leaf
    [o29x8515,o29x8530,o29x7918,o29x8748,o29x8409,o29x8076])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0167 : Tree := (.leaf
    [o29x8530,o29x8748,o29x8725,o29x8409,o29x8461])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0168 : Tree := (.split [o29x8257, o29x8228, o29x8423,
    o29x7824, o29x8349, o29x7790, o29x7852, o29x7762,
   o29x7792, o29x7620, o29x8680, o29x8010, o29x8696, o29x7778, o29x7782] q29x8f4_part_0164
    q29x8f4_part_0165 q29x8f4_part_0166 q29x8f4_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0169 : Tree := (.leaf [o29x8257, o29x7824, o29x7790,
    o29x7620, o29x8680, o29x8844, o29x8010])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0170 : Tree := (.leaf [o29x8460,o29x8836,o29x8321,o29x8461])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0171 : Tree := (.leaf
    [o29x8257,o29x7790,o29x8530,o29x8406,o29x8409,o29x8844,o29x8461])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0172 : Tree := (.leaf [o29x8460,o29x8406,o29x7768,o29x8461])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0173 : Tree := (.split [o29x8423, o29x7852, o29x7762,
    o29x7727, o29x8863, o29x8748, o29x8249, o29x7778] q29x8f4_part_0169 q29x8f4_part_0170
    q29x8f4_part_0171 q29x8f4_part_0172)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0174 : Tree := (.split [o29x8227, o29x8258, o29x8293,
    o29x8260, o29x8328, o29x8262, o29x7758, o29x7753, o29x8845,
   o29x8832, o29x8352, o29x8666, o29x8006, o29x7764, o29x8379, o29x8433, o29x8833, o29x7665,
   o29x7897, o29x8296, o29x7668, o29x8237, o29x8636, o29x8239, o29x7943, o29x8437, o29x8241,
   o29x7798, o29x7961, o29x7799, o29x8145, o29x8219, o29x7577, o29x8438, o29x8073, o29x8862,
   o29x8835, o29x8414] q29x8f4_part_0158 q29x8f4_part_0163 q29x8f4_part_0168 q29x8f4_part_0173)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0175 : Tree := (.leaf [o29x8830])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0176 : Tree := (.leaf [o29x8830])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0177 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0178 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0179 : Tree := (.split [o29x8227, o29x7745, o29x8268,
    o29x7665, o29x8237, o29x8241, o29x8836,
   o29x8840] q29x8f4_part_0175 q29x8f4_part_0176 q29x8f4_part_0177 q29x8f4_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0180 : Tree := (.leaf [o29x8227, o29x8830])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0181 : Tree := (.leaf [o29x8080,o29x7689])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0182 : Tree := (.leaf [o29x7768])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0183 : Tree := (.leaf [o29x7768])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0184 : Tree := (.split [o29x8259, o29x8326, o29x7623,
    o29x8677, o29x8268, o29x7665, o29x8354, o29x8237,
   o29x8241, o29x8836, o29x7892] q29x8f4_part_0180 q29x8f4_part_0181 q29x8f4_part_0182
    q29x8f4_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0185 : Tree := (.leaf [o29x8227, o29x8836])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0186 : Tree := (.leaf [o29x8227,o29x7768,o29x8836])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0187 : Tree := (.leaf [o29x8227,o29x7768])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0188 : Tree := (.leaf [o29x7813,o29x7768])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0189 : Tree := (.split [o29x8262, o29x8429, o29x7665,
    o29x8237, o29x7771, o29x8239, o29x8241, o29x8013,
   o29x8461] q29x8f4_part_0185 q29x8f4_part_0186 q29x8f4_part_0187 q29x8f4_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0190 : Tree := (.leaf [o29x8268])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0191 : Tree := (.leaf [o29x7623,o29x8268])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0192 : Tree := (.leaf [o29x8239,o29x8013])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0193 : Tree := (.leaf [o29x8430])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0194 : Tree := (.split [o29x7893, o29x8259, o29x8326,
    o29x8262, o29x8429, o29x8156, o29x8237, o29x7768,
   o29x8436, o29x8241] q29x8f4_part_0190 q29x8f4_part_0191 q29x8f4_part_0192 q29x8f4_part_0193)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0195 : Tree := (.split [o29x8460, o29x8297, o29x8258,
    o29x8293, o29x8328, o29x7681, o29x7718, o29x8666,
   o29x7764, o29x8379, o29x8833, o29x7727, o29x8434, o29x8296, o29x7716, o29x8636, o29x7883,
   o29x8864] q29x8f4_part_0179 q29x8f4_part_0184 q29x8f4_part_0189 q29x8f4_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0196 : Tree := (.leaf [o29x8257, o29x7824, o29x8586,
    o29x8515, o29x7620])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0197 : Tree := (.leaf [o29x8257,o29x7768,o29x8680,o29x8461])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0198 : Tree := (.leaf
    [o29x7754,o29x8257,o29x8586,o29x8515,o29x7768])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0199 : Tree := (.leaf [o29x7754,o29x8586,o29x7768])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0200 : Tree := (.split [o29x8227, o29x8258, o29x8260,
    o29x8445, o29x7792, o29x8530, o29x7813,
   o29x7918, o29x8296, o29x8237, o29x8636, o29x8241, o29x8010, o29x8145, o29x8076, o29x8862,
   o29x8740] q29x8f4_part_0196 q29x8f4_part_0197 q29x8f4_part_0198 q29x8f4_part_0199)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0205 : Tree := (.split
    [o29x8460,o29x8227,o29x8237,o29x7768,o29x8461] q29x8f4_part_0201 q29x8f4_part_0202
    q29x8f4_part_0203 q29x8f4_part_0204)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0206 : Tree := (.leaf [o29x8444, o29x8257, o29x8237,
   o29x8010, o29x8145])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0207 : Tree := (.leaf
    [o29x8258,o29x8237,o29x8145,o29x8862,o29x8740,o29x8415])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0208 : Tree := (.leaf [o29x8444,o29x8397])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0209 : Tree := (.leaf [o29x8397,o29x8145,o29x8449,o29x8415])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0210 : Tree := (.split [o29x7754, o29x8227, o29x8445,
    o29x8586, o29x7792, o29x7763, o29x8530, o29x7813,
   o29x7768, o29x8408, o29x8065, o29x8076, o29x8441] q29x8f4_part_0206 q29x8f4_part_0207
    q29x8f4_part_0208 q29x8f4_part_0209)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0211 : Tree := (.leaf [o29x8441])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0212 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0213 : Tree := (.leaf [o29x8441,o29x8449])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0214 : Tree := (.leaf [o29x8441,o29x8449])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0215 : Tree := (.split
    [o29x8460,o29x7768,o29x8408,o29x8416,o29x8461] q29x8f4_part_0211 q29x8f4_part_0212
    q29x8f4_part_0213 q29x8f4_part_0214)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0216 : Tree := (.split [o29x8423, o29x8293, o29x8425,
    o29x7653, o29x8328, o29x8262, o29x7758, o29x8399,
   o29x7790, o29x7852, o29x8845, o29x7761, o29x7762, o29x8429, o29x8666, o29x7764, o29x8433,
   o29x7897, o29x8434, o29x7767, o29x8406, o29x7771, o29x8435, o29x8748, o29x7943, o29x8436,
   o29x8437, o29x8409, o29x7798, o29x8457, o29x7799, o29x8219, o29x8696, o29x8281, o29x8594,
   o29x7612, o29x7778, o29x8438, o29x8073, o29x8013, o29x7866, o29x8442, o29x8414, o29x8741,
   o29x7782] q29x8f4_part_0200 q29x8f4_part_0205 q29x8f4_part_0210 q29x8f4_part_0215)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0217 : Tree := (.leaf [o29x7718, o29x7716, o29x8237,
    o29x8241])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0218 : Tree := (.leaf [o29x8326,o29x7716,o29x8237,o29x8408])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0219 : Tree := (.leaf [o29x8408,o29x8435])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0220 : Tree := (.leaf [o29x7893,o29x8326,o29x8408])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0221 : Tree := (.split [o29x8293, o29x8406,
   o29x8013] q29x8f4_part_0217 q29x8f4_part_0218 q29x8f4_part_0219 q29x8f4_part_0220)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0222 : Tree := (.leaf [o29x8293,o29x8406,o29x8013])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0223 : Tree := (.leaf
    [o29x8379,o29x7729,o29x8171,o29x8139,o29x8415])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0224 : Tree := (.leaf [o29x8406,o29x8013])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0225 : Tree := (.leaf [o29x8397,o29x7729,o29x8406])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0226 : Tree := (.split [o29x7893,o29x8326,o29x8134,o29x8408]
    q29x8f4_part_0222 q29x8f4_part_0223 q29x8f4_part_0224 q29x8f4_part_0225)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0227 : Tree := (.leaf [o29x8435])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0228 : Tree := (.leaf [o29x8326])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0229 : Tree := (.leaf [o29x8424,o29x8441])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0230 : Tree := (.leaf [o29x8326])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0231 : Tree := (.split
    [o29x8397,o29x8406,o29x8408,o29x8013,o29x8449] q29x8f4_part_0227 q29x8f4_part_0228
    q29x8f4_part_0229 q29x8f4_part_0230)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0235 : Tree := (.leaf [o29x8525,o29x7953])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0236 : Tree := (.split
    [o29x7893,o29x8397,o29x8326,o29x8430,o29x8406,o29x8013] q29x8f4_part_0232 q29x8f4_part_0233
    q29x8f4_part_0234 q29x8f4_part_0235)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0237 : Tree := (.split [o29x8460, o29x8258, o29x7757,
    o29x8328, o29x8262, o29x8429, o29x7764, o29x7813,
   o29x7727, o29x8434, o29x7767, o29x7768, o29x8521, o29x8636, o29x7771, o29x7874, o29x7943,
   o29x7883, o29x8436, o29x8409, o29x8414, o29x8865, o29x8461] q29x8f4_part_0221 q29x8f4_part_0226
    q29x8f4_part_0231 q29x8f4_part_0236)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0238 : Tree := (.split [o29x7788, o29x7709, o29x7803,
    o29x8421, o29x8422, o29x7643, o29x7645, o29x7590,
   o29x7591, o29x8540, o29x7756, o29x7594, o29x8233, o29x8294, o29x8772, o29x8664, o29x8386,
   o29x8448, o29x8153, o29x8761, o29x8520, o29x8432, o29x7794, o29x8269, o29x7795, o29x8387,
   o29x8272, o29x8719, o29x7796, o29x7797, o29x8407, o29x7994, o29x8846, o29x7995, o29x8720,
   o29x8278, o29x8605, o29x8689, o29x8512, o29x8688, o29x8152, o29x7800, o29x7774, o29x7610,
   o29x8034, o29x8390, o29x8736, o29x8440, o29x8169, o29x8070, o29x7719, o29x8068] q29x8f4_part_0174
    q29x8f4_part_0195 q29x8f4_part_0216 q29x8f4_part_0237)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0239 : Tree := (.leaf [o29x8237, o29x8394])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0240 : Tree := (.leaf [o29x7680,o29x8155])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0241 : Tree := (.leaf [o29x8237])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0242 : Tree := (.leaf [o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0243 : Tree := (.split [o29x7590, o29x7591, o29x8293,
    o29x8092, o29x7664, o29x7667, o29x8270, o29x7629,
   o29x8407, o29x7689, o29x7690] q29x8f4_part_0239 q29x8f4_part_0240 q29x8f4_part_0241
    q29x8f4_part_0242)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0244 : Tree := (.leaf [o29x8155])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0245 : Tree := (.leaf [o29x8155])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0246 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0247 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0248 : Tree := (.split [o29x7680, o29x8264, o29x7667,
    o29x8270, o29x7629, o29x7838, o29x8116, o29x7689] q29x8f4_part_0244 q29x8f4_part_0245
    q29x8f4_part_0246 q29x8f4_part_0247)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0249 : Tree := (.leaf [o29x8293, o29x7667])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0250 : Tree := (.leaf [o29x7667])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0251 : Tree := (.leaf [o29x7764])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0252 : Tree := (.leaf [o29x8474,o29x7660])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0253 : Tree := (.split [o29x8421, o29x7590, o29x7591,
    o29x7747, o29x7725, o29x8269, o29x7943, o29x7689,
   o29x7690, o29x8068] q29x8f4_part_0249 q29x8f4_part_0250 q29x8f4_part_0251 q29x8f4_part_0252)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0254 : Tree := (.leaf [o29x7680, o29x7629, o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0255 : Tree := (.leaf [o29x7680,o29x7629])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0256 : Tree := (.leaf [o29x8431,o29x7943])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0257 : Tree := (.leaf [o29x7680,o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0258 : Tree := (.split [o29x7747, o29x7725, o29x8474,
    o29x8641, o29x8116, o29x7689, o29x8563, o29x7690,
   o29x7660] q29x8f4_part_0254 q29x8f4_part_0255 q29x8f4_part_0256 q29x8f4_part_0257)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0259 : Tree := (.split [o29x7788, o29x7643, o29x7645,
    o29x7623, o29x7847, o29x8233, o29x8665, o29x7987, o29x8430,
   o29x7795, o29x8295, o29x7638, o29x8140, o29x7729, o29x8272, o29x8074, o29x8070, o29x7649]
    q29x8f4_part_0243 q29x8f4_part_0248 q29x8f4_part_0253 q29x8f4_part_0258)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0260 : Tree := (.leaf [o29x7788])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0261 : Tree := (.leaf
    [o29x7589,o29x7648,o29x7604,o29x8768,o29x7658])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0262 : Tree := (.leaf [o29x7788])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0263 : Tree := (.leaf
    [o29x7589,o29x7757,o29x7648,o29x8272,o29x8082,o29x8768,o29x7658])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0264 : Tree := (.split [o29x7910, o29x8228, o29x8264,
    o29x7701, o29x7667,
   o29x8157, o29x7838, o29x8074, o29x7580, o29x8395, o29x7980, o29x8208] q29x8f4_part_0260
    q29x8f4_part_0261 q29x8f4_part_0262 q29x8f4_part_0263)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0265 : Tree := (.leaf [o29x8749, o29x8362,
   o29x8350])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0266 : Tree := (.leaf
    [o29x8749,o29x8362,o29x8350,o29x7808,o29x7706])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0267 : Tree := (.leaf [o29x7757,o29x8526])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0268 : Tree := (.leaf [o29x7757,o29x8749,o29x7808])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0269 : Tree := (.split [o29x7910, o29x7589, o29x8576,
    o29x7701, o29x7648, o29x8402, o29x8082, o29x8157,
   o29x7580, o29x8395, o29x8768, o29x7980, o29x7658, o29x8758] q29x8f4_part_0265 q29x8f4_part_0266
    q29x8f4_part_0267 q29x8f4_part_0268)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0270 : Tree := (.leaf [o29x7788, o29x7629, o29x8157,
    o29x8641])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0271 : Tree := (.leaf
    [o29x7910,o29x8526,o29x8576,o29x8395,o29x8768,o29x7658,o29x8758])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0272 : Tree := (.leaf [o29x7788,o29x8641,o29x7953,o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0273 : Tree := (.leaf
    [o29x7910,o29x8526,o29x8588,o29x8641,o29x7953,o29x7955,o29x8758])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0274 : Tree := (.split [o29x7757, o29x8398, o29x8402,
    o29x8272, o29x7942, o29x7580, o29x7698, o29x8632] q29x8f4_part_0270 q29x8f4_part_0271
    q29x8f4_part_0272 q29x8f4_part_0273)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0275 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0276 : Tree := (.leaf
    [o29x8749,o29x7808,o29x7974,o29x7648,o29x8588])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0277 : Tree := (.leaf
    [o29x8588,o29x8641,o29x7942,o29x7935,o29x7955])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0278 : Tree := (.leaf
    [o29x8577,o29x7974,o29x8588,o29x7942,o29x7955,o29x8657])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0279 : Tree := (.split [o29x7910, o29x7589, o29x7757,
    o29x8526, o29x8398, o29x8576, o29x7701, o29x8402,
   o29x8532, o29x8082, o29x8522, o29x8395, o29x8768, o29x7980, o29x7658] q29x8f4_part_0275
    q29x8f4_part_0276 q29x8f4_part_0277 q29x8f4_part_0278)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0280 : Tree := (.split [o29x7680, o29x7643, o29x7673,
    o29x7623, o29x7847, o29x7747, o29x8493, o29x8316,
   o29x7987, o29x8430, o29x8760, o29x7983, o29x8850, o29x7602, o29x7795, o29x8763, o29x7728,
   o29x7638, o29x8270, o29x8140, o29x8525, o29x8868, o29x8823, o29x7682, o29x8116, o29x7689,
   o29x8070, o29x7690, o29x7660, o29x8416, o29x8091, o29x8344, o29x8821, o29x8631, o29x8869,
   o29x8655, o29x8420, o29x7736] q29x8f4_part_0264 q29x8f4_part_0269 q29x8f4_part_0274
    q29x8f4_part_0279)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0281 : Tree := (.leaf [o29x8434, o29x7638, o29x7874,
    o29x8688, o29x8871])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0282 : Tree := (.leaf [o29x7623,o29x8474,o29x7953])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0283 : Tree := (.leaf [o29x7806,o29x8434,o29x7953])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0284 : Tree := (.leaf [o29x8474,o29x7953])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0285 : Tree := (.split [o29x8421, o29x7590,
   o29x8448, o29x7865] q29x8f4_part_0281 q29x8f4_part_0282 q29x8f4_part_0283 q29x8f4_part_0284)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0286 : Tree := (.leaf [o29x7590,o29x8295,o29x7689,o29x7865])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0287 : Tree := (.leaf [o29x8665,o29x8295,o29x7689,o29x7690])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0288 : Tree := (.leaf [o29x8421,o29x7590,o29x7865])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0289 : Tree := (.leaf [o29x8613,o29x7865])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0290 : Tree := (.split [o29x7623,o29x8474,o29x7953]
    q29x8f4_part_0286 q29x8f4_part_0287 q29x8f4_part_0288 q29x8f4_part_0289)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0291 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0292 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0293 : Tree := (.leaf [o29x7897,o29x8406])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0294 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0295 : Tree := (.split
    [o29x7806,o29x8421,o29x7590,o29x7764,o29x8474,o29x7953] q29x8f4_part_0291 q29x8f4_part_0292
    q29x8f4_part_0293 q29x8f4_part_0294)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0296 : Tree := (.leaf [o29x7590])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0297 : Tree := (.leaf [o29x8613])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0298 : Tree := (.leaf [o29x7590])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0299 : Tree := (.leaf [o29x7809,o29x7971])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0300 : Tree := (.split
    [o29x7806,o29x8474,o29x7959,o29x7953,o29x7865] q29x8f4_part_0296 q29x8f4_part_0297
    q29x8f4_part_0298 q29x8f4_part_0299)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0301 : Tree := (.split [o29x7788, o29x7643, o29x8423,
    o29x7847, o29x7747, o29x7725, o29x8430, o29x8431,
   o29x7729, o29x8272, o29x8641, o29x7943, o29x7674, o29x8116, o29x8074, o29x8870, o29x8488,
   o29x8440, o29x7968, o29x8563, o29x7955, o29x8415, o29x8068] q29x8f4_part_0285 q29x8f4_part_0290
    q29x8f4_part_0295 q29x8f4_part_0300)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0302 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0303 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0304 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0305 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0306 : Tree := (.split [o29x7788, o29x7680, o29x8641,
    o29x7689, o29x8440] q29x8f4_part_0302 q29x8f4_part_0303 q29x8f4_part_0304 q29x8f4_part_0305)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0307 : Tree := (.leaf [o29x7910, o29x8641, o29x8440,
    o29x7658])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0308 : Tree := (.leaf
    [o29x7910,o29x8576,o29x7974,o29x7856,o29x8395])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0309 : Tree := (.leaf [o29x8444,o29x7856,o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0310 : Tree := (.leaf
    [o29x8444,o29x7910,o29x7974,o29x7856,o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0311 : Tree := (.split [o29x7680, o29x7643, o29x7673,
    o29x8647, o29x8577, o29x8588, o29x8431, o29x8532,
   o29x7795, o29x8868, o29x8823, o29x7689, o29x8070, o29x7690, o29x8768, o29x8869, o29x8657]
    q29x8f4_part_0307 q29x8f4_part_0308 q29x8f4_part_0309 q29x8f4_part_0310)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0312 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0313 : Tree := (.leaf [o29x7971])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0314 : Tree := (.leaf [o29x7971,o29x7959])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0315 : Tree := (.leaf [o29x7971,o29x7959])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0316 : Tree := (.split
    [o29x7788,o29x8641,o29x7943,o29x8440,o29x7865] q29x8f4_part_0312 q29x8f4_part_0313
    q29x8f4_part_0314 q29x8f4_part_0315)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0317 : Tree := (.leaf [o29x7643, o29x8868,
   o29x8823, o29x7874, o29x7689, o29x8869])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0318 : Tree := (.leaf
    [o29x7754,o29x7910,o29x7689,o29x8768,o29x8869])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0319 : Tree := (.leaf [o29x7806,o29x7959,o29x7874,o29x8869])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0320 : Tree := (.leaf [o29x7754,o29x7806])
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0321 : Tree := (.split [o29x7680, o29x8444, o29x8647,
    o29x8588, o29x8431, o29x7856, o29x8590, o29x8532,
   o29x7971, o29x7943, o29x8440, o29x7865, o29x8657, o29x8661] q29x8f4_part_0317 q29x8f4_part_0318
    q29x8f4_part_0319 q29x8f4_part_0320)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0322 : Tree := (.split [o29x7623, o29x7757, o29x7850,
    o29x8526, o29x8398, o29x7847, o29x8658, o29x7747,
   o29x8493, o29x7853, o29x7725, o29x7987, o29x8430, o29x7983, o29x8402, o29x8520, o29x7728,
   o29x7729, o29x8525, o29x8474, o29x8453, o29x8613, o29x8776, o29x8116, o29x8074, o29x8643,
   o29x8522, o29x7942, o29x7953, o29x8488, o29x8563, o29x7963, o29x7955, o29x8068, o29x8416,
   o29x8091, o29x8821, o29x8631, o29x7980, o29x8128, o29x8655, o29x8632, o29x8420, o29x7736,
   o29x7870] q29x8f4_part_0306 q29x8f4_part_0311 q29x8f4_part_0316 q29x8f4_part_0321)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0323 : Tree := (.split [o29x8460, o29x8637, o29x8323,
    o29x7893, o29x8297, o29x8258, o29x7880, o29x8259,
   o29x8326, o29x8540, o29x7756, o29x7681, o29x7593, o29x8265, o29x8829, o29x7989, o29x7761,
   o29x7600, o29x8134, o29x7984, o29x7726, o29x7603, o29x7727, o29x7857, o29x8137, o29x8007,
   o29x8296, o29x8156, o29x8820, o29x7768, o29x8636, o29x8846, o29x7605, o29x8366, o29x8436,
   o29x8753, o29x8133, o29x8088, o29x7909, o29x8687, o29x8638, o29x7892, o29x8754, o29x8169,
   o29x8139, o29x8097, o29x8136, o29x8505, o29x8630, o29x8866, o29x8867, o29x8854] q29x8f4_part_0259
    q29x8f4_part_0280 q29x8f4_part_0301 q29x8f4_part_0322)
/-- Generated certificate helper. -/
noncomputable def q29x8f4_part_0324 : Tree := (.split [] q29x8f4_part_0076 q29x8f4_part_0153
    q29x8f4_part_0238 q29x8f4_part_0323)

/-- Generated certificate tree. -/
noncomputable def q29x8f4 : Tree := q29x8f4_part_0324
theorem okq29x8f4 : (covered 29 dirs29 (4, 0, 4) (0, 0, 1) (1, 1, 0) q29x8f4 |||
  (sunMask% [
      "2z64/800004z11/2z26/41z68/8z120/4400008z128/24a2z38/2002z23/241000000008200000",
      "008001z104/1z34/4z64/1z117/4z204/4z52/82z55/8z462/1z163/401z16/4z40/8000000028",
      "c004z14/c0040000001c008z14/300200020004z28/a00c40000004z28/162000000000c4z31/8",
      "400008802z222/4z108/8z230/8z18/1z508/2z192/208001z38/80008z37/9z13/18004z47/82",
      "001z38/2001z23/8008002z36/1z56/8z61/8001z47/20608081z17/2081z236/2z64/8z37/2z1",
      "9/1z89/2z107/40004z21/802500004z70/2008z78/20280000009400000002804z117/1z46/1z",
      "64/4z82/2z99/20400000002z134/2z25/8z76/20084z29/42z42/44004z560/10000000004z10",
      "9/104z67/2z28/4z11/8z434/82z85/8z19/1004z74/4z244/1000002z649/2008z74/8z30/c45",
      "z28/22z39/88204100000000014z325/2z20/4z59/8z15/81z310/22z28/4z117/8z81/2z121/1",
      "z298/8z37/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
