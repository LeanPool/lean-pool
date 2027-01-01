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


/-- Subdivision tree `q29x8f2` for the tripleq29x8face2 case. -/
noncomputable def q29x8f2_part_0000 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0001 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0002 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0003 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0004 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0005 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0006 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0007 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0008 : Tree := (.leaf
    [o29x8444,o29x7790,o29x8688,o29x7686,o29x8066])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0009 : Tree := (.split [o29x8227, o29x8479, o29x7653,
    o29x8684, o29x7633, o29x8652, o29x8262, o29x7956,
   o29x7661, o29x7791, o29x8386, o29x8428, o29x8472, o29x8447, o29x7984, o29x7793, o29x8268,
   o29x7664, o29x7665, o29x7897, o29x7797, o29x8064, o29x8157, o29x7674, o29x8337, o29x8685,
   o29x7684, o29x7575, o29x8686, o29x8438, o29x8073, o29x8687, o29x8440, o29x8452, o29x8067]
    q29x8f2_part_0005 q29x8f2_part_0006 q29x8f2_part_0007 q29x8f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0010 : Tree := (.split [o29x8637, o29x8257, o29x8421,
    o29x8228, o29x8293, o29x8260, o29x7804, o29x7634,
   o29x8349, o29x7938, o29x7826, o29x7989, o29x8352, o29x8499, o29x8446, o29x8006, o29x8677,
   o29x8659, o29x8619, o29x8404, o29x8007, o29x8029, o29x7668, o29x8678, o29x8679, o29x8009,
   o29x8437, o29x8680, o29x8010, o29x8041, o29x7922, o29x8681, o29x8011, o29x8309, o29x8682,
   o29x8653, o29x7640, o29x8012, o29x8013, o29x8683, o29x8014, o29x7713] q29x8f2_part_0002
    q29x8f2_part_0003 q29x8f2_part_0004 q29x8f2_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0011 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0012 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0013 : Tree := (.leaf
    [o29x7804,o29x8621,o29x8337,o29x8691,o29x8683,o29x8068])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0014 : Tree := (.leaf
    [o29x7804,o29x8621,o29x8691,o29x8068,o29x8417])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0015 : Tree := (.split [o29x8258, o29x8259, o29x8690,
    o29x7835, o29x7562, o29x8294,
   o29x8296, o29x7796, o29x8275, o29x8636, o29x8290, o29x7674, o29x8688, o29x8242, o29x7609,
   o29x7800, o29x8073, o29x8440, o29x8012, o29x8148] q29x8f2_part_0011 q29x8f2_part_0012
    q29x8f2_part_0013 q29x8f2_part_0014)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0016 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0017 : Tree := (.leaf [o29x8402,
   o29x7800, o29x8343])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0018 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0019 : Tree := (.leaf
    [o29x8444,o29x7634,o29x7790,o29x8402,o29x7794])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0020 : Tree := (.leaf
    [o29x8444,o29x7634,o29x8402,o29x7794,o29x7986,o29x8343])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0021 : Tree := (.split [o29x7804, o29x8690, o29x8652,
    o29x7835, o29x7938, o29x8499, o29x8428, o29x7924,
   o29x7897, o29x8296, o29x7797, o29x7769, o29x8621, o29x8636, o29x8064, o29x8678, o29x7674,
   o29x8688, o29x8337, o29x8073, o29x8440, o29x8012, o29x8067, o29x8068] q29x8f2_part_0017
    q29x8f2_part_0018 q29x8f2_part_0019 q29x8f2_part_0020)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0022 : Tree := (.leaf [o29x7803, o29x8540, o29x8546,
   o29x7738, o29x8407])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0023 : Tree := (.leaf
    [o29x8258,o29x7769,o29x7609,o29x8012,o29x8683])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0024 : Tree := (.leaf
    [o29x7803,o29x8540,o29x8546,o29x7769,o29x7609])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0025 : Tree := (.leaf
    [o29x7803,o29x8540,o29x8546,o29x7738,o29x8407,o29x8219])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0026 : Tree := (.split [o29x8425, o29x7804, o29x8690,
    o29x7835, o29x8428, o29x8402, o29x7794, o29x7795,
   o29x7897, o29x8296, o29x8275, o29x7797, o29x8621, o29x8688, o29x7800, o29x8691, o29x8073,
   o29x8440, o29x8148, o29x8343, o29x8068, o29x8417] q29x8f2_part_0022 q29x8f2_part_0023
    q29x8f2_part_0024 q29x8f2_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0027 : Tree := (.split [o29x8637, o29x8227, o29x8257,
    o29x8421, o29x8422, o29x8228, o29x7590, o29x7591,
   o29x8293, o29x7653, o29x8262, o29x8349, o29x7661, o29x7826, o29x8427, o29x8352, o29x8386,
   o29x7600, o29x8006, o29x8447, o29x8448, o29x7967, o29x8619, o29x8268, o29x7603, o29x8269,
   o29x7665, o29x8137, o29x8007, o29x7668, o29x7767, o29x8679, o29x8277, o29x8689, o29x8437,
   o29x8680, o29x7684, o29x8010, o29x7575, o29x8146, o29x7686, o29x8438, o29x8021, o29x7615,
   o29x7717, o29x8321] q29x8f2_part_0015 q29x8f2_part_0016 q29x8f2_part_0021 q29x8f2_part_0026)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0028 : Tree := (.split [o29x7788, o29x8662, o29x7824,
    o29x8231, o29x8456, o29x7992, o29x7758,
    o29x7596, o29x8663, o29x7753, o29x8232, o29x8664, o29x8377, o29x8464, o29x8665, o29x8515,
    o29x8267, o29x7601, o29x8429, o29x8666, o29x8667, o29x8289, o29x8668, o29x7567, o29x8434,
    o29x7716, o29x7994, o29x8276, o29x7604, o29x7995, o29x8669, o29x8278, o29x7606, o29x7620,
    o29x7608, o29x7996, o29x8670, o29x7998, o29x8000, o29x7940, o29x8002, o29x7613, o29x8671,
    o29x8394, o29x8672, o29x7582, o29x8004, o29x8005, o29x8673, o29x8674, o29x8675, o29x8676]
    q29x8f2_part_0000 q29x8f2_part_0001 q29x8f2_part_0010 q29x8f2_part_0027)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0029 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0030 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0031 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0032 : Tree := (.leaf [o29x7644,o29x8498,o29x8425])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0033 : Tree := (.leaf
    [o29x8422,o29x8425,o29x7758,o29x8713,o29x7897,o29x7577,o29x8411,o29x7863])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0034 : Tree := (.split [o29x8710, o29x8227, o29x8293,
    o29x8231, o29x8232, o29x7793, o29x8617, o29x8404, o29x7924,
   o29x8711, o29x7769, o29x8679, o29x8605, o29x8712, o29x8653] q29x8f2_part_0030 q29x8f2_part_0031
    q29x8f2_part_0032 q29x8f2_part_0033)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0035 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0036 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0037 : Tree := (.leaf [o29x7848,o29x8424])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0038 : Tree := (.leaf [o29x8424,o29x8425])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0039 : Tree := (.split [o29x7644, o29x8710, o29x8498,
    o29x8231, o29x8492, o29x7929, o29x8617, o29x7569] q29x8f2_part_0035 q29x8f2_part_0036
    q29x8f2_part_0037 q29x8f2_part_0038)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0040 : Tree := (.leaf [o29x8710, o29x8227, o29x8231,
   o29x8713, o29x8191, o29x7793])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0041 : Tree := (.leaf [o29x7644,o29x8710])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0042 : Tree := (.leaf
    [o29x7805,o29x8191,o29x7793,o29x8715,o29x8716,o29x8717])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0043 : Tree := (.leaf [o29x8710,o29x7805,o29x8227,o29x7793])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0044 : Tree := (.split [o29x8491, o29x7848, o29x8498,
    o29x8397, o29x8422, o29x8574, o29x8424, o29x8425,
   o29x8492, o29x7759, o29x7939, o29x7911, o29x8482, o29x7813, o29x8617, o29x7815, o29x8712,
   o29x8564, o29x8602, o29x8714, o29x7786, o29x8037] q29x8f2_part_0040 q29x8f2_part_0041
    q29x8f2_part_0042 q29x8f2_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0045 : Tree := (.leaf [o29x8042,
   o29x8231, o29x8232, o29x7613])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0046 : Tree := (.leaf
    [o29x8397,o29x8574,o29x8231,o29x8617,o29x8417])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0047 : Tree := (.leaf [o29x7805,o29x8617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0048 : Tree := (.leaf
    [o29x8397,o29x7756,o29x8328,o29x8231,o29x8719,o29x8720,o29x7801,o29x7613])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0049 : Tree := (.split [o29x8710, o29x8491, o29x8498,
    o29x8227, o29x8422, o29x8424, o29x8425, o29x7789,
   o29x7939, o29x7793, o29x8403, o29x8679, o29x8605, o29x8718, o29x8653] q29x8f2_part_0045
    q29x8f2_part_0046 q29x8f2_part_0047 q29x8f2_part_0048)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0050 : Tree := (.split [o29x8444, o29x8257, o29x7843,
    o29x8260, o29x7804, o29x7634, o29x7824, o29x8456, o29x7938,
   o29x8586, o29x7842, o29x7792, o29x7836, o29x8499, o29x8665, o29x8515, o29x8267, o29x7601,
   o29x8530, o29x8472, o29x8447, o29x8448, o29x8677, o29x8619, o29x8028, o29x8029, o29x8511,
   o29x8704, o29x7930, o29x8064, o29x7997, o29x8010, o29x7940, o29x8063, o29x8469, o29x7778,
   o29x8705, o29x8012, o29x8606, o29x8030, o29x7782, o29x8067, o29x8050, o29x8706, o29x8675,
   o29x8707, o29x8708, o29x8608, o29x8620, o29x8709, o29x7787, o29x8031, o29x8033] q29x8f2_part_0034
    q29x8f2_part_0039 q29x8f2_part_0044 q29x8f2_part_0049)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0051 : Tree := (.leaf [o29x8710, o29x8231, o29x7596,
    o29x7792,
   o29x8515, o29x7569, o29x8704, o29x7997])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0052 : Tree := (.leaf
    [o29x8710,o29x7558,o29x7618,o29x7848,o29x8727])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0053 : Tree := (.leaf [o29x7558,o29x7848,o29x8498,o29x8590])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0054 : Tree := (.leaf
    [o29x8710,o29x7848,o29x8498,o29x8231,o29x7792,o29x7997,o29x8728])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0055 : Tree := (.split [o29x7644, o29x8257, o29x7843,
    o29x8260, o29x7651,
   o29x7836, o29x8724, o29x7815, o29x8711, o29x8054, o29x8679, o29x8277, o29x8725, o29x8063,
   o29x7778, o29x8726, o29x8717, o29x7616] q29x8f2_part_0051 q29x8f2_part_0052 q29x8f2_part_0053
    q29x8f2_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0056 : Tree := (.leaf [o29x8260, o29x8730, o29x7569,
    o29x8679,
   o29x8063, o29x7616])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0057 : Tree := (.leaf [o29x7562,o29x8730,o29x7569,o29x8056])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0058 : Tree := (.leaf [o29x7848,o29x8730,o29x8056,o29x8063])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0059 : Tree := (.leaf
    [o29x7848,o29x8260,o29x8515,o29x8056,o29x8063,o29x7616])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0060 : Tree := (.split [o29x7644, o29x7558, o29x7618,
    o29x8257, o29x7886, o29x7887, o29x8304, o29x7858,
   o29x8727, o29x8277, o29x8725, o29x8729] q29x8f2_part_0056 q29x8f2_part_0057 q29x8f2_part_0058
    q29x8f2_part_0059)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0061 : Tree := (.leaf [o29x7644, o29x8257, o29x8260,
   o29x8619])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0062 : Tree := (.leaf [o29x7644,o29x8257,o29x7809])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0063 : Tree := (.leaf
    [o29x7809,o29x8425,o29x8518,o29x8619,o29x8733])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0064 : Tree := (.leaf
    [o29x7644,o29x8257,o29x7809,o29x8425,o29x8619])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0065 : Tree := (.split [o29x7558, o29x7848, o29x8498,
    o29x8317, o29x7559, o29x7849, o29x8515, o29x8590,
   o29x7815, o29x8056, o29x8063, o29x8731, o29x8732] q29x8f2_part_0061 q29x8f2_part_0062
    q29x8f2_part_0063 q29x8f2_part_0064)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0066 : Tree := (.leaf [o29x7644, o29x7886, o29x8424,
    o29x8425, o29x7651, o29x8529,
   o29x7567, o29x7997, o29x8608, o29x8717])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0067 : Tree := (.leaf
    [o29x7644,o29x7558,o29x7886,o29x8056,o29x8717])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0068 : Tree := (.leaf
    [o29x7807,o29x8317,o29x7886,o29x8423,o29x8425,o29x8056])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0069 : Tree := (.leaf
    [o29x7886,o29x8424,o29x8425,o29x8529,o29x7813,o29x8716,o29x7997,o29x8675])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0070 : Tree := (.split [o29x7848, o29x8498, o29x8444,
    o29x8257, o29x7843, o29x8260, o29x7842, o29x7836,
   o29x8499, o29x8515, o29x8267, o29x8448, o29x8677, o29x8590, o29x7815, o29x8619, o29x8029,
   o29x7858, o29x7925, o29x8728, o29x8063, o29x8543, o29x7778, o29x8030, o29x8564, o29x8060,
   o29x7787, o29x8031] q29x8f2_part_0066 q29x8f2_part_0067 q29x8f2_part_0068 q29x8f2_part_0069)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0071 : Tree := (.split [o29x8491, o29x8397, o29x8574,
    o29x8503, o29x7634, o29x8027, o29x8492, o29x7595,
   o29x7938, o29x7888, o29x7759, o29x7939, o29x8721, o29x8611, o29x8266, o29x8191, o29x7636,
   o29x7601, o29x7929, o29x8482, o29x8500, o29x8472, o29x8603, o29x8447, o29x8617, o29x8192,
   o29x8715, o29x7993, o29x8547, o29x8616, o29x7913, o29x7930, o29x8064, o29x7606, o29x7862,
   o29x7798, o29x8712, o29x7678, o29x8551, o29x8722, o29x8048, o29x8705, o29x7864, o29x8012,
   o29x8606, o29x8180, o29x8602, o29x8049, o29x8050, o29x7869, o29x8620, o29x8709, o29x8514,
   o29x7786, o29x8723, o29x8037] q29x8f2_part_0055 q29x8f2_part_0060 q29x8f2_part_0065
    q29x8f2_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0072 : Tree := (.leaf [o29x8191, o29x7793, o29x8514])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0073 : Tree := (.leaf
    [o29x7849,o29x8191,o29x7636,o29x8518,o29x8056,o29x8180])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0074 : Tree := (.leaf
    [o29x7849,o29x8575,o29x8430,o29x8518,o29x8056])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0075 : Tree := (.leaf
    [o29x8430,o29x8531,o29x8518,o29x7793,o29x8514])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0076 : Tree := (.split [o29x7886, o29x8424, o29x7824,
    o29x7813, o29x8447,
   o29x8448, o29x8709] q29x8f2_part_0072 q29x8f2_part_0073 q29x8f2_part_0074 q29x8f2_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0077 : Tree := (.leaf [o29x8317, o29x8448])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0078 : Tree := (.leaf [o29x8317])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0079 : Tree := (.leaf [o29x8317])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0080 : Tree := (.leaf [o29x8448,o29x8407])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0081 : Tree := (.split [o29x7807, o29x7849, o29x7886,
    o29x8575, o29x7636, o29x8447, o29x8518, o29x8056,
   o29x8180] q29x8f2_part_0077 q29x8f2_part_0078 q29x8f2_part_0079 q29x8f2_part_0080)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0082 : Tree := (.leaf [o29x8447, o29x8448])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0083 : Tree := (.leaf [o29x8622,o29x8618,o29x7636,o29x8447])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0084 : Tree := (.leaf [o29x8478,o29x8448])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0085 : Tree := (.leaf [o29x8447,o29x8448])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0086 : Tree := (.split [o29x7807, o29x7849, o29x7886,
    o29x8575, o29x8430, o29x8518, o29x8407, o29x8056] q29x8f2_part_0082 q29x8f2_part_0083
    q29x8f2_part_0084 q29x8f2_part_0085)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0087 : Tree := (.leaf [o29x8056, o29x8514])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0088 : Tree := (.leaf [o29x7849,o29x8056])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0089 : Tree := (.leaf [o29x7807,o29x7849,o29x8056])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0090 : Tree := (.leaf [o29x7807,o29x8056,o29x8514])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0091 : Tree := (.split [o29x8424, o29x7824, o29x7931,
    o29x8430, o29x7813, o29x8447, o29x8448, o29x8531,
   o29x8518, o29x7793, o29x8709] q29x8f2_part_0087 q29x8f2_part_0088 q29x8f2_part_0089
    q29x8f2_part_0090)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0092 : Tree := (.split [o29x8491, o29x7805, o29x8498,
    o29x8444, o29x8397, o29x7843, o29x8574, o29x8423,
   o29x7809, o29x8425, o29x8503, o29x8492, o29x8456, o29x7789, o29x7938, o29x7888, o29x7759,
   o29x7939, o29x7842, o29x8499, o29x8515, o29x8482, o29x8603, o29x8590, o29x8617, o29x7815,
   o29x8619, o29x7925, o29x8715, o29x7993, o29x8616, o29x7913, o29x7930, o29x8621, o29x7862,
   o29x8716, o29x8728, o29x8722, o29x7801, o29x7864, o29x8012, o29x8606, o29x8564, o29x8602,
   o29x8060, o29x7786, o29x7787] q29x8f2_part_0076 q29x8f2_part_0081 q29x8f2_part_0086
    q29x8f2_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0093 : Tree := (.leaf [o29x8710, o29x8227, o29x8328,
    o29x8720, o29x8736])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0094 : Tree := (.leaf [o29x8710,o29x8227,o29x8716])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0095 : Tree := (.leaf
    [o29x7590,o29x7760,o29x7762,o29x8550,o29x8482,o29x8720,o29x8716,o29x8736])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0096 : Tree := (.leaf
    [o29x8710,o29x8227,o29x8328,o29x8550,o29x8716,o29x8736])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0097 : Tree := (.split [o29x7756, o29x8260, o29x7804,
    o29x7930, o29x8605, o29x8670, o29x8735,
   o29x8606, o29x8284] q29x8f2_part_0093 q29x8f2_part_0094 q29x8f2_part_0095 q29x8f2_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0098 : Tree := (.leaf [o29x8574, o29x7634, o29x8006,
    o29x8617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0099 : Tree := (.leaf [o29x8574,o29x7634,o29x8191,o29x8617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0100 : Tree := (.leaf [o29x8574,o29x8617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0101 : Tree := (.leaf [o29x7756])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0102 : Tree := (.split [o29x8260, o29x7938, o29x8550,
    o29x8482, o29x8603, o29x7930, o29x8605, o29x8716,
   o29x7997, o29x8735, o29x8606] q29x8f2_part_0098 q29x8f2_part_0099 q29x8f2_part_0100
    q29x8f2_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0103 : Tree := (.leaf [o29x7756, o29x7760, o29x8518,
    o29x7951, o29x8670, o29x8736])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0104 : Tree := (.leaf
    [o29x8574,o29x8423,o29x8518,o29x8617,o29x7997])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0105 : Tree := (.leaf
    [o29x7807,o29x8423,o29x7756,o29x7760,o29x8518,o29x7951,o29x8736])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0106 : Tree := (.leaf
    [o29x7807,o29x8423,o29x7756,o29x7760,o29x8518,o29x7817,o29x7951,o29x8736])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0107 : Tree := (.split [o29x7809, o29x7938, o29x8550,
    o29x8482, o29x8603, o29x7930, o29x8605, o29x8716,
   o29x8606, o29x8596] q29x8f2_part_0103 q29x8f2_part_0104 q29x8f2_part_0105 q29x8f2_part_0106)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0108 : Tree := (.leaf [o29x7788,
   o29x7807, o29x8398])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0109 : Tree := (.leaf [o29x8328,o29x8603,o29x8606])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0110 : Tree := (.leaf
    [o29x7807,o29x8398,o29x8603,o29x8518,o29x8604,o29x8606])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0111 : Tree := (.leaf [o29x7807,o29x8398,o29x8604])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0112 : Tree := (.split [o29x7590, o29x7756, o29x7809,
    o29x7760, o29x7762, o29x8550, o29x8482, o29x7951,
   o29x8720, o29x8605, o29x8716, o29x8670, o29x8736, o29x8735, o29x8284] q29x8f2_part_0108
    q29x8f2_part_0109 q29x8f2_part_0110 q29x8f2_part_0111)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0113 : Tree := (.split [o29x8491, o29x7805, o29x8498,
    o29x8444, o29x8257, o29x8397, o29x8422, o29x7843,
   o29x8424, o29x8425, o29x7824, o29x8492, o29x8456, o29x7789, o29x8663, o29x7759, o29x7939,
   o29x7853, o29x7842, o29x8529, o29x7901, o29x8499, o29x8515, o29x8430, o29x8472, o29x7813,
   o29x8447, o29x8448, o29x7793, o29x8403, o29x7815, o29x7918, o29x8511, o29x8734, o29x8064,
   o29x8435, o29x8591, o29x7801, o29x7864, o29x8564, o29x8608, o29x8709, o29x8514, o29x7786,
   o29x7787] q29x8f2_part_0097 q29x8f2_part_0102 q29x8f2_part_0107 q29x8f2_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0114 : Tree := (.split [o29x7630, o29x8255, o29x8256,
    o29x8421, o29x8584, o29x8684, o29x8517, o29x7841,
   o29x7810, o29x8607, o29x8573, o29x7826, o29x7827, o29x8400, o29x8446, o29x7917, o29x8589,
   o29x8401, o29x8017, o29x8600, o29x7923, o29x8018, o29x8692, o29x8519, o29x7771, o29x8693,
   o29x7919, o29x8678, o29x8290, o29x8694, o29x8695, o29x8696, o29x8455, o29x7922, o29x8697,
   o29x8698, o29x8686, o29x7776, o29x8019, o29x8682, o29x8020, o29x8699, o29x7779, o29x8021,
   o29x8544, o29x8441, o29x8022, o29x7780, o29x8452, o29x7907, o29x8567, o29x7920, o29x8443,
   o29x8673, o29x7783, o29x8700, o29x8023, o29x8701, o29x8702, o29x8703, o29x8024] q29x8f2_part_0050
    q29x8f2_part_0071 q29x8f2_part_0092 q29x8f2_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0115 : Tree := (.leaf [o29x8231, o29x7596, o29x7609])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0116 : Tree := (.leaf [o29x8444,o29x7596,o29x8321])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0117 : Tree := (.leaf [o29x8444,o29x8076,o29x8741])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0118 : Tree := (.leaf [o29x7643,o29x8741])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0119 : Tree := (.split [o29x7803, o29x8540, o29x8546,
    o29x7595, o29x8267, o29x7601, o29x8268, o29x8219, o29x8417] q29x8f2_part_0115 q29x8f2_part_0116
    q29x8f2_part_0117 q29x8f2_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0120 : Tree := (.leaf [o29x7803, o29x8540, o29x7634,
    o29x8690, o29x7596, o29x8268])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0121 : Tree := (.leaf
    [o29x7634,o29x8690,o29x7596,o29x8268,o29x7686,o29x8012])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0122 : Tree := (.leaf
    [o29x8540,o29x7634,o29x8042,o29x8530,o29x8219,o29x8741])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0123 : Tree := (.leaf
    [o29x7803,o29x8540,o29x7756,o29x8530,o29x8742,o29x8219,o29x8741])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0124 : Tree := (.split [o29x8444, o29x8231, o29x8456,
    o29x7938, o29x8232, o29x8499, o29x8267, o29x7601,
   o29x8678, o29x7943] q29x8f2_part_0120 q29x8f2_part_0121 q29x8f2_part_0122 q29x8f2_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0125 : Tree := (.leaf [o29x7803, o29x7601])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0126 : Tree := (.leaf [o29x7843,o29x7601])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0127 : Tree := (.leaf [o29x7843])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0129 : Tree := (.split [o29x8540, o29x7756, o29x8231,
    o29x8456, o29x8499, o29x8267, o29x8530, o29x8719,
   o29x8678, o29x8742, o29x7943, o29x8219, o29x7801, o29x8019, o29x8076, o29x7781] q29x8f2_part_0125
    q29x8f2_part_0126 q29x8f2_part_0127 q29x8f2_part_0128)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0130 : Tree := (.leaf [o29x7852, o29x8267, o29x8636])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0131 : Tree := (.leaf [o29x8456,o29x8267,o29x8239])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0132 : Tree := (.leaf [o29x8456,o29x7852,o29x8019])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0133 : Tree := (.leaf [o29x7852,o29x8636,o29x8019])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0134 : Tree := (.split [o29x7803, o29x7643, o29x8423,
    o29x8540, o29x7756, o29x8530, o29x8719, o29x7943,
   o29x8219, o29x8076, o29x8741] q29x8f2_part_0130 q29x8f2_part_0131 q29x8f2_part_0132
    q29x8f2_part_0133)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0135 : Tree := (.split [o29x8637, o29x8227, o29x8421,
    o29x8422, o29x8228, o29x7645, o29x7591, o29x8293, o29x8260,
   o29x8328, o29x8262, o29x7594, o29x7824, o29x7956, o29x8349, o29x7992, o29x7758, o29x7790,
   o29x7661, o29x8352, o29x8386, o29x8428, o29x8665, o29x8006, o29x8738, o29x7967, o29x8402,
   o29x7795, o29x7665, o29x8739, o29x8296, o29x7668, o29x7767, o29x8237, o29x8015, o29x8679,
   o29x8278, o29x8688, o29x8241, o29x7620, o29x7608, o29x8680, o29x7577, o29x7613, o29x8691,
   o29x8438, o29x8073, o29x8740, o29x7839, o29x8440, o29x8443, o29x8673, o29x8676] q29x8f2_part_0119
    q29x8f2_part_0124 q29x8f2_part_0129 q29x8f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0136 : Tree := (.leaf [o29x8662, o29x8402, o29x8015])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0137 : Tree := (.leaf
    [o29x8662,o29x8015,o29x8693,o29x8699,o29x8567,o29x8014])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0138 : Tree := (.leaf [o29x8402,o29x8015,o29x8693,o29x8699])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0139 : Tree := (.leaf
    [o29x7594,o29x8402,o29x8237,o29x8015,o29x8241,o29x8699,o29x7781])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0140 : Tree := (.split [o29x8228, o29x7843, o29x8328,
    o29x7633, o29x7634, o29x8042, o29x8262,
   o29x7956, o29x8349, o29x7938, o29x8232, o29x7790, o29x7661, o29x7601, o29x7665, o29x8669,
   o29x8278, o29x7674, o29x8688, o29x7608, o29x8245, o29x7577, o29x7613, o29x8691, o29x8438,
   o29x8073, o29x8687, o29x8012, o29x8004, o29x8443] q29x8f2_part_0136 q29x8f2_part_0137
    q29x8f2_part_0138 q29x8f2_part_0139)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0141 : Tree := (.leaf [o29x8228, o29x8662, o29x7633,
    o29x8042, o29x8262,
   o29x8349, o29x7596, o29x7790, o29x8278, o29x7674, o29x7608, o29x8438, o29x8073])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0142 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0143 : Tree := (.leaf
    [o29x8422,o29x8042,o29x7810,o29x7790,o29x7613])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0144 : Tree := (.leaf [o29x8422, o29x8228, o29x8042,
    o29x8262, o29x8349, o29x7810, o29x7790, o29x8688,
   o29x8074, o29x7608, o29x7613, o29x8438, o29x8073])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0145 : Tree := (.split [o29x7843, o29x8328, o29x7634,
    o29x8573, o29x7938, o29x8232, o29x7661, o29x7601,
   o29x8693, o29x8071, o29x8245, o29x7774, o29x7577, o29x8698, o29x8699, o29x8012, o29x8567,
   o29x8014, o29x8004, o29x8443] q29x8f2_part_0141 q29x8f2_part_0142 q29x8f2_part_0143
    q29x8f2_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0146 : Tree := (.leaf [o29x7634,
   o29x7661, o29x7601, o29x7795, o29x8720, o29x7943, o29x8074, o29x7774, o29x8438, o29x8567])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0147 : Tree := (.leaf
    [o29x7630,o29x7634,o29x7601,o29x8720,o29x7774,o29x8567])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0148 : Tree := (.leaf
    [o29x8491,o29x8498,o29x8397,o29x7756,o29x7634,o29x8720,o29x7801,o29x8567])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0149 : Tree := (.leaf
    [o29x8491,o29x7590,o29x7756,o29x7661,o29x8402,o29x7774,o29x7801])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0150 : Tree := (.split [o29x8422, o29x7843, o29x8424,
    o29x8328, o29x8042, o29x7810, o29x7938, o29x7790,
   o29x8403, o29x8719, o29x8693, o29x8071, o29x8688, o29x8411, o29x8698, o29x8744, o29x7613,
   o29x8691, o29x8699, o29x8073, o29x8012, o29x7955, o29x7781, o29x8443] q29x8f2_part_0146
    q29x8f2_part_0147 q29x8f2_part_0148 q29x8f2_part_0149)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0151 : Tree := (.leaf [o29x8228, o29x7643, o29x8540,
    o29x7633, o29x7594, o29x8349,
   o29x7601, o29x8237, o29x8278])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0152 : Tree := (.leaf [o29x8228, o29x8424, o29x7634,
    o29x8349, o29x7938, o29x7601, o29x8693, o29x7608,
   o29x8245, o29x8012])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0153 : Tree := (.leaf
    [o29x8424,o29x8540,o29x7810,o29x7938,o29x8693])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0154 : Tree := (.leaf
    [o29x8228,o29x7643,o29x8424,o29x8540,o29x8349,o29x8237,o29x8455])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0155 : Tree := (.split [o29x8422, o29x7843, o29x7756,
    o29x8328, o29x7956, o29x7760, o29x7790, o29x7661,
   o29x8402, o29x8432, o29x7795, o29x7665, o29x8719, o29x8669, o29x8742, o29x7943, o29x8688,
   o29x7774, o29x7577, o29x7613, o29x8691, o29x8076, o29x8147, o29x8699, o29x8438, o29x8073,
   o29x7781, o29x8443] q29x8f2_part_0151 q29x8f2_part_0152 q29x8f2_part_0153 q29x8f2_part_0154)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0156 : Tree := (.split [o29x8637, o29x8444, o29x8227,
    o29x8421, o29x7645, o29x8293, o29x8260, o29x8584,
   o29x7824, o29x8231, o29x8456, o29x7992, o29x7758, o29x8499, o29x8665, o29x8446, o29x8267,
   o29x8530, o29x8006, o29x8677, o29x7567, o29x8028, o29x8029, o29x8678, o29x8679, o29x7620,
   o29x8743, o29x7922, o29x8309, o29x8019, o29x8682, o29x8440, o29x8452, o29x7782, o29x8673,
   o29x8676] q29x8f2_part_0140 q29x8f2_part_0145 q29x8f2_part_0150 q29x8f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0157 : Tree := (.leaf [o29x7643, o29x8231, o29x8237,
    o29x8513, o29x7774])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0158 : Tree := (.leaf
    [o29x8397,o29x7810,o29x8513,o29x7774,o29x8735])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0159 : Tree := (.leaf [o29x8397,o29x7810,o29x8513])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0160 : Tree := (.leaf
    [o29x7754,o29x8397,o29x7643,o29x7810,o29x8431,o29x7774])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0161 : Tree := (.split [o29x8637, o29x8227, o29x8540,
    o29x8260, o29x7992, o29x7661,
   o29x8006, o29x8402, o29x7795, o29x8029, o29x8679, o29x7943, o29x7620, o29x7922, o29x8147,
   o29x8438] q29x8f2_part_0157 q29x8f2_part_0158 q29x8f2_part_0159 q29x8f2_part_0160)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0162 : Tree := (.leaf [o29x8637, o29x8746, o29x7620,
   o29x8438])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0163 : Tree := (.leaf [o29x7805,o29x8637,o29x8012])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0164 : Tree := (.leaf [o29x7805,o29x8716,o29x8567])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0165 : Tree := (.leaf [o29x7805,o29x8637])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0166 : Tree := (.split [o29x8491, o29x8227, o29x8397,
    o29x8260, o29x7810, o29x8607, o29x8006, o29x8677,
   o29x8029, o29x8679, o29x7922, o29x8735, o29x8415] q29x8f2_part_0162 q29x8f2_part_0163
    q29x8f2_part_0164 q29x8f2_part_0165)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0170 : Tree := (.leaf [o29x7774])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0171 : Tree := (.split
    [o29x8491,o29x7805,o29x7754,o29x7807,o29x8498,o29x8227,o29x7755,o29x7810] q29x8f2_part_0167
    q29x8f2_part_0168 q29x8f2_part_0169 q29x8f2_part_0170)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0172 : Tree := (.leaf [o29x8540])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0173 : Tree := (.leaf [o29x7805,o29x7755])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0174 : Tree := (.leaf [o29x7805,o29x7755])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0175 : Tree := (.leaf [o29x7805,o29x8540])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0176 : Tree := (.split [o29x7709, o29x7754, o29x8227,
    o29x8397, o29x8260, o29x8398, o29x7810, o29x7795,
   o29x8746, o29x7768, o29x7943, o29x8747, o29x8513, o29x7774, o29x8147, o29x8438] q29x8f2_part_0172
    q29x8f2_part_0173 q29x8f2_part_0174 q29x8f2_part_0175)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0177 : Tree := (.split [o29x8444, o29x8421, o29x8422,
    o29x7843, o29x7645, o29x7590, o29x8424, o29x7756,
   o29x8293, o29x8584, o29x8328, o29x7824, o29x8456, o29x7758, o29x8663, o29x7759, o29x7760,
   o29x7790, o29x8586, o29x8577, o29x7901, o29x8499, o29x8530, o29x8430, o29x7813, o29x8403,
   o29x8719, o29x8511, o29x7771, o29x8678, o29x8720, o29x8688, o29x8219, o29x8455, o29x7801,
   o29x8411, o29x7775, o29x8075, o29x8744, o29x8019, o29x8682, o29x7613, o29x8691, o29x7778,
   o29x8076, o29x8745, o29x8699, o29x8073, o29x8736, o29x8440, o29x7865, o29x8452, o29x7781,
   o29x7782, o29x8443] q29x8f2_part_0161 q29x8f2_part_0166 q29x8f2_part_0171 q29x8f2_part_0176)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0178 : Tree := (.leaf [o29x8349, o29x8636])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0179 : Tree := (.leaf [o29x8349,o29x8456])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0180 : Tree := (.leaf [o29x8456,o29x7768])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0181 : Tree := (.leaf [o29x7768])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0182 : Tree := (.split [o29x7803, o29x8228, o29x7591,
    o29x7852, o29x8237, o29x8748] q29x8f2_part_0178 q29x8f2_part_0179 q29x8f2_part_0180
    q29x8f2_part_0181)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0183 : Tree := (.leaf [o29x8228, o29x7591, o29x7594,
    o29x8237, o29x8278])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0184 : Tree := (.leaf
    [o29x7591,o29x7594,o29x8237,o29x8278,o29x8455])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0185 : Tree := (.leaf [o29x7754,o29x7768,o29x8455,o29x8415])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0186 : Tree := (.leaf
    [o29x7754,o29x7594,o29x8153,o29x8237,o29x7768])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0187 : Tree := (.split [o29x7843, o29x8584, o29x8231,
    o29x8456, o29x7992, o29x7665, o29x8678, o29x8682] q29x8f2_part_0183 q29x8f2_part_0184
    q29x8f2_part_0185 q29x8f2_part_0186)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0188 : Tree := (.leaf [o29x7852])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0190 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0191 : Tree := (.leaf [o29x7757])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0192 : Tree := (.split [o29x7754, o29x8397, o29x7843,
    o29x8584, o29x8456, o29x7768, o29x8436, o29x8455,
   o29x8415] q29x8f2_part_0188 q29x8f2_part_0189 q29x8f2_part_0190 q29x8f2_part_0191)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0193 : Tree := (.leaf [o29x8228,o29x8237])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0194 : Tree := (.leaf [o29x7843,o29x7594,o29x8456,o29x8237])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0195 : Tree := (.leaf [o29x8397,o29x8456,o29x8415])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0196 : Tree := (.leaf [o29x8397,o29x7594])
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0197 : Tree := (.split
    [o29x7754,o29x7803,o29x7852,o29x7665,o29x7768] q29x8f2_part_0193 q29x8f2_part_0194
    q29x8f2_part_0195 q29x8f2_part_0196)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0198 : Tree := (.split [o29x7709, o29x8444, o29x8227,
    o29x8421, o29x8422, o29x7643, o29x7645, o29x7590,
   o29x8424, o29x8540, o29x7756, o29x8293, o29x8260, o29x8328, o29x8262, o29x7824, o29x7758,
   o29x7760, o29x7790, o29x7661, o29x8386, o29x8428, o29x8530, o29x8006, o29x7764, o29x8431,
   o29x7813, o29x8402, o29x8432, o29x7795, o29x8719, o29x7767, o29x8406, o29x8679, o29x8742,
   o29x7943, o29x8688, o29x7620, o29x8409, o29x8219, o29x7800, o29x7774, o29x7801, o29x8594,
   o29x8019, o29x7613, o29x7778, o29x8076, o29x8147, o29x8438, o29x8073, o29x8440, o29x8452,
   o29x7781, o29x8443] q29x8f2_part_0182 q29x8f2_part_0187 q29x8f2_part_0192 q29x8f2_part_0197)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0199 : Tree := (.split [o29x7788, o29x8257, o29x8425,
    o29x7804, o29x8479, o29x7653, o29x7789, o29x7791,
   o29x7792, o29x8515, o29x7917, o29x8447, o29x8448, o29x8659, o29x7984, o29x7793, o29x8619,
   o29x8404, o29x8433, o29x7664, o29x7897, o29x8454, o29x7797, o29x7769, o29x8621, o29x8064,
   o29x8605, o29x7959, o29x8437, o29x8512, o29x8685, o29x7798, o29x8737, o29x8670, o29x8010,
   o29x7799, o29x8696, o29x7940, o29x8697, o29x8686, o29x8065, o29x8021, o29x8653, o29x8013,
   o29x7968, o29x8442, o29x8066, o29x8058, o29x8067, o29x8706, o29x8068, o29x8675] q29x8f2_part_0135
    q29x8f2_part_0156 q29x8f2_part_0177 q29x8f2_part_0198)
/-- Generated certificate helper. -/
noncomputable def q29x8f2_part_0200 : Tree := (.split [] q29x8f2_part_0028 q29x8f2_part_0029
    q29x8f2_part_0114 q29x8f2_part_0199)

/-- Generated certificate tree. -/
noncomputable def q29x8f2 : Tree := q29x8f2_part_0200
theorem okq29x8f2 : (covered 29 dirs29 (4, 0, 4) (0, 1, 0) (1, 0, 1) q29x8f2 |||
  (sunMask% [
      "1201404028z11/5z24/2z82/12z22/2z42/1081z24/408z19/8z167/8009z20/24z39/1z83/a02",
      "z95/8z22/5000000000100008z64/28z108/4z35/2z23/82z257/4z17/104a00000000025z15/a",
      "z18/81z132/4842z43/4210000000010000000001z17/4z714/1008z17/1008z20/1z38/208300",
      "00000122z57/4z103/200401z38/2649z30/400000001248200001z57/8z29/91z254/8z24/2z1",
      "08/8z15/38z44/204z17/222z20/100008z53/4400000001z185/30400000200002z59/864z19/",
      "19z20/48002z756/30006z386/c0210cz10/10084300843z32/8600000000060004z145/42z57/",
      "4z264/8z305/112014z20/4805z17/2z14/2z28/1z42/8z111/6z43/40000000002z344/210003",
      "0000004z29/2z55/8z11/6000608z28/1000008z34/4z18/4z13/400288z348/8002z212/a001z",
      "18/8004000000002z910/40001z31/84ez54/700000000070034z1123/3z38/140000008001z17",
      "4/cz191/21z73/1z124/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
