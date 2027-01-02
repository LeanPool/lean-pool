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


/-- Subdivision tree `q29x8f3` for the tripleq29x8face3 case. -/
noncomputable def q29x8f3Part0000 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0001 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0002 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0003 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0004 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0005 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0006 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0007 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0008 : Tree := (.leaf
    [o29x7754,o29x8526,o29x8774,o29x8139,o29x8775])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0009 : Tree := (.split [o29x7680, o29x8261, o29x7889,
    o29x8658, o29x7876, o29x8376, o29x7747, o29x7977,
   o29x8508, o29x8541, o29x8772, o29x7812, o29x7600, o29x7957, o29x8163, o29x8773, o29x7667,
   o29x8270, o29x8354, o29x8525, o29x8112, o29x7796, o29x7768, o29x7605, o29x8476, o29x8324,
   o29x8638, o29x8583, o29x8292, o29x8321, o29x8347, o29x7587, o29x8252, o29x8420, o29x7736,
   o29x8207] q29x8f3Part0005 q29x8f3Part0006 q29x8f3Part0007 q29x8f3Part0008)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0010 : Tree := (.split [o29x7803, o29x7893, o29x7910,
    o29x7589, o29x7673, o29x7623, o29x8380, o29x8314,
   o29x7701, o29x8558, o29x7845, o29x7808, o29x7854, o29x7752, o29x8760, o29x8092, o29x8495,
   o29x8761, o29x7602, o29x8504, o29x8762, o29x8763, o29x8095, o29x7891, o29x7860, o29x8360,
   o29x8238, o29x8474, o29x8764, o29x8765, o29x7990, o29x7975, o29x8766, o29x8091, o29x8565,
   o29x8767, o29x8768, o29x8769, o29x7658, o29x8770, o29x8771, o29x7659] q29x8f3Part0002
    q29x8f3Part0003 q29x8f3Part0004 q29x8f3Part0009)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0011 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0012 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0013 : Tree := (.leaf
    [o29x8380,o29x7891,o29x8436,o29x8135,o29x7587,o29x7978])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0014 : Tree := (.leaf
    [o29x8380,o29x8436,o29x7952,o29x8135,o29x7978])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0015 : Tree := (.split [o29x7643, o29x7591, o29x7593,
    o29x7871, o29x8490, o29x8331,
   o29x7795, o29x8385, o29x7704, o29x7768, o29x8360, o29x8687, o29x7626, o29x8070, o29x8139,
   o29x8778, o29x7584, o29x8292, o29x8505, o29x8420] q29x8f3Part0011 q29x8f3Part0012
    q29x8f3Part0013 q29x8f3Part0014)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0016 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0017 : Tree := (.leaf [o29x7762, o29x7573, o29x8505])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0018 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0019 : Tree := (.leaf
    [o29x7754,o29x8526,o29x8314,o29x7762,o29x8642])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0020 : Tree := (.leaf
    [o29x7754,o29x8314,o29x7762,o29x8642,o29x8780,o29x7573])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0021 : Tree := (.split [o29x7593, o29x8380, o29x7871,
    o29x8490, o29x8558, o29x7812, o29x7854, o29x7795,
   o29x8779, o29x8525, o29x8112, o29x7891, o29x8360, o29x8238, o29x8476, o29x8436, o29x7975,
   o29x8638, o29x8135, o29x8070, o29x8583, o29x8139, o29x8292, o29x7587, o29x8420] q29x8f3Part0017
    q29x8f3Part0018 q29x8f3Part0019 q29x8f3Part0020)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0022 : Tree := (.leaf [o29x8637, o29x7755, o29x7756,
   o29x8450, o29x7892])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0023 : Tree := (.leaf
    [o29x7643,o29x7891,o29x8360,o29x8238,o29x8476])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0024 : Tree := (.leaf
    [o29x8637,o29x7755,o29x7756,o29x8238,o29x8476])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0025 : Tree := (.leaf
    [o29x8637,o29x7755,o29x7756,o29x8450,o29x7892,o29x8631])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0026 : Tree := (.split [o29x7850, o29x8380, o29x7871,
    o29x8490, o29x7762, o29x7812, o29x7795, o29x8642,
   o29x8296, o29x8525, o29x8385, o29x7768, o29x8436, o29x7952, o29x7573, o29x7626, o29x8638,
   o29x8135, o29x8139, o29x8505, o29x7978, o29x8420] q29x8f3Part0022 q29x8f3Part0023
    q29x8f3Part0024 q29x8f3Part0025)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0027 : Tree := (.split [o29x7680, o29x7803, o29x7893,
    o29x7910, o29x7589, o29x7880, o29x8259, o29x8326,
   o29x7623, o29x8261, o29x8658, o29x7747, o29x7701, o29x8427, o29x7808, o29x8386, o29x7600,
   o29x8760, o29x8163, o29x8134, o29x8495, o29x7967, o29x7602, o29x8432, o29x8504, o29x8763,
   o29x7667, o29x8387, o29x8270, o29x8156, o29x8274, o29x8776, o29x8157, o29x8324, o29x7990,
   o29x8373, o29x7981, o29x8097, o29x8091, o29x8768, o29x8347, o29x7658, o29x8252, o29x7736,
   o29x8777, o29x8775] q29x8f3Part0015 q29x8f3Part0016 q29x8f3Part0021 q29x8f3Part0026)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0028 : Tree := (.split [o29x8460, o29x7624, o29x7597,
    o29x7662, o29x8576, o29x8493, o29x8749,
    o29x7723, o29x8750, o29x8350, o29x8316, o29x7900, o29x8332, o29x7702, o29x7834, o29x7599,
    o29x7974, o29x7718, o29x8353, o29x7725, o29x7648, o29x7987, o29x8560, o29x7726, o29x8295,
    o29x7729, o29x8335, o29x8144, o29x8751, o29x8081, o29x8082, o29x7737, o29x7904, o29x7750,
    o29x8383, o29x8752, o29x7991, o29x8753, o29x8356, o29x8088, o29x8754, o29x7706, o29x8391,
    o29x8395, o29x8375, o29x8755, o29x8645, o29x8756, o29x8757, o29x8758, o29x8656, o29x8759]
    q29x8f3Part0000 q29x8f3Part0001 q29x8f3Part0010 q29x8f3Part0027)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0029 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0030 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0031 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0032 : Tree := (.leaf [o29x8381,o29x7849,o29x7850])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0033 : Tree := (.leaf
    [o29x7880,o29x7850,o29x8099,o29x8493,o29x8525,o29x8344,o29x8224,o29x8800])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0034 : Tree := (.split [o29x8460, o29x7680, o29x7623,
    o29x7624, o29x7662, o29x8541, o29x7724, o29x8095, o29x8779,
   o29x7860, o29x7990, o29x7909, o29x8797, o29x8798, o29x8799] q29x8f3Part0030 q29x8f3Part0031
    q29x8f3Part0032 q29x8f3Part0033)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0035 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0036 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0037 : Tree := (.leaf [o29x8477,o29x7809])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0038 : Tree := (.leaf [o29x7809,o29x7850])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0039 : Tree := (.split [o29x8381, o29x7720, o29x7849,
    o29x7662, o29x7830, o29x7724, o29x8801, o29x8235] q29x8f3Part0035 q29x8f3Part0036
    q29x8f3Part0037 q29x8f3Part0038)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0040 : Tree := (.leaf [o29x7720, o29x7680, o29x8099,
   o29x7662, o29x8541, o29x8618])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0041 : Tree := (.leaf [o29x8381,o29x7720])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0042 : Tree := (.leaf
    [o29x8491,o29x8541,o29x8618,o29x8129,o29x7909,o29x8732])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0043 : Tree := (.leaf [o29x7720,o29x8491,o29x7680,o29x8541])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0044 : Tree := (.split [o29x7805, o29x8477, o29x7849,
    o29x7806, o29x7880, o29x7886, o29x7809, o29x7850,
   o29x8506, o29x8556, o29x8527, o29x7830, o29x7724, o29x8529, o29x7831, o29x8431, o29x7925,
   o29x7903, o29x8533, o29x8123, o29x8802, o29x8799] q29x8f3Part0040 q29x8f3Part0041
    q29x8f3Part0042 q29x8f3Part0043)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0045 : Tree := (.leaf [o29x7624,
   o29x8804, o29x7662, o29x7978, o29x8656])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0046 : Tree := (.leaf
    [o29x7806,o29x7886,o29x7662,o29x7724,o29x7952])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0047 : Tree := (.leaf [o29x8491,o29x7724])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0048 : Tree := (.leaf
    [o29x7806,o29x8540,o29x7847,o29x7662,o29x7857,o29x8133,o29x8497,o29x7978,o29x8656])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0049 : Tree := (.split [o29x8460, o29x7805, o29x7680,
    o29x7849, o29x7880, o29x7809, o29x7850, o29x8556,
   o29x8528, o29x8541, o29x7901, o29x7860, o29x7990, o29x7909, o29x8803] q29x8f3Part0045
    q29x8f3Part0046 q29x8f3Part0047 q29x8f3Part0048)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0050 : Tree := (.split [o29x7754, o29x7910, o29x8554,
    o29x7673, o29x8380, o29x8314, o29x8576, o29x7723, o29x8558,
   o29x7808, o29x7854, o29x7974, o29x7718, o29x8353, o29x7648, o29x8588, o29x7957, o29x8163,
   o29x8134, o29x8092, o29x7856, o29x8531, o29x8553, o29x8532, o29x8762, o29x8790, o29x8360,
   o29x8103, o29x8580, o29x7737, o29x8476, o29x7904, o29x7883, o29x8791, o29x8522, o29x8578,
   o29x8792, o29x8127, o29x8056, o29x8087, o29x8132, o29x8793, o29x8582, o29x8583, o29x7966,
   o29x8794, o29x8795, o29x8768, o29x8645, o29x8796, o29x8632, o29x8213, o29x8651] q29x8f3Part0034
    q29x8f3Part0039 q29x8f3Part0044 q29x8f3Part0049)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0051 : Tree := (.leaf [o29x7720, o29x7662, o29x8350,
    o29x7974,
   o29x8532, o29x8235, o29x8794, o29x8796])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0052 : Tree := (.leaf
    [o29x7720,o29x8302,o29x8315,o29x8477,o29x8815])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0053 : Tree := (.leaf [o29x8315,o29x8477,o29x7849,o29x7763])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0054 : Tree := (.leaf
    [o29x7720,o29x8477,o29x7849,o29x7662,o29x8532,o29x8796,o29x8816])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0055 : Tree := (.split [o29x8381, o29x7910, o29x8554,
    o29x7673, o29x8810,
   o29x8529, o29x8811, o29x8553, o29x8129, o29x8812, o29x8813, o29x7990, o29x8373, o29x8814,
   o29x7935, o29x8798, o29x8795, o29x8632] q29x8f3Part0051 q29x8f3Part0052 q29x8f3Part0053
    q29x8f3Part0054)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0056 : Tree := (.leaf [o29x7673, o29x8043, o29x8235,
    o29x8812,
   o29x7990, o29x8795])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0057 : Tree := (.leaf [o29x8331,o29x8043,o29x8235,o29x8708])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0058 : Tree := (.leaf [o29x8477,o29x8043,o29x8708,o29x8795])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0059 : Tree := (.leaf
    [o29x8477,o29x7673,o29x7974,o29x8812,o29x8708,o29x8795])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0060 : Tree := (.split [o29x8381, o29x8302, o29x8315,
    o29x7910, o29x8574, o29x8721, o29x7671, o29x8516,
   o29x8716, o29x7935, o29x8815, o29x8110] q29x8f3Part0056 q29x8f3Part0057 q29x8f3Part0058
    q29x8f3Part0059)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0061 : Tree := (.leaf [o29x8381, o29x7910, o29x7673,
   o29x7808])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0062 : Tree := (.leaf [o29x8381,o29x7910,o29x8424])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0063 : Tree := (.leaf
    [o29x8424,o29x7850,o29x7827,o29x7808,o29x8818])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0064 : Tree := (.leaf
    [o29x8381,o29x7910,o29x8424,o29x7850,o29x7808])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0065 : Tree := (.split [o29x8315, o29x7646, o29x8817,
    o29x8498, o29x8477, o29x7849, o29x8529, o29x7763,
   o29x7974, o29x8716, o29x8708, o29x8795, o29x8623] q29x8f3Part0061 q29x8f3Part0062
    q29x8f3Part0063 q29x8f3Part0064)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0066 : Tree := (.leaf [o29x8381, o29x8574, o29x7809,
    o29x7850, o29x8810, o29x8332, o29x8532,
   o29x8129, o29x8087, o29x8796])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0067 : Tree := (.leaf
    [o29x8381,o29x8315,o29x8574,o29x8129,o29x8708])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0068 : Tree := (.leaf
    [o29x7646,o29x8478,o29x8574,o29x7757,o29x7850,o29x8708])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0069 : Tree := (.leaf
    [o29x8574,o29x7809,o29x7850,o29x8431,o29x8532,o29x7904,o29x8796,o29x8732])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0070 : Tree := (.split [o29x7754, o29x8477, o29x7849,
    o29x7910, o29x8554, o29x7673, o29x7808, o29x8529,
   o29x7763, o29x7854, o29x7974, o29x7648, o29x8134, o29x8092, o29x8531, o29x8516, o29x8762,
   o29x7925, o29x8580, o29x8578, o29x8792, o29x8523, o29x8564, o29x8795, o29x8816, o29x8632,
   o29x8623] q29x8f3Part0066 q29x8f3Part0067 q29x8f3Part0068 q29x8f3Part0069)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0071 : Tree := (.split [o29x7805, o29x7806, o29x7886,
    o29x8555, o29x8506, o29x7887, o29x8556, o29x8125,
   o29x7746, o29x7928, o29x8805, o29x8314, o29x8362, o29x7830, o29x8558, o29x7724, o29x8618,
   o29x8378, o29x8353, o29x8801, o29x7831, o29x7957, o29x7872, o29x8163, o29x8100, o29x8806,
   o29x7903, o29x8501, o29x8360, o29x8103, o29x7737, o29x8624, o29x8592, o29x8533, o29x8127,
   o29x8569, o29x8132, o29x7895, o29x8802, o29x8105, o29x7981, o29x8210, o29x8536, o29x8582,
   o29x8583, o29x8807, o29x8062, o29x8391, o29x8106, o29x8799, o29x8808, o29x7926, o29x8598,
   o29x8655, o29x8809, o29x8213] q29x8f3Part0055 q29x8f3Part0060 q29x8f3Part0065
    q29x8f3Part0070)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0072 : Tree := (.leaf [o29x8541, o29x8618, o29x8569])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0073 : Tree := (.leaf
    [o29x8498,o29x7827,o29x8618,o29x8378,o29x8806,o29x8708])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0074 : Tree := (.leaf
    [o29x8498,o29x7842,o29x7827,o29x8131,o29x8708])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0075 : Tree := (.leaf
    [o29x7842,o29x8541,o29x7827,o29x7764,o29x8569])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0076 : Tree := (.split [o29x8574, o29x7809, o29x8576,
    o29x8163, o29x8431,
   o29x8134, o29x8127] q29x8f3Part0072 q29x8f3Part0073 q29x8f3Part0074 q29x8f3Part0075)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0077 : Tree := (.leaf [o29x7646, o29x8134])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0078 : Tree := (.leaf [o29x7646])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0079 : Tree := (.leaf [o29x7646])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0080 : Tree := (.leaf [o29x8134,o29x7892])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0081 : Tree := (.split [o29x8498, o29x8478, o29x8574,
    o29x7827, o29x8131, o29x8378, o29x8163, o29x8806,
   o29x8708] q29x8f3Part0077 q29x8f3Part0078 q29x8f3Part0079 q29x8f3Part0080)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0082 : Tree := (.leaf [o29x8163, o29x8134])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0083 : Tree := (.leaf [o29x7841,o29x8191,o29x8378,o29x8163])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0084 : Tree := (.leaf [o29x7807,o29x8134])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0085 : Tree := (.leaf [o29x8163,o29x8134])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0086 : Tree := (.split [o29x8498, o29x8478, o29x8574,
    o29x7842, o29x7827, o29x8131, o29x7892, o29x8708] q29x8f3Part0082 q29x8f3Part0083
    q29x8f3Part0084 q29x8f3Part0085)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0087 : Tree := (.leaf [o29x8569, o29x8708])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0088 : Tree := (.leaf [o29x8498,o29x8708])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0089 : Tree := (.leaf [o29x8498,o29x8478,o29x8708])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0090 : Tree := (.leaf [o29x8478,o29x8569,o29x8708])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0091 : Tree := (.split [o29x7809, o29x8819, o29x8576,
    o29x7842, o29x8541, o29x7827, o29x7764, o29x8163,
   o29x8431, o29x8134, o29x8127] q29x8f3Part0087 q29x8f3Part0088 q29x8f3Part0089
    q29x8f3Part0090)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0092 : Tree := (.split [o29x8491, o29x7805, o29x7754,
    o29x7849, o29x7806, o29x8554, o29x7886, o29x8424,
   o29x7757, o29x7850, o29x8555, o29x8506, o29x8556, o29x7928, o29x7723, o29x7830, o29x8528,
   o29x8558, o29x7808, o29x7724, o29x8529, o29x7763, o29x7854, o29x7974, o29x7831, o29x8100,
   o29x8531, o29x7925, o29x7903, o29x8501, o29x8360, o29x8103, o29x8578, o29x8533, o29x8523,
   o29x7988, o29x8210, o29x8135, o29x8536, o29x8582, o29x8564, o29x8062, o29x8106, o29x8497,
   o29x8598, o29x8732, o29x8816] q29x8f3Part0076 q29x8f3Part0081 q29x8f3Part0086
    q29x8f3Part0091)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0093 : Tree := (.leaf [o29x8460, o29x7680, o29x7847,
    o29x8820, o29x8133])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0094 : Tree := (.leaf [o29x7720,o29x7680,o29x8732])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0095 : Tree := (.leaf
    [o29x8326,o29x8462,o29x7937,o29x7831,o29x8402,o29x8820,o29x8133,o29x8732])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0096 : Tree := (.leaf
    [o29x8460,o29x7680,o29x7847,o29x7937,o29x8820,o29x8732])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0097 : Tree := (.split [o29x7673, o29x8540, o29x8380,
    o29x7730, o29x8103, o29x8388, o29x7909,
   o29x8582, o29x8757] q29x8f3Part0093 q29x8f3Part0094 q29x8f3Part0095 q29x8f3Part0096)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0098 : Tree := (.leaf [o29x7886, o29x8314, o29x7724,
    o29x8760])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0099 : Tree := (.leaf [o29x7886,o29x8314,o29x7724,o29x8618])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0100 : Tree := (.leaf [o29x7886,o29x7724])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0101 : Tree := (.leaf [o29x8540])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0102 : Tree := (.split [o29x7673, o29x8558, o29x7937,
    o29x7831, o29x8100, o29x7730, o29x8103, o29x7909,
   o29x8582, o29x8796, o29x8732] q29x8f3Part0098 q29x8f3Part0099 q29x8f3Part0100
    q29x8f3Part0101)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0103 : Tree := (.leaf [o29x8540, o29x8462, o29x7827,
    o29x8820, o29x8413, o29x8757])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0104 : Tree := (.leaf
    [o29x7886,o29x7757,o29x7827,o29x7724,o29x8796])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0105 : Tree := (.leaf
    [o29x8478,o29x8540,o29x7757,o29x8462,o29x7827,o29x8820,o29x8413])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0106 : Tree := (.leaf
    [o29x8478,o29x8540,o29x7757,o29x8462,o29x7827,o29x8820,o29x8413,o29x8475])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0107 : Tree := (.split [o29x8424, o29x8558, o29x7937,
    o29x7831, o29x8100, o29x7859, o29x8103, o29x7909,
   o29x8582, o29x8732] q29x8f3Part0103 q29x8f3Part0104 q29x8f3Part0105 q29x8f3Part0106)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0108 : Tree := (.leaf [o29x8460,
   o29x8478, o29x7852])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0109 : Tree := (.leaf [o29x7847,o29x8100,o29x8103])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0110 : Tree := (.leaf
    [o29x8478,o29x7852,o29x7827,o29x8100,o29x8103,o29x7820])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0111 : Tree := (.leaf [o29x8478,o29x7852,o29x7820])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0112 : Tree := (.split [o29x8326, o29x8424, o29x8540,
    o29x8462, o29x7937, o29x7831, o29x8402, o29x8820,
   o29x7730, o29x8388, o29x8413, o29x8133, o29x7909, o29x8757, o29x8732] q29x8f3Part0108
    q29x8f3Part0109 q29x8f3Part0110 q29x8f3Part0111)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0113 : Tree := (.split [o29x8491, o29x7805, o29x7754,
    o29x7849, o29x7806, o29x7910, o29x8554, o29x7880,
   o29x7809, o29x7850, o29x8506, o29x8556, o29x8399, o29x8576, o29x7723, o29x7830, o29x8750,
   o29x8528, o29x8541, o29x8577, o29x8529, o29x7901, o29x7854, o29x7974, o29x7764, o29x7957,
   o29x8163, o29x8431, o29x8134, o29x8531, o29x8532, o29x7925, o29x8501, o29x8578, o29x8533,
   o29x8127, o29x8569, o29x8087, o29x8628, o29x7988, o29x7963, o29x8583, o29x7966, o29x8061,
   o29x8497] q29x8f3Part0097 q29x8f3Part0102 q29x8f3Part0107 q29x8f3Part0112)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0114 : Tree := (.split [o29x7700, o29x7710, o29x8368,
    o29x7893, o29x7889, o29x7825, o29x7890, o29x8622,
   o29x7936, o29x8481, o29x7722, o29x8098, o29x8559, o29x7752, o29x8560, o29x7855, o29x7947,
   o29x8495, o29x8518, o29x8781, o29x8782, o29x8465, o29x8466, o29x8112, o29x8102, o29x7971,
   o29x7816, o29x8486, o29x8776, o29x8082, o29x7973, o29x8783, o29x8784, o29x8118, o29x8785,
   o29x8119, o29x8627, o29x8120, o29x8786, o29x8141, o29x8562, o29x7975, o29x8090, o29x7896,
   o29x7829, o29x8563, o29x8787, o29x8565, o29x7933, o29x7980, o29x8579, o29x8122, o29x8770,
   o29x8788, o29x8633, o29x8109, o29x8789, o29x8226, o29x8207, o29x8635, o29x8646] q29x8f3Part0050
    q29x8f3Part0071 q29x8f3Part0092 q29x8f3Part0113)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0115 : Tree := (.leaf [o29x7624, o29x7662, o29x8157])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0116 : Tree := (.leaf [o29x7754,o29x7624,o29x8157])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0117 : Tree := (.leaf [o29x7754,o29x8074,o29x8657])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0118 : Tree := (.leaf [o29x8258,o29x8074])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0119 : Tree := (.split [o29x8637, o29x7755, o29x7756,
    o29x8362, o29x8353, o29x7648, o29x7667, o29x7952, o29x8631] q29x8f3Part0115 q29x8f3Part0116
    q29x8f3Part0117 q29x8f3Part0118)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0120 : Tree := (.leaf [o29x8637, o29x7756, o29x7871,
    o29x8314, o29x8350, o29x7667])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0121 : Tree := (.leaf
    [o29x7871,o29x8314,o29x8350,o29x7667,o29x8360,o29x8775])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0122 : Tree := (.leaf
    [o29x7756,o29x8804,o29x8314,o29x8588,o29x8074,o29x8631])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0123 : Tree := (.leaf
    [o29x8637,o29x8540,o29x7756,o29x8588,o29x8074,o29x8143,o29x8631])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0124 : Tree := (.split [o29x7754, o29x7624, o29x7662,
    o29x7723, o29x8558, o29x7854, o29x8353, o29x7648,
   o29x8112, o29x7975] q29x8f3Part0120 q29x8f3Part0121 q29x8f3Part0122 q29x8f3Part0123)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0125 : Tree := (.leaf [o29x8637, o29x8353])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0126 : Tree := (.leaf [o29x8554,o29x8353])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0127 : Tree := (.leaf [o29x8554])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0129 : Tree := (.split [o29x8540, o29x7756, o29x7662,
    o29x7723, o29x7854, o29x7648, o29x8588, o29x7857,
   o29x8112, o29x8625, o29x7975, o29x8143, o29x8497, o29x8631, o29x8657, o29x8646] q29x8f3Part0125
    q29x8f3Part0126 q29x8f3Part0127 q29x8f3Part0128)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0130 : Tree := (.leaf [o29x8398, o29x7648, o29x8070])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0131 : Tree := (.leaf [o29x7723,o29x7648,o29x7660])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0132 : Tree := (.leaf [o29x8398,o29x7723,o29x8522])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0133 : Tree := (.leaf [o29x8398,o29x8522,o29x8070])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0134 : Tree := (.split [o29x8637, o29x8258, o29x8540,
    o29x7756, o29x7757, o29x8588, o29x7857, o29x8074,
   o29x8416, o29x8631, o29x8657] q29x8f3Part0130 q29x8f3Part0131 q29x8f3Part0132
    q29x8f3Part0133)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0135 : Tree := (.split [o29x7680, o29x7803, o29x7893,
    o29x8297, o29x7589, o29x7880, o29x8259, o29x7673, o29x7623,
   o29x8526, o29x8261, o29x7847, o29x7747, o29x8265, o29x8576, o29x8493, o29x8749, o29x8508,
   o29x7701, o29x8427, o29x7762, o29x7812, o29x7600, o29x7718, o29x8760, o29x7970, o29x7602,
   o29x7795, o29x8763, o29x8270, o29x8296, o29x8138, o29x7768, o29x8823, o29x8824, o29x8082,
   o29x7973, o29x7750, o29x7990, o29x8088, o29x7689, o29x8439, o29x8488, o29x8139, o29x7690,
   o29x8395, o29x8375, o29x8344, o29x7658, o29x7978, o29x8656, o29x8420, o29x7736] q29x8f3Part0119
    q29x8f3Part0124 q29x8f3Part0129 q29x8f3Part0134)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0136 : Tree := (.leaf [o29x7597, o29x7762, o29x8439])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0137 : Tree := (.leaf
    [o29x7597,o29x8102,o29x8764,o29x8141,o29x8439,o29x8109])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0138 : Tree := (.leaf [o29x7762,o29x8141,o29x8439,o29x8109])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0139 : Tree := (.leaf
    [o29x8265,o29x7762,o29x8625,o29x7689,o29x8439,o29x7690,o29x8109])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0140 : Tree := (.split [o29x7589, o29x8554, o29x7624,
    o29x8526, o29x8261, o29x7847, o29x8376,
   o29x8804, o29x8314, o29x7747, o29x8508, o29x7701, o29x8558, o29x8353, o29x8270, o29x7796,
   o29x8360, o29x7973, o29x8383, o29x7991, o29x8088, o29x8139, o29x8375, o29x8292, o29x8344,
   o29x7692, o29x7978, o29x8420, o29x7736] q29x8f3Part0136 q29x8f3Part0137 q29x8f3Part0138
    q29x8f3Part0139)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0141 : Tree := (.leaf [o29x7589, o29x8526, o29x7597,
    o29x8376, o29x8804,
   o29x7747, o29x7701, o29x8350, o29x8088, o29x8375, o29x8292, o29x8420, o29x7736])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0142 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0143 : Tree := (.leaf
    [o29x7880,o29x8526,o29x8804,o29x8481,o29x8656])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0144 : Tree := (.leaf [o29x7589, o29x7880, o29x8526,
    o29x8804, o29x7747, o29x8481, o29x8139, o29x8741,
   o29x8375, o29x8656, o29x8420, o29x7736])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0145 : Tree := (.split [o29x8554, o29x7624, o29x8261,
    o29x7847, o29x8314, o29x7936, o29x8558, o29x8353,
   o29x8102, o29x8360, o29x7973, o29x8764, o29x8383, o29x8141, o29x8825, o29x8630, o29x8344,
   o29x7692, o29x8109, o29x8226] q29x8f3Part0141 q29x8f3Part0142 q29x8f3Part0143
    q29x8f3Part0144)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0146 : Tree := (.leaf [o29x8261,
   o29x8314, o29x8353, o29x8296, o29x8142, o29x8102, o29x8383, o29x8741, o29x8630, o29x7736])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0147 : Tree := (.leaf
    [o29x8368,o29x8314,o29x8353,o29x8102,o29x8133,o29x8630])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0148 : Tree := (.leaf
    [o29x7805,o29x7849,o29x7806,o29x8540,o29x8314,o29x8102,o29x8133,o29x8497])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0149 : Tree := (.leaf
    [o29x7805,o29x8326,o29x8540,o29x8261,o29x7762,o29x8630,o29x8497])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0150 : Tree := (.split [o29x8554, o29x7880, o29x7809,
    o29x8526, o29x7847, o29x8804, o29x8481, o29x8558,
   o29x7901, o29x7857, o29x8360, o29x7973, o29x8625, o29x8409, o29x8141, o29x8139, o29x8825,
   o29x7978, o29x8656, o29x8420, o29x8109, o29x8224, o29x8199, o29x8226] q29x8f3Part0146
    q29x8f3Part0147 q29x8f3Part0148 q29x8f3Part0149)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0151 : Tree := (.leaf [o29x8258, o29x7589, o29x7756,
    o29x8376, o29x8265, o29x7701, o29x8353,
   o29x8088, o29x7689])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0152 : Tree := (.leaf
    [o29x7589,o29x7809,o29x8314,o29x7701,o29x8558,o29x8353,o29x8360,o29x8141,o29x8375])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0153 : Tree := (.leaf
    [o29x7756,o29x7809,o29x8481,o29x8558,o29x8141])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0154 : Tree := (.leaf
    [o29x8258,o29x7589,o29x7756,o29x7809,o29x7701,o29x7689,o29x8579])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0155 : Tree := (.split [o29x8554, o29x7880, o29x8540,
    o29x8526, o29x8462, o29x8261, o29x7847, o29x8508,
   o29x7762, o29x7857, o29x8137, o29x8270, o29x8296, o29x7973, o29x8625, o29x8383, o29x7991,
   o29x8143, o29x8139, o29x8630, o29x8344, o29x7978, o29x8656, o29x8657, o29x8420, o29x8109,
   o29x7736] q29x8f3Part0151 q29x8f3Part0152 q29x8f3Part0153 q29x8f3Part0154)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0156 : Tree := (.split [o29x7680, o29x7754, o29x7803,
    o29x7893, o29x8297, o29x7673, o29x7623, o29x7825,
   o29x7662, o29x8576, o29x8493, o29x8749, o29x7723, o29x8332, o29x7854, o29x7752, o29x7718,
   o29x7648, o29x8588, o29x8760, o29x8092, o29x8762, o29x8790, o29x8112, o29x7768, o29x8082,
   o29x7750, o29x8522, o29x7990, o29x7975, o29x8395, o29x8565, o29x8198, o29x8770, o29x7659,
   o29x8646] q29x8f3Part0140 q29x8f3Part0145 q29x8f3Part0150 q29x8f3Part0155)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0157 : Tree := (.leaf [o29x8258, o29x7662, o29x7689,
    o29x8630, o29x8644])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0158 : Tree := (.leaf
    [o29x7806,o29x8481,o29x7730,o29x8630,o29x8644])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0159 : Tree := (.leaf [o29x7806,o29x8481,o29x8644])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0160 : Tree := (.leaf
    [o29x8444,o29x7806,o29x8258,o29x8481,o29x7813,o29x8630])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0161 : Tree := (.split [o29x7680, o29x7803, o29x7673,
    o29x7756, o29x8261, o29x8749,
   o29x7762, o29x8760, o29x8762, o29x8296, o29x7990, o29x8395, o29x8416, o29x8565, o29x7736,
   o29x8359] q29x8f3Part0157 q29x8f3Part0158 q29x8f3Part0159 q29x8f3Part0160)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0162 : Tree := (.leaf [o29x7803, o29x7949, o29x8395,
   o29x7736])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0163 : Tree := (.leaf [o29x8491,o29x7803,o29x8102])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0164 : Tree := (.leaf [o29x8491,o29x8102,o29x8732])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0165 : Tree := (.leaf [o29x8491,o29x7803])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0166 : Tree := (.split [o29x7805, o29x7680, o29x7806,
    o29x7673, o29x8481, o29x7722, o29x8760, o29x8092,
   o29x8762, o29x7730, o29x7874, o29x7990, o29x8565] q29x8f3Part0162 q29x8f3Part0163
    q29x8f3Part0164 q29x8f3Part0165)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0170 : Tree := (.leaf [o29x8630])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0171 : Tree := (.split
    [o29x8491,o29x7805,o29x7680,o29x8444,o29x7849,o29x8478,o29x8546,o29x8481] q29x8f3Part0167
    q29x8f3Part0168 q29x8f3Part0169 q29x8f3Part0170)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0172 : Tree := (.leaf [o29x7756])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0173 : Tree := (.leaf [o29x8491,o29x8546])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0174 : Tree := (.leaf [o29x8491,o29x8546])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0175 : Tree := (.leaf [o29x8491,o29x7756])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0176 : Tree := (.split [o29x7680, o29x8444, o29x8323,
    o29x7806, o29x7673, o29x7852, o29x8481, o29x7949,
   o29x8296, o29x7874, o29x7943, o29x8828, o29x8630, o29x7708, o29x8644, o29x7736] q29x8f3Part0172
    q29x8f3Part0173 q29x8f3Part0174 q29x8f3Part0175)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0177 : Tree := (.split [o29x7754, o29x7893, o29x8297,
    o29x8554, o29x7880, o29x8326, o29x8540, o29x7623,
   o29x7809, o29x8506, o29x8526, o29x8462, o29x7847, o29x7825, o29x8576, o29x8493, o29x7723,
   o29x8750, o29x7901, o29x7854, o29x8588, o29x7764, o29x8431, o29x7856, o29x8403, o29x7918,
   o29x7857, o29x8112, o29x8820, o29x7768, o29x8408, o29x8082, o29x7973, o29x8625, o29x8522,
   o29x8133, o29x7975, o29x8563, o29x7966, o29x8139, o29x8497, o29x8631, o29x8579, o29x8770,
   o29x7978, o29x8656, o29x8657, o29x8826, o29x8420, o29x8109, o29x8224, o29x8634, o29x8199,
   o29x8827, o29x8646] q29x8f3Part0161 q29x8f3Part0166 q29x8f3Part0171 q29x8f3Part0176)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0178 : Tree := (.leaf [o29x7701, o29x8070])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0179 : Tree := (.leaf [o29x7723,o29x7701])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0180 : Tree := (.leaf [o29x7723,o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0181 : Tree := (.leaf [o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0182 : Tree := (.split [o29x8637, o29x7589, o29x8259,
    o29x8398, o29x7942, o29x7689] q29x8f3Part0178 q29x8f3Part0179 q29x8f3Part0180
    q29x8f3Part0181)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0183 : Tree := (.leaf [o29x7589, o29x8259, o29x8265,
    o29x8088, o29x7689])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0184 : Tree := (.leaf
    [o29x8259,o29x8265,o29x8088,o29x7689,o29x8579])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0185 : Tree := (.leaf [o29x8444,o29x7874,o29x8440,o29x8579])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0186 : Tree := (.leaf
    [o29x8444,o29x8265,o29x8829,o29x7689,o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0187 : Tree := (.split [o29x8554, o29x7825, o29x7662,
    o29x8749, o29x7723, o29x8270, o29x7975, o29x8770] q29x8f3Part0183 q29x8f3Part0184
    q29x8f3Part0185 q29x8f3Part0186)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0188 : Tree := (.leaf [o29x8398])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0190 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0191 : Tree := (.leaf [o29x8423])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0192 : Tree := (.split [o29x8444, o29x7806, o29x8554,
    o29x7825, o29x7723, o29x7874, o29x8440, o29x8068,
   o29x8579] q29x8f3Part0188 q29x8f3Part0189 q29x8f3Part0190 q29x8f3Part0191)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0193 : Tree := (.leaf [o29x7589,o29x7689])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0194 : Tree := (.leaf [o29x8554,o29x8265,o29x7723,o29x7689])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0195 : Tree := (.leaf [o29x7806,o29x7723,o29x7874])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0196 : Tree := (.leaf [o29x7806,o29x8265])
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0197 : Tree := (.split
    [o29x8637,o29x8444,o29x8398,o29x8270,o29x8440] q29x8f3Part0193 q29x8f3Part0194
    q29x8f3Part0195 q29x8f3Part0196)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0198 : Tree := (.split [o29x7680, o29x7754, o29x8323,
    o29x7893, o29x8297, o29x8258, o29x7880, o29x8326,
   o29x7673, o29x8540, o29x7623, o29x7756, o29x7809, o29x8526, o29x8462, o29x8261, o29x7847,
   o29x7747, o29x8576, o29x8493, o29x7762, o29x7812, o29x7600, o29x8588, o29x8430, o29x8760,
   o29x8431, o29x7813, o29x7857, o29x8137, o29x8296, o29x8112, o29x7768, o29x7973, o29x8625,
   o29x8522, o29x7990, o29x8143, o29x7953, o29x8488, o29x8139, o29x8395, o29x7955, o29x8416,
   o29x8505, o29x8630, o29x8497, o29x8631, o29x8632, o29x8657, o29x8420, o29x7736, o29x8359,
   o29x7870, o29x8646] q29x8f3Part0182 q29x8f3Part0187 q29x8f3Part0192 q29x8f3Part0197)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0199 : Tree := (.split [o29x8460, o29x7910, o29x7850,
    o29x8380, o29x8658, o29x7876, o29x8528, o29x7845,
   o29x8541, o29x8772, o29x7808, o29x7974, o29x8560, o29x8163, o29x8134, o29x8773, o29x8532,
   o29x7728, o29x8095, o29x8354, o29x8525, o29x7860, o29x8521, o29x8474, o29x8613, o29x8776,
   o29x8476, o29x7904, o29x7883, o29x8436, o29x8774, o29x8643, o29x7909, o29x8638, o29x7714,
   o29x8797, o29x8135, o29x8583, o29x8449, o29x8091, o29x8136, o29x8768, o29x8821, o29x7980,
   o29x8645, o29x8655, o29x8121, o29x8822, o29x8757, o29x8661, o29x8789, o29x8207] q29x8f3Part0135
    q29x8f3Part0156 q29x8f3Part0177 q29x8f3Part0198)
/-- Generated certificate helper. -/
noncomputable def q29x8f3Part0200 : Tree := (.split [] q29x8f3Part0028 q29x8f3Part0029
    q29x8f3Part0114 q29x8f3Part0199)

/-- Generated certificate tree. -/
noncomputable def q29x8f3 : Tree := q29x8f3Part0200
theorem okq29x8f3 : (covered 29 dirs29 (4, 0, 4) (0, -1, 0) (1, 0, 1) q29x8f3 |||
  (sunMask% [
      "120008400000028z153/4002z53/4z742/6z500/1z14/206004000000004018z105/1z33/8001z",
      "11/2z170/dz24/1z35/82z14/2z55/1z117/1z18/az10/8z117/408001z27/60868z28/10434z1",
      "9/3z21/2z650/8088z32/2z21/400022z24/2z24/22004a000000004008z21/25z41/80000008z",
      "231/c000c8z40/400008z30/4z14/80000000004080018000002z40/8z45/1z176/10080000000",
      "4z86/3z22/20008z96/8z519/8z70/20045z283/c0010008z68/c6z17/118000cz13/1z62/4600",
      "1318004cz14/2001300098z31/608z629/c00402004z842/4008z60/20008z38/1018880c04z22",
      "/4444400001z905/2200400000001002z19/8z289/8z47/5z20/10008z12/1004z124/4102z34/",
      "204z21/8z83/840442002z16/88z14/8z11/102z175/40000008000000008z40/4004az15/25z4",
      "5/14000004z55/8z26/1z81/5z154/84000004z47/2z46/2a1142000040008z160/80108z17/42",
      "z32/2z126/8z96/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
