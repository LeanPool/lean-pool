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


/-- Subdivision tree `q29x8f1` for the tripleq29x8face1 case. -/
noncomputable def q29x8f1_part_0000 : Tree := (.leaf [o29x7804, o29x8449])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0001 : Tree := (.leaf [o29x7804,o29x8449])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0002 : Tree := (.leaf [o29x7804,o29x8449])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0003 : Tree := (.leaf [o29x7594,o29x8449])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0004 : Tree := (.split [o29x8444, o29x8227, o29x7803,
    o29x7653, o29x8445, o29x8446, o29x8447, o29x8448, o29x8065] q29x8f1_part_0000 q29x8f1_part_0001
    q29x8f1_part_0002 q29x8f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0005 : Tree := (.leaf [o29x8227, o29x7803,
   o29x7653, o29x8448, o29x7818])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0006 : Tree := (.leaf [o29x7841,o29x8448,o29x7818])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0007 : Tree := (.leaf [o29x8227,o29x7653,o29x8448,o29x8452])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0008 : Tree := (.leaf [o29x7803,o29x7653,o29x8453,o29x7818])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0009 : Tree := (.split [o29x7805, o29x8444, o29x8445,
    o29x8450, o29x7947, o29x8451] q29x8f1_part_0005 q29x8f1_part_0006 q29x8f1_part_0007
    q29x8f1_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0010 : Tree := (.leaf [o29x8257, o29x8456])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0011 : Tree := (.leaf [o29x7805,o29x8456])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0012 : Tree := (.leaf [o29x7805,o29x8456])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0013 : Tree := (.leaf [o29x7805])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0014 : Tree := (.split [o29x7807, o29x8227, o29x7804,
    o29x8445, o29x7841, o29x7824, o29x8447, o29x8448,
   o29x8454, o29x8455, o29x8019, o29x8065, o29x8452] q29x8f1_part_0010 q29x8f1_part_0011
    q29x8f1_part_0012 q29x8f1_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0015 : Tree := (.leaf [o29x8460, o29x8227, o29x7719])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0016 : Tree := (.leaf [o29x8460,o29x8453])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0017 : Tree := (.leaf [o29x8444,o29x8227,o29x8448,o29x8065])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0018 : Tree := (.leaf [o29x8460,o29x8453,o29x7719,o29x8461])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0019 : Tree := (.split [o29x7803, o29x7653, o29x8445,
    o29x8450, o29x7845, o29x8446, o29x8457, o29x7818,
   o29x8458, o29x8459, o29x8449] q29x8f1_part_0015 q29x8f1_part_0016 q29x8f1_part_0017
    q29x8f1_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0020 : Tree := (.split [o29x7788, o29x7709, o29x8421,
    o29x8422, o29x7643, o29x7645, o29x7590, o29x8423, o29x8424,
    o29x8425, o29x8328, o29x8262, o29x7789, o29x7790, o29x8264, o29x8426, o29x8427, o29x7792,
    o29x8428, o29x8429, o29x8430, o29x8431, o29x7813, o29x7793, o29x8432, o29x7794, o29x8433,
    o29x7664, o29x7795, o29x8434, o29x7797, o29x7832, o29x8435, o29x7943, o29x8436, o29x8437,
    o29x7798, o29x7800, o29x7801, o29x7613, o29x8076, o29x8438, o29x8439, o29x8440, o29x8441,
    o29x8070, o29x8442, o29x8058, o29x8443, o29x8068] q29x8f1_part_0004 q29x8f1_part_0009
    q29x8f1_part_0014 q29x8f1_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0021 : Tree := (.leaf [o29x8450, o29x8264, o29x8453])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0022 : Tree := (.leaf [o29x8474,o29x8453,o29x8135,o29x8475])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0023 : Tree := (.leaf [o29x8448,o29x8476,o29x8135])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0024 : Tree := (.leaf [o29x8450,o29x8264,o29x8453,o29x8475])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0025 : Tree := (.split [o29x7788, o29x7645, o29x7590,
    o29x8328,
   o29x8262, o29x7841, o29x7824, o29x7789, o29x8472, o29x8432, o29x7794, o29x8269, o29x7832,
   o29x8437, o29x7800, o29x8473, o29x8440] q29x8f1_part_0021 q29x8f1_part_0022 q29x8f1_part_0023
    q29x8f1_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0026 : Tree := (.leaf [o29x7590, o29x8262, o29x7835,
    o29x7789, o29x8490, o29x7836,
   o29x8472, o29x7794, o29x7837, o29x7832, o29x8437, o29x7800])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0027 : Tree := (.leaf [o29x8491, o29x8492, o29x7789,
    o29x7876, o29x8493, o29x7830, o29x8494, o29x8495,
   o29x7837, o29x7832, o29x7946, o29x7867, o29x8496, o29x8497])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0028 : Tree := (.leaf
    [o29x8498,o29x7850,o29x8492,o29x8493,o29x8499,o29x8494,o29x7837,o29x7832,o29x8437])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0029 : Tree := (.leaf [o29x8491, o29x7590, o29x7835,
    o29x7876, o29x8490, o29x7834, o29x8494, o29x8495,
   o29x7958, o29x7800])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0030 : Tree := (.split [o29x8477, o29x8478, o29x8479,
    o29x8480, o29x8481, o29x7828, o29x8482, o29x7894,
   o29x8483, o29x8484, o29x8485, o29x8486, o29x8487, o29x8453, o29x7801, o29x8488, o29x8440,
   o29x8475, o29x8489] q29x8f1_part_0026 q29x8f1_part_0027 q29x8f1_part_0028 q29x8f1_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0031 : Tree := (.leaf [o29x8498, o29x7645,
   o29x8503, o29x8262, o29x8448, o29x8432, o29x8269])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0032 : Tree := (.leaf
    [o29x8498,o29x8477,o29x8503,o29x8482,o29x8453,o29x8489])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0033 : Tree := (.leaf
    [o29x8498,o29x8477,o29x7645,o29x8503,o29x8482,o29x8448,o29x8269,o29x8453,o29x8489])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0034 : Tree := (.leaf
    [o29x8477,o29x7645,o29x8262,o29x8482,o29x8269,o29x7800])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0035 : Tree := (.split [o29x8478, o29x8422, o29x7590,
    o29x7916, o29x7824, o29x7835, o29x7789, o29x8481,
   o29x7836, o29x8499, o29x7828, o29x8500, o29x8472, o29x7794, o29x7837, o29x8501, o29x7832,
   o29x8437, o29x8502, o29x8455, o29x7801, o29x8441, o29x8475] q29x8f1_part_0031 q29x8f1_part_0032
    q29x8f1_part_0033 q29x8f1_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0036 : Tree := (.leaf [o29x7788, o29x7643, o29x8506,
   o29x8450, o29x7834, o29x8269])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0037 : Tree := (.leaf
    [o29x8326,o29x8506,o29x7738,o29x8450,o29x8481,o29x7834,o29x8269,o29x7958,o29x8507])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0038 : Tree := (.leaf [o29x7645, o29x7789, o29x8481,
    o29x8508, o29x7894, o29x8269, o29x7860, o29x7832,
   o29x8437, o29x8509])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0039 : Tree := (.leaf
    [o29x7788,o29x8323,o29x7643,o29x8506,o29x8450,o29x7977,o29x7834,o29x8269])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0040 : Tree := (.split [o29x8478, o29x8422, o29x7590,
    o29x8328, o29x8480, o29x8262, o29x7824, o29x7835,
   o29x8490, o29x7836, o29x8472, o29x8432, o29x8504, o29x8474, o29x8453, o29x7800, o29x8473,
   o29x8488, o29x8440, o29x8135, o29x8475, o29x8505] q29x8f1_part_0036 q29x8f1_part_0037
    q29x8f1_part_0038 q29x8f1_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0041 : Tree := (.split [o29x7805, o29x7807, o29x8444,
    o29x7588, o29x8423, o29x8424, o29x7809, o29x8462,
   o29x7810, o29x7811, o29x7790, o29x8426, o29x8463, o29x8464, o29x7812, o29x8428, o29x8430,
   o29x8431, o29x7813, o29x7947, o29x8289, o29x7814, o29x7793, o29x7815, o29x8465, o29x8466,
   o29x7816, o29x7817, o29x8467, o29x7943, o29x8436, o29x7818, o29x8468, o29x8469, o29x8165,
   o29x8451, o29x8470, o29x8471, o29x7823] q29x8f1_part_0025 q29x8f1_part_0030 q29x8f1_part_0035
    q29x8f1_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0046 : Tree := (.split [o29x7788, o29x8498, o29x7843,
    o29x7804,
   o29x8262, o29x8456, o29x8264, o29x8499, o29x8429, o29x8454, o29x8440] q29x8f1_part_0042
    q29x8f1_part_0043 q29x8f1_part_0044 q29x8f1_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0047 : Tree := (.leaf [o29x7788, o29x7804, o29x7943])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0048 : Tree := (.leaf
    [o29x8477,o29x8423,o29x8481,o29x8482,o29x8431,o29x8453,o29x8475])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0049 : Tree := (.leaf
    [o29x8477,o29x8517,o29x7844,o29x8481,o29x8482])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0050 : Tree := (.leaf
    [o29x8423,o29x8262,o29x8481,o29x8431,o29x8432,o29x8465,o29x7943])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0051 : Tree := (.split [o29x8498, o29x7843, o29x7809,
    o29x8503, o29x8456, o29x8499, o29x8515, o29x7947,
   o29x7814, o29x7815, o29x8516, o29x8466, o29x8451] q29x8f1_part_0047 q29x8f1_part_0048
    q29x8f1_part_0049 q29x8f1_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0052 : Tree := (.leaf [o29x7788, o29x8262, o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0053 : Tree := (.leaf [o29x7947,o29x8518,o29x8451])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0054 : Tree := (.leaf [o29x7788,o29x8519])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0055 : Tree := (.leaf [o29x7788,o29x8262,o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0056 : Tree := (.split [o29x8498, o29x8257, o29x7843,
    o29x7809, o29x7804, o29x8517, o29x8456, o29x8499,
   o29x8515, o29x7815, o29x8454, o29x8452, o29x8284] q29x8f1_part_0052 q29x8f1_part_0053
    q29x8f1_part_0054 q29x8f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0057 : Tree := (.leaf [o29x8227, o29x7843, o29x7643,
    o29x8456, o29x8499])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0058 : Tree := (.leaf
    [o29x8498,o29x7843,o29x8456,o29x8264,o29x8499])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0059 : Tree := (.leaf
    [o29x8498,o29x7843,o29x8456,o29x8264,o29x8499])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0060 : Tree := (.leaf
    [o29x7643,o29x8445,o29x8450,o29x8264,o29x7818,o29x7800])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0061 : Tree := (.split [o29x7788, o29x8423, o29x7809,
    o29x8262, o29x7947, o29x8432, o29x7943, o29x8440] q29x8f1_part_0057 q29x8f1_part_0058
    q29x8f1_part_0059 q29x8f1_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0062 : Tree := (.split [o29x7805, o29x7807, o29x8444,
    o29x7588, o29x8422, o29x7645, o29x7590, o29x8424,
   o29x8425, o29x8328, o29x7841, o29x7824, o29x7810, o29x7789, o29x8510, o29x7790, o29x8426,
   o29x8463, o29x7836, o29x8464, o29x8428, o29x8430, o29x8472, o29x7917, o29x7813, o29x8448,
   o29x7793, o29x7794, o29x8269, o29x7837, o29x8511, o29x7797, o29x7832, o29x7817, o29x8435,
   o29x8437, o29x8512, o29x8455, o29x8513, o29x7940, o29x7801, o29x8019, o29x8441, o29x8442,
   o29x8058, o29x8471, o29x8509, o29x8514] q29x8f1_part_0046 q29x8f1_part_0051 q29x8f1_part_0056
    q29x8f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0063 : Tree := (.leaf [o29x8264, o29x8441])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0064 : Tree := (.leaf [o29x7805])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0065 : Tree := (.leaf [o29x8264,o29x8441])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0066 : Tree := (.leaf [o29x8326])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0067 : Tree := (.split [o29x8460, o29x8424, o29x7790,
    o29x8434, o29x8272, o29x8521,
   o29x8435, o29x8070, o29x7719, o29x8461] q29x8f1_part_0063 q29x8f1_part_0064 q29x8f1_part_0065
    q29x8f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0068 : Tree := (.leaf [o29x7805])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0069 : Tree := (.leaf [o29x8137])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0070 : Tree := (.leaf [o29x7805])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0071 : Tree := (.leaf [o29x8137,o29x8292])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0072 : Tree := (.split [o29x8460, o29x8326, o29x8424,
    o29x7809, o29x7790, o29x7834, o29x8156, o29x8522,
   o29x7953] q29x8f1_part_0068 q29x8f1_part_0069 q29x8f1_part_0070 q29x8f1_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0073 : Tree := (.leaf [o29x8460,
   o29x8264, o29x7832])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0074 : Tree := (.leaf
    [o29x8323,o29x7809,o29x8264,o29x7816,o29x7832,o29x8524])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0075 : Tree := (.leaf
    [o29x7803,o29x7809,o29x7841,o29x7789,o29x8264,o29x7797,o29x7832])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0076 : Tree := (.leaf [o29x8460,o29x8521])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0077 : Tree := (.split [o29x7805, o29x7824, o29x7790,
    o29x8435, o29x8437, o29x8523, o29x8442] q29x8f1_part_0073 q29x8f1_part_0074 q29x8f1_part_0075
    q29x8f1_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0078 : Tree := (.leaf [o29x8424, o29x8434])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0079 : Tree := (.leaf [o29x8424,o29x7809])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0080 : Tree := (.leaf [o29x8424,o29x8434])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0082 : Tree := (.split [o29x8460, o29x7893, o29x8326,
    o29x8462, o29x8137, o29x8156, o29x8272, o29x8525,
   o29x7953, o29x8070] q29x8f1_part_0078 q29x8f1_part_0079 q29x8f1_part_0080 q29x8f1_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0083 : Tree := (.split [o29x7788, o29x7709, o29x8444,
    o29x8422, o29x7643, o29x7645, o29x7590, o29x8423,
   o29x8328, o29x8262, o29x8450, o29x7747, o29x8464, o29x8428, o29x8431, o29x7813, o29x7947,
   o29x8520, o29x7948, o29x8432, o29x8504, o29x8269, o29x7795, o29x8387, o29x8453, o29x7943,
   o29x8436, o29x7952, o29x7818, o29x7800, o29x8473, o29x8458, o29x8440, o29x7892, o29x7968,
   o29x8449, o29x8068] q29x8f1_part_0067 q29x8f1_part_0072 q29x8f1_part_0077 q29x8f1_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0084 : Tree := (.split [o29x7754, o29x8397, o29x7755,
    o29x7756, o29x7757, o29x8398, o29x7758,
    o29x8399, o29x7759, o29x7760, o29x7761, o29x7762, o29x7763, o29x8400, o29x7764, o29x8401,
    o29x8402, o29x8403, o29x7765, o29x7766, o29x8404, o29x7897, o29x8405, o29x7767, o29x8406,
    o29x7768, o29x8407, o29x7770, o29x8408, o29x7771, o29x7874, o29x8409, o29x7772, o29x8410,
    o29x8219, o29x7773, o29x7774, o29x8411, o29x7775, o29x8412, o29x7778, o29x7779, o29x8413,
    o29x8013, o29x7866, o29x7780, o29x8414, o29x7781, o29x7782, o29x8415, o29x8416, o29x8417,
    o29x7783, o29x7784, o29x7785, o29x7786, o29x7787, o29x8418, o29x8419, o29x8420]
    q29x8f1_part_0020 q29x8f1_part_0041 q29x8f1_part_0062 q29x8f1_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0085 : Tree := (.leaf [o29x7758, o29x7826, o29x7881])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0086 : Tree := (.leaf [o29x8498,o29x8503])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0087 : Tree := (.leaf [o29x8498,o29x8503,o29x7826])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0088 : Tree := (.leaf [o29x7834])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0089 : Tree := (.split [o29x7805, o29x8546, o29x8492,
    o29x8493, o29x7828, o29x8520, o29x8547,
   o29x7772, o29x7801, o29x7780, o29x8548, o29x8471] q29x8f1_part_0085 q29x8f1_part_0086
    q29x8f1_part_0087 q29x8f1_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0090 : Tree := (.leaf [o29x8498,
   o29x8546, o29x7793, o29x7801, o29x8471])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0091 : Tree := (.leaf [o29x8498,o29x7890,o29x8098,o29x8102])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0092 : Tree := (.leaf [o29x8498,o29x7890,o29x8550,o29x8102])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0093 : Tree := (.leaf
    [o29x8546,o29x7890,o29x8098,o29x8100,o29x7793,o29x8551])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0094 : Tree := (.split [o29x7805, o29x8503, o29x8492,
    o29x8493, o29x7828, o29x8549, o29x8548] q29x8f1_part_0090 q29x8f1_part_0091 q29x8f1_part_0092
    q29x8f1_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0095 : Tree := (.leaf [o29x7826])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0096 : Tree := (.leaf [o29x8493,o29x7826])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0097 : Tree := (.leaf [o29x7826])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0098 : Tree := (.leaf [o29x8493])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0099 : Tree := (.split [o29x7805, o29x8498, o29x8546,
    o29x8503, o29x8499, o29x7828, o29x8550, o29x7793,
   o29x7837, o29x7801] q29x8f1_part_0095 q29x8f1_part_0096 q29x8f1_part_0097 q29x8f1_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0100 : Tree := (.leaf [o29x8098, o29x7834, o29x7828,
    o29x7780])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0101 : Tree := (.leaf [o29x8098,o29x7834,o29x7828])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0102 : Tree := (.leaf [o29x7828,o29x7780])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0103 : Tree := (.leaf
    [o29x8098,o29x7834,o29x7957,o29x8553,o29x8049])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0104 : Tree := (.split [o29x8372, o29x8546, o29x7974,
    o29x8134, o29x8520, o29x8552, o29x7881, o29x8068,
   o29x8091, o29x8548, o29x8471, o29x8224] q29x8f1_part_0100 q29x8f1_part_0101 q29x8f1_part_0102
    q29x8f1_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0105 : Tree := (.split [o29x7754, o29x7807,
   o29x8444, o29x7806, o29x8423, o29x8540, o29x7757, o29x7809, o29x8425, o29x8462, o29x7810,
   o29x7811, o29x8541, o29x8428, o29x7764, o29x8430, o29x7872, o29x8205, o29x8542, o29x8519,
   o29x7817, o29x7818, o29x8543, o29x8544, o29x8545, o29x7907, o29x8416, o29x8093, o29x8496,
   o29x7822] q29x8f1_part_0089 q29x8f1_part_0094 q29x8f1_part_0099 q29x8f1_part_0104)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0107 : Tree := (.leaf [o29x7724,o29x8131,o29x8210])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0108 : Tree := (.leaf [o29x7724,o29x8131,o29x8210])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0109 : Tree := (.leaf [o29x8134])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0110 : Tree := (.split [o29x7807, o29x8498, o29x7893,
   o29x8425, o29x8462, o29x8098, o29x8541, o29x7828, o29x7752] q29x8f1_part_0106 q29x8f1_part_0107
    q29x8f1_part_0108 q29x8f1_part_0109)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0112 : Tree := (.leaf [o29x7700])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0113 : Tree := (.leaf [o29x8567])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0114 : Tree := (.leaf [o29x7700,o29x8134])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0115 : Tree := (.split [o29x7807, o29x8498, o29x7893,
    o29x7841, o29x8098, o29x7724, o29x8131, o29x7752,
   o29x8360, o29x8210] q29x8f1_part_0111 q29x8f1_part_0112 q29x8f1_part_0113 q29x8f1_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0116 : Tree := (.leaf [o29x8462, o29x8098, o29x7907])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0117 : Tree := (.leaf [o29x8098,o29x8191,o29x7752])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0118 : Tree := (.leaf [o29x7790,o29x8191,o29x8568])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0119 : Tree := (.leaf [o29x8462,o29x8098,o29x7752])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0120 : Tree := (.split [o29x7807, o29x8498, o29x7893,
    o29x8425, o29x7841, o29x7724, o29x8131, o29x8210,
   o29x8567] q29x8f1_part_0116 q29x8f1_part_0117 q29x8f1_part_0118 q29x8f1_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0121 : Tree := (.leaf [o29x7807, o29x7907])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0122 : Tree := (.leaf [o29x8498,o29x7724])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0123 : Tree := (.leaf [o29x7807,o29x8498,o29x7724])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0124 : Tree := (.leaf [o29x8540])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0125 : Tree := (.split [o29x7700, o29x7893, o29x8462,
    o29x8098, o29x8541, o29x8134, o29x8360, o29x8569,
   o29x8135] q29x8f1_part_0121 q29x8f1_part_0122 q29x8f1_part_0123 q29x8f1_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0126 : Tree := (.split [o29x7805, o29x7754, o29x7806,
    o29x8554, o29x7886, o29x7757, o29x8555, o29x8398,
   o29x8556, o29x8125, o29x7810, o29x7888, o29x8557, o29x7890, o29x7936, o29x8558, o29x7842,
   o29x8559, o29x7808, o29x7974, o29x8560, o29x8100, o29x7878, o29x8112, o29x8102, o29x7903,
   o29x8103, o29x7817, o29x8561, o29x8549, o29x8551, o29x8132, o29x8562, o29x7829, o29x7892,
   o29x8206, o29x8563, o29x8564, o29x8565, o29x8566] q29x8f1_part_0110 q29x8f1_part_0115
    q29x8f1_part_0120 q29x8f1_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0127 : Tree := (.leaf [o29x8444,
   o29x8567])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0128 : Tree := (.leaf [o29x7890,o29x8210,o29x8567])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0129 : Tree := (.leaf [o29x8567])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0130 : Tree := (.leaf [o29x8444])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0131 : Tree := (.split [o29x7754, o29x8556, o29x8573,
    o29x7911, o29x7826, o29x8499, o29x8550] q29x8f1_part_0127 q29x8f1_part_0128 q29x8f1_part_0129
    q29x8f1_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0132 : Tree := (.leaf [o29x7754, o29x8573, o29x8499,
    o29x8575])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0133 : Tree := (.leaf
    [o29x7754,o29x8573,o29x8191,o29x7974,o29x8568])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0134 : Tree := (.leaf
    [o29x8573,o29x8499,o29x8575,o29x8428,o29x8568])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0135 : Tree := (.leaf [o29x7754,o29x8573,o29x7974])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0136 : Tree := (.split [o29x8574, o29x8555, o29x8556,
    o29x7890, o29x7724, o29x8131, o29x8210, o29x8567] q29x8f1_part_0132 q29x8f1_part_0133
    q29x8f1_part_0134 q29x8f1_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0137 : Tree := (.leaf [o29x8556])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0138 : Tree := (.leaf [o29x8556])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0139 : Tree := (.leaf [o29x8556])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0140 : Tree := (.leaf [o29x8556])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0141 : Tree := (.split [o29x8574, o29x8573, o29x7890,
    o29x7911, o29x7826, o29x8499, o29x8131, o29x8575,
   o29x8428, o29x8210, o29x8567] q29x8f1_part_0137 q29x8f1_part_0138 q29x8f1_part_0139
    q29x8f1_part_0140)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0142 : Tree := (.leaf [o29x8493,o29x7911,o29x8541,o29x8550])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0143 : Tree := (.leaf
    [o29x8574,o29x7724,o29x8131,o29x7974,o29x8210])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0144 : Tree := (.leaf
    [o29x8574,o29x8573,o29x7911,o29x8499,o29x8131,o29x8210,o29x8567])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0145 : Tree := (.leaf [o29x8493,o29x8541])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0146 : Tree := (.split [o29x7754,o29x8556,o29x7890]
    q29x8f1_part_0142 q29x8f1_part_0143 q29x8f1_part_0144 q29x8f1_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0147 : Tree := (.split [o29x7805, o29x7807, o29x8498,
    o29x7806, o29x8554, o29x8423, o29x7757, o29x8425,
   o29x8503, o29x8462, o29x8480, o29x8125, o29x7810, o29x8557, o29x7811, o29x7790, o29x7936,
   o29x7842, o29x8559, o29x7828, o29x7937, o29x8560, o29x8570, o29x7898, o29x8571, o29x8102,
   o29x7817, o29x7919, o29x7801, o29x8572, o29x7829, o29x8206, o29x8442, o29x7875] q29x8f1_part_0131
    q29x8f1_part_0136 q29x8f1_part_0141 q29x8f1_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0148 : Tree := (.leaf [o29x7807, o29x8297, o29x8326])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0149 : Tree := (.leaf
    [o29x8555,o29x8100,o29x8103,o29x8580,o29x8565])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0150 : Tree := (.leaf [o29x7807,o29x8100,o29x8551])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0151 : Tree := (.leaf [o29x8297,o29x8326,o29x8581,o29x8100])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0152 : Tree := (.split [o29x8444, o29x8546, o29x7757,
    o29x8425, o29x7810, o29x7834,
   o29x7957, o29x8430, o29x8520, o29x8561] q29x8f1_part_0148 q29x8f1_part_0149 q29x8f1_part_0150
    q29x8f1_part_0151)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0153 : Tree := (.leaf [o29x8425,
   o29x7810, o29x7820])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0154 : Tree := (.leaf
    [o29x7810,o29x7878,o29x8360,o29x8582,o29x8564])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0155 : Tree := (.leaf [o29x8425,o29x7810,o29x7820,o29x8564])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0156 : Tree := (.leaf [o29x7810,o29x7820,o29x7909,o29x8583])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0157 : Tree := (.split [o29x7700, o29x8555, o29x7957,
    o29x8102, o29x8103, o29x7829, o29x8565] q29x8f1_part_0153 q29x8f1_part_0154 q29x8f1_part_0155
    q29x8f1_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0158 : Tree := (.leaf [o29x7828, o29x7793])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0159 : Tree := (.leaf
    [o29x8555,o29x7828,o29x7752,o29x7957,o29x8087])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0160 : Tree := (.leaf [o29x8498,o29x7828])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0161 : Tree := (.leaf [o29x8555,o29x7957,o29x8087])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0162 : Tree := (.split [o29x7807, o29x7893, o29x7757,
    o29x8425, o29x7810, o29x8100, o29x8102, o29x7817,
   o29x8410, o29x8551, o29x8565] q29x8f1_part_0158 q29x8f1_part_0159 q29x8f1_part_0160
    q29x8f1_part_0161)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0163 : Tree := (.leaf [o29x8444, o29x8297, o29x7757,
   o29x7722])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0164 : Tree := (.leaf [o29x7700,o29x8103])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0165 : Tree := (.leaf [o29x7700,o29x8444,o29x8103])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0166 : Tree := (.leaf [o29x7700,o29x8444,o29x8388])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0167 : Tree := (.split [o29x7893, o29x8326, o29x8546,
    o29x8581, o29x7957, o29x8430, o29x8100, o29x8402,
   o29x8520, o29x8580, o29x7820, o29x7909, o29x7829] q29x8f1_part_0163 q29x8f1_part_0164
    q29x8f1_part_0165 q29x8f1_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0168 : Tree := (.split [o29x7805, o29x7754, o29x7806,
    o29x8554, o29x7880, o29x8540, o29x7809, o29x8462,
   o29x8557, o29x7890, o29x8576, o29x8493, o29x7723, o29x7900, o29x8098, o29x8541, o29x8577,
   o29x7901, o29x7974, o29x7937, o29x8560, o29x7764, o29x8134, o29x8403, o29x8112, o29x7903,
   o29x7881, o29x8578, o29x8549, o29x8569, o29x8562, o29x8563, o29x7966, o29x7907, o29x8548,
   o29x8566, o29x8579] q29x8f1_part_0152 q29x8f1_part_0157 q29x8f1_part_0162 q29x8f1_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0169 : Tree := (.split [o29x8491, o29x7848, o29x7849,
    o29x8478, o29x8424, o29x7850, o29x8506, o29x8526,
   o29x7851, o29x8527, o29x7928, o29x7825, o29x7760, o29x7852, o29x8481, o29x7830, o29x8528,
   o29x7853, o29x7827, o29x8529, o29x7763, o29x7812, o29x8494, o29x7854, o29x8530, o29x7831,
   o29x7855, o29x7856, o29x8495, o29x8531, o29x8518, o29x8532, o29x7765, o29x7858, o29x8525,
   o29x7859, o29x7925, o29x8501, o29x8453, o29x7861, o29x7862, o29x8533, o29x7982, o29x8534,
   o29x7988, o29x8413, o29x8535, o29x7864, o29x7865, o29x8536, o29x8475, o29x7866, o29x8537,
   o29x7867, o29x7869, o29x8538, o29x8497, o29x7870, o29x8539] q29x8f1_part_0105 q29x8f1_part_0126
    q29x8f1_part_0147 q29x8f1_part_0168)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0170 : Tree := (.leaf [o29x7754, o29x8255, o29x8284])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0171 : Tree := (.leaf [o29x7754,o29x8255,o29x8606])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0172 : Tree := (.leaf [o29x8255,o29x8606])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0173 : Tree := (.leaf [o29x7754,o29x7645,o29x8423,o29x8607])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0174 : Tree := (.split [o29x8421, o29x7590, o29x7755,
    o29x7844, o29x7761, o29x7762, o29x7764, o29x8472, o29x8603,
   o29x8519, o29x8604, o29x8605, o29x8030] q29x8f1_part_0170 q29x8f1_part_0171 q29x8f1_part_0172
    q29x8f1_part_0173)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0175 : Tree := (.leaf [o29x7888, o29x8472, o29x8608])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0176 : Tree := (.leaf [o29x7849,o29x8494])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0177 : Tree := (.leaf
    [o29x7888,o29x8494,o29x8446,o29x8472,o29x8608])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0178 : Tree := (.leaf [o29x8541,o29x8494])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0179 : Tree := (.split [o29x8478, o29x8421, o29x8423,
    o29x7850, o29x8481, o29x8603, o29x8519, o29x8604,
   o29x7922, o29x8567, o29x7822, o29x7926] q29x8f1_part_0175 q29x8f1_part_0176 q29x8f1_part_0177
    q29x8f1_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0180 : Tree := (.leaf [o29x8481,
   o29x8064, o29x8604, o29x8605])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0181 : Tree := (.leaf [o29x7850,o29x7931,o29x7925,o29x8604])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0182 : Tree := (.leaf
    [o29x8481,o29x8609,o29x7925,o29x7930,o29x8064])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0183 : Tree := (.leaf [o29x7850,o29x8481,o29x8604])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0184 : Tree := (.split [o29x8255, o29x7888, o29x8472,
    o29x8519, o29x7922, o29x8606, o29x8567] q29x8f1_part_0180 q29x8f1_part_0181 q29x8f1_part_0182
    q29x8f1_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0185 : Tree := (.leaf [o29x7645, o29x7590, o29x7844,
    o29x8603])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0186 : Tree := (.leaf [o29x8478,o29x8603,o29x7926])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0187 : Tree := (.leaf
    [o29x7888,o29x8603,o29x7922,o29x8606,o29x8030])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0188 : Tree := (.leaf [o29x8478,o29x7645,o29x7590])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0189 : Tree := (.split [o29x7754, o29x8423, o29x7755,
    o29x7850, o29x8481, o29x7761, o29x8464, o29x7764,
   o29x8472, o29x8610] q29x8f1_part_0185 q29x8f1_part_0186 q29x8f1_part_0187 q29x8f1_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0190 : Tree := (.split [o29x8491, o29x8444,
   o29x8397, o29x8422, o29x7843, o29x8424, o29x7756, o29x7916, o29x8517, o29x7824, o29x8456,
   o29x7758, o29x7760, o29x7901, o29x8550, o29x8515, o29x8430, o29x7917, o29x8448, o29x8289,
   o29x8600, o29x7793, o29x8403, o29x7918, o29x8466, o29x8511, o29x7771, o29x7919, o29x7772,
   o29x8194, o29x8455, o29x8601, o29x8452, o29x8602, o29x8218, o29x8514, o29x7787] q29x8f1_part_0174
    q29x8f1_part_0179 q29x8f1_part_0184 q29x8f1_part_0189)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0191 : Tree := (.leaf [o29x7758, o29x7793])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0192 : Tree := (.leaf
    [o29x7886,o29x8527,o29x7936,o29x8575,o29x7854,o29x8102,o29x8616])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0193 : Tree := (.leaf
    [o29x7886,o29x8575,o29x8515,o29x8617,o29x8616])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0194 : Tree := (.leaf [o29x7758,o29x8527,o29x7937,o29x7793])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0195 : Tree := (.split [o29x8444, o29x8517, o29x7939]
    q29x8f1_part_0191 q29x8f1_part_0192 q29x8f1_part_0193 q29x8f1_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0196 : Tree := (.leaf [o29x7939])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0197 : Tree := (.leaf [o29x7939])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0198 : Tree := (.leaf [o29x7939])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0199 : Tree := (.leaf [o29x7939])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0200 : Tree := (.split [o29x7886, o29x8517, o29x8527,
    o29x7936, o29x7812, o29x8131, o29x8575, o29x7854,
   o29x8495, o29x8102, o29x8616] q29x8f1_part_0196 q29x8f1_part_0197 q29x8f1_part_0198
    q29x8f1_part_0199)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0201 : Tree := (.leaf [o29x8444, o29x7936, o29x8515])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0202 : Tree := (.leaf
    [o29x7936,o29x7812,o29x8131,o29x7854,o29x8105])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0203 : Tree := (.leaf
    [o29x8444,o29x7936,o29x8618,o29x8515,o29x8105])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0204 : Tree := (.leaf [o29x8444,o29x7936,o29x8131,o29x7854])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0205 : Tree := (.split [o29x7886, o29x8517, o29x7888,
    o29x7939, o29x8575, o29x8617, o29x8102, o29x8616] q29x8f1_part_0201 q29x8f1_part_0202
    q29x8f1_part_0203 q29x8f1_part_0204)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0206 : Tree := (.leaf [o29x7754])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0207 : Tree := (.leaf [o29x8102])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0208 : Tree := (.leaf [o29x8517,o29x8102,o29x8616])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0209 : Tree := (.leaf [o29x7754,o29x8102])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0210 : Tree := (.split
    [o29x8444,o29x8527,o29x7939,o29x7936,o29x7854,o29x7937,o29x8495] q29x8f1_part_0206
    q29x8f1_part_0207 q29x8f1_part_0208 q29x8f1_part_0209)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0211 : Tree := (.split [o29x8491, o29x7849, o29x8478,
    o29x8397, o29x7843, o29x8423, o29x7757, o29x7850,
   o29x7916, o29x8526, o29x8480, o29x8573, o29x7928, o29x7811, o29x7760, o29x8611, o29x7931,
   o29x8559, o29x8494, o29x8550, o29x8017, o29x8531, o29x8571, o29x8519, o29x8612, o29x8613,
   o29x7932, o29x8562, o29x8475, o29x8614, o29x8615, o29x8567, o29x7875, o29x8497] q29x8f1_part_0195
    q29x8f1_part_0200 q29x8f1_part_0205 q29x8f1_part_0210)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0212 : Tree := (.leaf [o29x7756])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0213 : Tree := (.leaf [o29x7849,o29x8478,o29x8617])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0214 : Tree := (.leaf [o29x7849,o29x8617])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0215 : Tree := (.leaf [o29x8478,o29x8466])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0216 : Tree := (.split [o29x8255, o29x8421, o29x7760,
   o29x8448, o29x8600, o29x7793, o29x8621, o29x8012, o29x8514] q29x8f1_part_0212 q29x8f1_part_0213
    q29x8f1_part_0214 q29x8f1_part_0215)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0217 : Tree := (.leaf [o29x7760, o29x8446, o29x8600])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0218 : Tree := (.leaf [o29x8526,o29x8618,o29x8105])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0219 : Tree := (.leaf [o29x8618,o29x8446,o29x8600])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0220 : Tree := (.leaf [o29x7760,o29x8600,o29x8466])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0221 : Tree := (.split [o29x7849, o29x8478, o29x8421,
    o29x7850, o29x8622, o29x8575, o29x8617, o29x8102,
   o29x8616] q29x8f1_part_0217 q29x8f1_part_0218 q29x8f1_part_0219 q29x8f1_part_0220)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0222 : Tree := (.leaf [o29x8255, o29x8448])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0223 : Tree := (.leaf [o29x8102])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0224 : Tree := (.leaf [o29x8255])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0226 : Tree := (.split [o29x7849, o29x8478, o29x8421,
    o29x8622, o29x8575, o29x8446, o29x8600, o29x8617,
   o29x8616, o29x8012] q29x8f1_part_0222 q29x8f1_part_0223 q29x8f1_part_0224 q29x8f1_part_0225)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0227 : Tree := (.leaf [o29x8448])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0228 : Tree := (.leaf [o29x8575,o29x8617,o29x8616])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0229 : Tree := (.leaf [o29x8575,o29x8617,o29x8616])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0230 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0231 : Tree := (.split [o29x7849, o29x8478, o29x8421,
    o29x7850, o29x7760, o29x8494, o29x8446, o29x8600,
   o29x7793] q29x8f1_part_0227 q29x8f1_part_0228 q29x8f1_part_0229 q29x8f1_part_0230)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0232 : Tree := (.split [o29x8491, o29x8444, o29x8397,
    o29x7843, o29x8574, o29x8423, o29x8555, o29x7916,
   o29x8517, o29x8573, o29x7938, o29x7888, o29x7939, o29x7852, o29x8611, o29x7931, o29x8609,
   o29x8515, o29x7917, o29x8603, o29x8017, o29x8531, o29x8619, o29x7925, o29x8519, o29x8407,
   o29x8612, o29x7771, o29x7919, o29x8194, o29x7922, o29x8475, o29x8606, o29x8452, o29x8567,
   o29x8602, o29x8620, o29x8610, o29x8218, o29x7926] q29x8f1_part_0216 q29x8f1_part_0221
    q29x8f1_part_0226 q29x8f1_part_0231)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0233 : Tree := (.leaf [o29x7836, o29x8464, o29x8472,
    o29x8600, o29x8624])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0234 : Tree := (.leaf [o29x8494,o29x8465])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0235 : Tree := (.leaf [o29x8464,o29x8494,o29x8600])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0236 : Tree := (.leaf [o29x8464,o29x8494,o29x8600,o29x8465])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0237 : Tree := (.split [o29x7588, o29x7755, o29x7761,
    o29x8515,
   o29x8448, o29x7766, o29x8436, o29x8437, o29x7772, o29x7818, o29x8411, o29x8601] q29x8f1_part_0233
    q29x8f1_part_0234 q29x8f1_part_0235 q29x8f1_part_0236)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0238 : Tree := (.leaf [o29x7758])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0239 : Tree := (.leaf [o29x8495])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0240 : Tree := (.leaf [o29x7758,o29x8495])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0241 : Tree := (.leaf [o29x8495])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0242 : Tree := (.split [o29x8491, o29x7849, o29x7755,
    o29x7928, o29x8541, o29x8494, o29x7854, o29x7937,
   o29x8537, o29x8497] q29x8f1_part_0238 q29x8f1_part_0239 q29x8f1_part_0240 q29x8f1_part_0241)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0243 : Tree := (.leaf [o29x7755,
   o29x8517, o29x8541, o29x8603, o29x8600, o29x7926])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0244 : Tree := (.leaf [o29x7849,o29x8517,o29x7937,o29x8567])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0245 : Tree := (.leaf [o29x7849,o29x8517,o29x8600,o29x8567])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0246 : Tree := (.leaf
    [o29x7849,o29x7755,o29x8541,o29x7818,o29x8497])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0247 : Tree := (.split [o29x8491, o29x7758, o29x7928,
    o29x7830, o29x8494, o29x7772, o29x8218] q29x8f1_part_0243 q29x8f1_part_0244 q29x8f1_part_0245
    q29x8f1_part_0246)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0248 : Tree := (.leaf [o29x8464])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0249 : Tree := (.leaf [o29x7849,o29x7928,o29x8495])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0250 : Tree := (.leaf [o29x7849,o29x7928])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0251 : Tree := (.leaf [o29x8493,o29x8495,o29x8601])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0252 : Tree := (.split [o29x8491, o29x7755, o29x7758,
    o29x7830, o29x7761, o29x8494, o29x8465, o29x7772,
   o29x7818, o29x7981, o29x8497, o29x8548] q29x8f1_part_0248 q29x8f1_part_0249 q29x8f1_part_0250
    q29x8f1_part_0251)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0253 : Tree := (.split [o29x7754, o29x8444, o29x8478,
    o29x8397, o29x8423, o29x8424, o29x7756, o29x7757,
   o29x7850, o29x8480, o29x7760, o29x8481, o29x7812, o29x7764, o29x8500, o29x8430, o29x7793,
   o29x7894, o29x8483, o29x8466, o29x7816, o29x7833, o29x7943, o29x8502, o29x8410, o29x7773,
   o29x7829, o29x8475, o29x8471, o29x8623] q29x8f1_part_0237 q29x8f1_part_0242 q29x8f1_part_0247
    q29x8f1_part_0252)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0254 : Tree := (.split [o29x7805, o29x7807, o29x8498,
    o29x8477, o29x7809, o29x8425, o29x8503, o29x8584,
   o29x8462, o29x8398, o29x8492, o29x7810, o29x8399, o29x7789, o29x7759, o29x7790, o29x8585,
   o29x7911, o29x8586, o29x7826, o29x7842, o29x7827, o29x8587, o29x7792, o29x8499, o29x7828,
   o29x8428, o29x8588, o29x8482, o29x8589, o29x8518, o29x8590, o29x7815, o29x8516, o29x7897,
   o29x7837, o29x8484, o29x7912, o29x8501, o29x7913, o29x8408, o29x8453, o29x7817, o29x8591,
   o29x7951, o29x8592, o29x8593, o29x7801, o29x8594, o29x7915, o29x8595, o29x7864, o29x7866,
   o29x8596, o29x8564, o29x8597, o29x8598, o29x7786, o29x8599] q29x8f1_part_0190 q29x8f1_part_0211
    q29x8f1_part_0232 q29x8f1_part_0253)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0255 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0256 : Tree := (.leaf [o29x7809,o29x7729])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0257 : Tree := (.leaf [o29x8424,o29x7809])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0258 : Tree := (.leaf [o29x7809,o29x7729])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0259 : Tree := (.split [o29x7788, o29x8421, o29x7590,
    o29x7760, o29x8432, o29x8269, o29x7897, o29x7727,
   o29x8406, o29x8636] q29x8f1_part_0255 q29x8f1_part_0256 q29x8f1_part_0257 q29x8f1_part_0258)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0260 : Tree := (.leaf [o29x7788,
   o29x7968])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0261 : Tree := (.leaf
    [o29x8637,o29x8424,o29x7745,o29x8622,o29x8528,o29x8638,o29x8639])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0262 : Tree := (.leaf
    [o29x7709,o29x8424,o29x7745,o29x8544,o29x8639,o29x8640])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0263 : Tree := (.leaf [o29x7788,o29x7745,o29x8639])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0264 : Tree := (.split [o29x8491, o29x8526, o29x8576,
    o29x8613, o29x7963, o29x8091, o29x8060] q29x8f1_part_0260 q29x8f1_part_0261 q29x8f1_part_0262
    q29x8f1_part_0263)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0265 : Tree := (.leaf [o29x8432, o29x7674])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0266 : Tree := (.leaf [o29x8491])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0267 : Tree := (.leaf [o29x8432])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0268 : Tree := (.leaf [o29x8491])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0269 : Tree := (.split [o29x7788, o29x7590, o29x8424,
    o29x7809, o29x8526, o29x8464, o29x8269, o29x8406,
   o29x7782] q29x8f1_part_0265 q29x8f1_part_0266 q29x8f1_part_0267 q29x8f1_part_0268)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0270 : Tree := (.leaf [o29x7590])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0271 : Tree := (.leaf [o29x7745,o29x7971])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0272 : Tree := (.leaf [o29x8491])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0273 : Tree := (.leaf [o29x7745,o29x7971])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0274 : Tree := (.split [o29x7788, o29x7809, o29x8526,
    o29x7727, o29x7729, o29x8636, o29x8613, o29x8366,
   o29x8641, o29x7968] q29x8f1_part_0270 q29x8f1_part_0271 q29x8f1_part_0272 q29x8f1_part_0273)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0275 : Tree := (.split [o29x8460,
   o29x7754, o29x8323, o29x8297, o29x8258, o29x7880, o29x8326, o29x7757, o29x7738, o29x8262,
   o29x7847, o29x7747, o29x7761, o29x8400, o29x7834, o29x7812, o29x8431, o29x7813, o29x8401,
   o29x7603, o29x8137, o29x8007, o29x8296, o29x8156, o29x7768, o29x8407, o29x8521, o29x7959,
   o29x8436, o29x7866, o29x8068, o29x8416, o29x8417, o29x8505, o29x7921, o29x8471, o29x8419]
    q29x8f1_part_0259 q29x8f1_part_0264 q29x8f1_part_0269 q29x8f1_part_0274)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0276 : Tree := (.leaf [o29x8258, o29x7738, o29x7745,
    o29x8647, o29x8505,
   o29x8471])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0277 : Tree := (.leaf
    [o29x7849,o29x8554,o29x7745,o29x7723,o29x7854])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0278 : Tree := (.leaf
    [o29x7849,o29x8554,o29x7745,o29x7723,o29x7854])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0279 : Tree := (.leaf
    [o29x7680,o29x8258,o29x8554,o29x7723,o29x7854])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0280 : Tree := (.split [o29x8460, o29x8424, o29x7757,
    o29x7747, o29x8401,
   o29x8137, o29x7768, o29x8416] q29x8f1_part_0276 q29x8f1_part_0277 q29x8f1_part_0278
    q29x8f1_part_0279)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0281 : Tree := (.leaf [o29x8460, o29x7747, o29x7768])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0282 : Tree := (.leaf [o29x8460,o29x7829])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0283 : Tree := (.leaf [o29x7827,o29x8401,o29x8648])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0284 : Tree := (.leaf [o29x8460,o29x7747,o29x7768])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0285 : Tree := (.split [o29x7849, o29x7910, o29x8554,
    o29x8424, o29x8380, o29x7890, o29x7723, o29x8529,
   o29x7854, o29x7974, o29x8112, o29x8388, o29x7714] q29x8f1_part_0281 q29x8f1_part_0282
    q29x8f1_part_0283 q29x8f1_part_0284)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0286 : Tree := (.leaf [o29x7757, o29x7810, o29x7747,
   o29x7813, o29x8137, o29x7780, o29x8416])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0287 : Tree := (.leaf
    [o29x7848,o29x8581,o29x7810,o29x7890,o29x7831])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0288 : Tree := (.leaf
    [o29x7848,o29x7757,o29x7810,o29x7831,o29x7813,o29x7817,o29x7866])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0289 : Tree := (.leaf [o29x8460,o29x8380,o29x8416])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0290 : Tree := (.split [o29x7849, o29x8554, o29x8424,
    o29x7928, o29x7723, o29x8463, o29x8529, o29x7854,
   o29x7974, o29x8401, o29x7858, o29x8648, o29x7907] q29x8f1_part_0286 q29x8f1_part_0287
    q29x8f1_part_0288 q29x8f1_part_0289)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0291 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0292 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0293 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0294 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0295 : Tree := (.split [o29x8460, o29x7849, o29x8554,
    o29x7745, o29x8380, o29x7747, o29x7723, o29x7854,
   o29x7725, o29x7768, o29x7714] q29x8f1_part_0291 q29x8f1_part_0292 q29x8f1_part_0293
    q29x8f1_part_0294)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0296 : Tree := (.split [o29x8491, o29x7754, o29x8372,
    o29x8478, o29x8297, o29x7880, o29x8326, o29x7809,
   o29x7850, o29x7969, o29x8526, o29x7847, o29x8576, o29x8622, o29x8481, o29x8528, o29x8541,
   o29x7834, o29x7812, o29x8560, o29x7764, o29x7957, o29x8431, o29x8134, o29x7902, o29x7814,
   o29x8553, o29x8642, o29x8156, o29x7971, o29x8613, o29x8643, o29x7818, o29x7965, o29x8569,
   o29x7905, o29x8638, o29x8639, o29x8475, o29x7963, o29x8091, o29x8136, o29x8497, o29x8579,
   o29x8644, o29x8645, o29x8646] q29x8f1_part_0280 q29x8f1_part_0285 q29x8f1_part_0290
    q29x8f1_part_0295)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0297 : Tree := (.leaf [o29x8460, o29x7709, o29x8258,
    o29x8652, o29x7759, o29x8464, o29x8156])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0298 : Tree := (.leaf [o29x8297, o29x7956, o29x7810,
    o29x8528, o29x8542, o29x8156, o29x7965, o29x8653,
   o29x8639, o29x8091])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0299 : Tree := (.leaf
    [o29x7590,o29x7810,o29x8450,o29x7759,o29x8464,o29x8156,o29x7773,o29x8654])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0300 : Tree := (.leaf
    [o29x8460,o29x8258,o29x7738,o29x7759,o29x8464,o29x8156])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0301 : Tree := (.split [o29x7807, o29x7880, o29x8326,
    o29x8584, o29x7835,
   o29x7847, o29x7811, o29x7747, o29x8490, o29x7957, o29x8553, o29x8137, o29x8007, o29x7767,
   o29x7768, o29x8621, o29x7817, o29x7800, o29x8013, o29x7866, o29x8505, o29x7921] q29x8f1_part_0297
    q29x8f1_part_0298 q29x8f1_part_0299 q29x8f1_part_0300)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0302 : Tree := (.leaf [o29x7848, o29x8297,
   o29x7747, o29x7831, o29x8156, o29x8505])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0303 : Tree := (.leaf
    [o29x7848,o29x7849,o29x8297,o29x7928,o29x7831,o29x8134,o29x8156,o29x8468,o29x7866])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0304 : Tree := (.leaf
    [o29x7848,o29x7849,o29x7928,o29x8482,o29x8468,o29x7866])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0305 : Tree := (.leaf
    [o29x7849,o29x8297,o29x7928,o29x7747,o29x8134,o29x8137,o29x8156])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0306 : Tree := (.split [o29x7807, o29x7880, o29x8326,
    o29x7810, o29x8557, o29x8490, o29x8576, o29x8528,
   o29x8494, o29x7854, o29x7957, o29x7872, o29x8553, o29x8642, o29x7971, o29x7817, o29x7864,
   o29x8639, o29x8537, o29x8093, o29x8091, o29x8497, o29x8579] q29x8f1_part_0302 q29x8f1_part_0303
    q29x8f1_part_0304 q29x8f1_part_0305)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0307 : Tree := (.leaf [o29x7805, o29x8326, o29x8479,
    o29x7835, o29x8490, o29x7826,
   o29x8464, o29x7828, o29x7773, o29x8505])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0308 : Tree := (.leaf
    [o29x7849,o29x8425,o29x7758,o29x7830,o29x7828,o29x7854,o29x8639,o29x8537,o29x8091])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0309 : Tree := (.leaf [o29x7805, o29x8479, o29x8492,
    o29x7758, o29x7830, o29x8528, o29x7826, o29x7828,
   o29x8484, o29x8485, o29x7773, o29x7801, o29x8639, o29x8537])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0310 : Tree := (.leaf [o29x8326, o29x7835, o29x7747,
    o29x8490, o29x8528, o29x7957, o29x8553, o29x8007,
   o29x8639, o29x8091, o29x8505])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0311 : Tree := (.split [o29x7848, o29x7807, o29x7810,
    o29x7876, o29x7811, o29x8494, o29x7831, o29x8205,
   o29x8542, o29x7767, o29x7768, o29x7817, o29x8468, o29x7946, o29x8165, o29x8022, o29x7866,
   o29x7867, o29x8497] q29x8f1_part_0307 q29x8f1_part_0308 q29x8f1_part_0309 q29x8f1_part_0310)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0312 : Tree := (.leaf [o29x7738, o29x7745, o29x7817,
    o29x7866])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0313 : Tree := (.leaf [o29x8134,o29x8621,o29x8067])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0314 : Tree := (.leaf [o29x8621,o29x7817,o29x8013,o29x7866])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0315 : Tree := (.leaf [o29x7738,o29x7745,o29x7866])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0316 : Tree := (.split [o29x8460, o29x8297, o29x8326,
    o29x7847, o29x7747, o29x8576, o29x8622, o29x8528,
   o29x7957, o29x8137, o29x8642, o29x8156, o29x7768, o29x8639, o29x8091, o29x8505, o29x7921]
    q29x8f1_part_0312 q29x8f1_part_0313 q29x8f1_part_0314 q29x8f1_part_0315)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0317 : Tree := (.split [o29x8491, o29x7754, o29x8372,
    o29x8478, o29x8424, o29x7757, o29x7809, o29x8526,
   o29x8480, o29x7760, o29x8481, o29x7900, o29x8541, o29x8463, o29x8529, o29x7834, o29x7812,
   o29x8428, o29x7764, o29x8431, o29x7813, o29x8401, o29x7902, o29x7814, o29x8648, o29x8487,
   o29x8649, o29x8457, o29x7818, o29x8544, o29x8475, o29x7780, o29x8650, o29x8068, o29x8416,
   o29x8471, o29x8489, o29x8651] q29x8f1_part_0301 q29x8f1_part_0306 q29x8f1_part_0311
    q29x8f1_part_0316)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0318 : Tree := (.leaf [o29x7788, o29x8366, o29x8641,
    o29x7866])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0319 : Tree := (.leaf [o29x7680,o29x7754,o29x8134,o29x8661])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0320 : Tree := (.leaf [o29x7788,o29x7866])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0321 : Tree := (.leaf [o29x7788,o29x7680,o29x8366])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0322 : Tree := (.split [o29x8637, o29x7738,
   o29x8658, o29x8647, o29x7752, o29x8659, o29x8660, o29x7959, o29x8471, o29x7823, o29x8419]
    q29x8f1_part_0318 q29x8f1_part_0319 q29x8f1_part_0320 q29x8f1_part_0321)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0323 : Tree := (.leaf [o29x8491])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0324 : Tree := (.leaf [o29x8491,o29x7723])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0325 : Tree := (.leaf [o29x8491,o29x7723])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0326 : Tree := (.leaf [o29x7910,o29x7723])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0327 : Tree := (.split [o29x7680, o29x7754, o29x8380,
    o29x8647, o29x8576, o29x8622, o29x8163, o29x8134,
   o29x8112, o29x7714, o29x8579, o29x8661, o29x8646] q29x8f1_part_0323 q29x8f1_part_0324
    q29x8f1_part_0325 q29x8f1_part_0326)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0328 : Tree := (.leaf [o29x8637, o29x8658,
   o29x7866, o29x8471])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0329 : Tree := (.leaf [o29x7680,o29x8658,o29x8134,o29x8112])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0330 : Tree := (.leaf [o29x8622,o29x8134,o29x8471])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0331 : Tree := (.leaf
    [o29x8637,o29x7680,o29x8658,o29x8134,o29x8471])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0332 : Tree := (.split [o29x8491, o29x7754, o29x7738,
    o29x8647, o29x8401, o29x8648] q29x8f1_part_0328 q29x8f1_part_0329 q29x8f1_part_0330
    q29x8f1_part_0331)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0333 : Tree := (.leaf [o29x8265, o29x7959])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0334 : Tree := (.leaf [o29x8380,o29x7959])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0335 : Tree := (.leaf [o29x8380,o29x7959])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0336 : Tree := (.leaf [o29x8380,o29x7959])
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0337 : Tree := (.split [o29x8637, o29x7680, o29x7754,
    o29x8658, o29x8647, o29x7752, o29x8163, o29x8134,
   o29x8661] q29x8f1_part_0333 q29x8f1_part_0334 q29x8f1_part_0335 q29x8f1_part_0336)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0338 : Tree := (.split [o29x8460, o29x8323, o29x7893,
    o29x8297, o29x8258, o29x7880, o29x8326, o29x7757,
   o29x7809, o29x7850, o29x8526, o29x7745, o29x7847, o29x7747, o29x8528, o29x8541, o29x7812,
   o29x7725, o29x7764, o29x8431, o29x7813, o29x7902, o29x7967, o29x8532, o29x8137, o29x7728,
   o29x8642, o29x8296, o29x8354, o29x7729, o29x8015, o29x7971, o29x7768, o29x8636, o29x8613,
   o29x7973, o29x8436, o29x8643, o29x8638, o29x8639, o29x7963, o29x8068, o29x8416, o29x8091,
   o29x8505, o29x8497, o29x8655, o29x8656, o29x8657, o29x7736] q29x8f1_part_0322 q29x8f1_part_0327
    q29x8f1_part_0332 q29x8f1_part_0337)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0339 : Tree := (.split [o29x8444, o29x7806, o29x8423,
    o29x8540, o29x8546, o29x8506, o29x8462, o29x7852,
   o29x8493, o29x7853, o29x7762, o29x8587, o29x7901, o29x8430, o29x7947, o29x8402, o29x8520,
   o29x8590, o29x7948, o29x8552, o29x8095, o29x8525, o29x8465, o29x8474, o29x8453, o29x7951,
   o29x7874, o29x7943, o29x7952, o29x8116, o29x8625, o29x8522, o29x8626, o29x8578, o29x8533,
   o29x8627, o29x8628, o29x8016, o29x8458, o29x8073, o29x7953, o29x8488, o29x8440, o29x7892,
   o29x8629, o29x7865, o29x8563, o29x7954, o29x7955, o29x8415, o29x8496, o29x8630, o29x8548,
   o29x7822, o29x8631, o29x8632, o29x8633, o29x8224, o29x8634, o29x8635] q29x8f1_part_0275
    q29x8f1_part_0296 q29x8f1_part_0317 q29x8f1_part_0338)
/-- Generated certificate helper. -/
noncomputable def q29x8f1_part_0340 : Tree := (.split [] q29x8f1_part_0084 q29x8f1_part_0169
    q29x8f1_part_0254 q29x8f1_part_0339)

/-- Generated certificate tree. -/
noncomputable def q29x8f1 : Tree := q29x8f1_part_0340
theorem okq29x8f1 : (covered 29 dirs29 (4, 0, 4) (-1, 0, 0) (0, 1, 1) q29x8f1 |||
  (sunMask% [
      "1z105/cz42/500008z378/20c02820408az10/45z10/28z21/450804000000001120000000b000",
      "0000cz106/8z53/20000000014z67/4z325/2z495/4z121/2z418/402880100000880000000520",
      "00050c2z99/8z27/81001z21/400400001z27/2z46/40088z33/4400004z35/2z96/1z112/4z17",
      "/1z82/1z19/8z335/10000800000001222z16/404z14/990189000080000000020060004z51/18",
      "01008000800048004z17/2001z10/100cz69/82z21/9z189/4z94/20820010208z39/422811143",
      "114020808z11/280000002z409/2z168/2z599/8z68/c2z19/8z261/842z10/1044z15/240az36",
      "/78a00000000220600050140000001z19/109100040002z13/224661001004z15/4z25/9804z23",
      "2/6402z40/4084z12/8000021z20/4000cz76/1z217/4z278/1z31/14z34/4z477/8228z14/504",
      "5z27/208a00000005z18/a00000008z19/1z41/28z23/1z997/1z444/a10a00000000040914z39",
      "/a000001005000004528021000008000001401008000040000000001z121/4z137/28000000004",
      "z51/2001z31/14z48/1z40/2z525/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
