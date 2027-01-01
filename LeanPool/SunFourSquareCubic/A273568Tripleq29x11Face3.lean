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


/-- Subdivision tree `q29x11f3` for the tripleq29x11face3 case. -/
noncomputable def q29x11f3_part_0000 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0001 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0002 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0003 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0004 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0005 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0006 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0007 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0008 : Tree := (.leaf [o29x9866, o29x8259, o29x10052,
    o29x9985, o29x9837, o29x8490, o29x10065, o29x8274,
   o29x10273, o29x10151, o29x9793, o29x8741, o29x9922, o29x10274, o29x8775])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0009 : Tree := (.split [o29x10068, o29x10090, o29x8261,
    o29x8658, o29x8376, o29x8508, o29x8427, o29x9969,
   o29x9838, o29x8773, o29x8532, o29x8833, o29x8387, o29x8354, o29x10113, o29x10153, o29x9979,
   o29x8486, o29x8636, o29x8846, o29x9813, o29x10150, o29x9789, o29x8776, o29x10266, o29x8324,
   o29x8439, o29x10267, o29x8638, o29x8639, o29x10268, o29x8583, o29x8615, o29x10269, o29x10270,
   o29x10271, o29x8321, o29x8866, o29x10272, o29x8252, o29x8420] q29x11f3_part_0005
    q29x11f3_part_0006 q29x11f3_part_0007 q29x11f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0010 : Tree := (.split [o29x10076, o29x10246, o29x10049,
    o29x8380, o29x10078, o29x8894, o29x8314, o29x8528,
   o29x8558, o29x10111, o29x10247, o29x10079, o29x8760, o29x10064, o29x10248, o29x10249,
   o29x8761, o29x8781, o29x10250, o29x8504, o29x10251, o29x8762, o29x8763, o29x9788, o29x8552,
   o29x9935, o29x10252, o29x8521, o29x10253, o29x8765, o29x10254, o29x10255, o29x10256,
   o29x10257, o29x10258, o29x10259, o29x8537, o29x10260, o29x8766, o29x10261, o29x10262,
   o29x8767, o29x8768, o29x8548, o29x8769, o29x10263, o29x10264, o29x10265, o29x8771]
    q29x11f3_part_0002 q29x11f3_part_0003 q29x11f3_part_0004 q29x11f3_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0011 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0012 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0013 : Tree := (.leaf [o29x8328,o29x10065,o29x10259])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0014 : Tree := (.leaf [o29x8328,o29x9988,o29x10065])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0015 : Tree := (.split [o29x9836, o29x8323, o29x8228,
    o29x9845, o29x8298, o29x10113, o29x8385, o29x9844,
   o29x10254, o29x8836, o29x8687, o29x8638, o29x8629, o29x10279] q29x11f3_part_0011
    q29x11f3_part_0012 q29x11f3_part_0013 q29x11f3_part_0014)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0016 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0017 : Tree := (.leaf [o29x8323, o29x9772,
   o29x9866, o29x9845, o29x10250, o29x8296, o29x10254, o29x8629])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0018 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0019 : Tree := (.leaf
    [o29x10003,o29x9772,o29x9866,o29x8526,o29x9845,o29x10114])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0020 : Tree := (.leaf
    [o29x10003,o29x9772,o29x9866,o29x9845,o29x9871,o29x10114])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0021 : Tree := (.split [o29x10246, o29x8380, o29x8490,
    o29x8528, o29x8558, o29x10111, o29x8532, o29x10280,
   o29x9994, o29x8354, o29x10113, o29x10065, o29x10273, o29x8604, o29x8687, o29x8638, o29x10257,
   o29x8583, o29x10259, o29x8537, o29x10281, o29x10264, o29x10265] q29x11f3_part_0017
    q29x11f3_part_0018 q29x11f3_part_0019 q29x11f3_part_0020)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0022 : Tree := (.leaf [o29x9836, o29x10003, o29x8637,
    o29x8323, o29x8228, o29x9844])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0023 : Tree := (.leaf
    [o29x8323,o29x10246,o29x10254,o29x10257,o29x10279,o29x10259])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0024 : Tree := (.leaf
    [o29x10003,o29x8637,o29x10246,o29x8532,o29x10114,o29x10257,o29x8583,o29x10259])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0025 : Tree := (.leaf
    [o29x10003,o29x8637,o29x8323,o29x10114])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0026 : Tree := (.split [o29x9772, o29x9773, o29x9866,
    o29x8328, o29x8490, o29x8528, o29x9845, o29x10141,
   o29x8298, o29x10113, o29x8385, o29x9988, o29x10065, o29x10273, o29x8604, o29x8436, o29x8687,
   o29x8638, o29x8629] q29x11f3_part_0022 q29x11f3_part_0023 q29x11f3_part_0024 q29x11f3_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0027 : Tree := (.split [o29x10090, o29x8259, o29x8326,
    o29x10076, o29x8261, o29x10049, o29x8658, o29x9837,
   o29x8294, o29x9782, o29x8427, o29x8386, o29x8760, o29x9838, o29x8495, o29x10064, o29x10248,
   o29x10005, o29x10249, o29x10006, o29x8781, o29x8504, o29x10251, o29x8763, o29x8552, o29x8387,
   o29x9945, o29x10153, o29x8274, o29x9979, o29x8521, o29x8636, o29x8846, o29x8580, o29x9813,
   o29x10150, o29x9789, o29x8776, o29x10253, o29x10266, o29x8324, o29x10256, o29x10267,
   o29x10268, o29x8320, o29x9793, o29x10275, o29x9846, o29x8866, o29x8768, o29x10276, o29x10277,
   o29x10047, o29x8769, o29x10278, o29x8841, o29x10263, o29x8252, o29x8777, o29x10274, o29x8775]
    q29x11f3_part_0015 q29x11f3_part_0016 q29x11f3_part_0021 q29x11f3_part_0026)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0028 : Tree := (.split [o29x8460, o29x9796, o29x9986,
    o29x10236, o29x8576, o29x8493, o29x8749,
    o29x8362, o29x8350, o29x8316, o29x10237, o29x10140, o29x8332, o29x9852, o29x8353, o29x10099,
    o29x8560, o29x10142, o29x8295, o29x10238, o29x8751, o29x10239, o29x10240, o29x8383, o29x8752,
    o29x8753, o29x8356, o29x9963, o29x8917, o29x10241, o29x8754, o29x8391, o29x10144, o29x8375,
    o29x9862, o29x10027, o29x10242, o29x10101, o29x10086, o29x8861, o29x8755, o29x10243,
    o29x10244, o29x8645, o29x8756, o29x8796, o29x10245, o29x8632, o29x10152, o29x8656, o29x8759]
    q29x11f3_part_0000 q29x11f3_part_0001 q29x11f3_part_0010 q29x11f3_part_0027)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0029 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0030 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0031 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0032 : Tree := (.leaf
    [o29x8381,o29x9866,o29x10053,o29x10220])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0033 : Tree := (.leaf [o29x10003, o29x9866, o29x8297,
    o29x10021, o29x9986, o29x10054, o29x10115, o29x8801,
   o29x10065, o29x8405, o29x8864, o29x10307, o29x10281])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0034 : Tree := (.split [o29x8460, o29x10049,
   o29x8749, o29x8528, o29x10237, o29x8772, o29x9969, o29x8773, o29x10250, o29x8779, o29x10304,
   o29x10129, o29x10252, o29x8521, o29x10239, o29x10305, o29x10088, o29x10083, o29x10256,
   o29x10241, o29x10306, o29x8803, o29x10263, o29x8854] q29x11f3_part_0030 q29x11f3_part_0031
    q29x11f3_part_0032 q29x11f3_part_0033)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0035 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0036 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0037 : Tree := (.leaf
    [o29x8477,o29x9848,o29x10053,o29x10083,o29x10223])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0038 : Tree := (.leaf
    [o29x9824,o29x10053,o29x8354,o29x10083,o29x10241])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0039 : Tree := (.split [o29x8381, o29x9847, o29x9808,
    o29x10308, o29x8318, o29x10220, o29x10309, o29x8332,
   o29x10310, o29x10012, o29x8801, o29x10250, o29x10311, o29x10312, o29x10313, o29x8904,
   o29x10314, o29x8908] q29x11f3_part_0035 q29x11f3_part_0036 q29x11f3_part_0037 q29x11f3_part_0038)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0040 : Tree := (.leaf [o29x9866,
   o29x10049, o29x8332, o29x8618, o29x9969, o29x8613, o29x10311, o29x10317, o29x10312])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0041 : Tree := (.leaf
    [o29x8381,o29x9847,o29x9808,o29x9848,o29x8332,o29x10311])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0042 : Tree := (.leaf [o29x8491, o29x8424, o29x8618,
    o29x10024, o29x10065, o29x8551, o29x8638, o29x8497,
   o29x8566, o29x10017, o29x8732])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0043 : Tree := (.leaf [o29x8491, o29x9866, o29x8424,
    o29x10049, o29x8332, o29x9969, o29x10065, o29x8551,
   o29x8497, o29x10017])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0044 : Tree := (.split [o29x10003, o29x10308, o29x8477,
    o29x10053, o29x8506, o29x10018, o29x10021, o29x8556,
   o29x10220, o29x10054, o29x10309, o29x10310, o29x8529, o29x10063, o29x10012, o29x8801,
   o29x8431, o29x10071, o29x10304, o29x10252, o29x10028, o29x10315, o29x9971, o29x10088,
   o29x10083, o29x10241, o29x10307, o29x10084, o29x8536, o29x10109, o29x10316] q29x11f3_part_0040
    q29x11f3_part_0041 q29x11f3_part_0042 q29x11f3_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0045 : Tree := (.leaf [o29x8297, o29x10237, o29x9962,
    o29x10250, o29x10252, o29x8864, o29x10256, o29x10114])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0046 : Tree := (.leaf
    [o29x10053,o29x10018,o29x10220,o29x10250,o29x10304,o29x10252,o29x10256,o29x10084])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0047 : Tree := (.leaf
    [o29x8491,o29x10018,o29x10252,o29x8408,o29x10084,o29x8497])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0048 : Tree := (.leaf
    [o29x8297,o29x10053,o29x9898,o29x9962,o29x8577,o29x8408,o29x10114,o29x8536,o29x8497])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0049 : Tree := (.split [o29x8460, o29x10003, o29x9866,
    o29x10021, o29x8556, o29x10049, o29x8528, o29x10054,
   o29x10309, o29x8332, o29x10012, o29x9969, o29x10115, o29x8801, o29x8773, o29x10065, o29x8405,
   o29x10127, o29x10118, o29x10305, o29x10088, o29x10083, o29x10241, o29x10307, o29x10263]
    q29x11f3_part_0045 q29x11f3_part_0046 q29x11f3_part_0047 q29x11f3_part_0048)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0050 : Tree := (.split [o29x8554, o29x8581, o29x10291,
    o29x10147, o29x10292,
   o29x8380, o29x10110, o29x10236, o29x8314, o29x10146, o29x8362, o29x8558, o29x10111, o29x8353,
   o29x10099, o29x8531, o29x8553, o29x8532, o29x8762, o29x10113, o29x10293, o29x10238, o29x8580,
   o29x8824, o29x10294, o29x8913, o29x8791, o29x10254, o29x8578, o29x8812, o29x10295, o29x10080,
   o29x10296, o29x10297, o29x10100, o29x10298, o29x8793, o29x10299, o29x8731, o29x10300,
   o29x10301, o29x10257, o29x8583, o29x10270, o29x10271, o29x8795, o29x8768, o29x8548, o29x8867,
   o29x8796, o29x8632, o29x10302, o29x10303, o29x10265, o29x9975] q29x11f3_part_0034
    q29x11f3_part_0039 q29x11f3_part_0044 q29x11f3_part_0049)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0051 : Tree := (.leaf [o29x10146, o29x8350, o29x8906,
    o29x8310, o29x10265])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0052 : Tree := (.leaf
    [o29x8477,o29x8350,o29x8906,o29x8815,o29x10265])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0053 : Tree := (.leaf [o29x8477,o29x8906,o29x8566])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0054 : Tree := (.leaf [o29x8477,o29x10265])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0055 : Tree := (.split [o29x8381, o29x9847, o29x9808,
    o29x9848, o29x8318, o29x8810,
   o29x8329, o29x8749, o29x10237, o29x8529, o29x10250, o29x8369, o29x10080, o29x10317]
    q29x11f3_part_0051 q29x11f3_part_0052 q29x11f3_part_0053 q29x11f3_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0056 : Tree := (.leaf [o29x10325, o29x10080])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0057 : Tree := (.leaf [o29x8331,o29x10325])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0058 : Tree := (.leaf [o29x8477,o29x10080])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0059 : Tree := (.leaf [o29x8477,o29x10080])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0060 : Tree := (.split [o29x8381, o29x8302, o29x8315,
    o29x9848, o29x8318, o29x9850, o29x8810, o29x8721,
   o29x8329, o29x10324, o29x8749, o29x10237, o29x10250, o29x8369, o29x10317, o29x8906, o29x8815,
   o29x8310, o29x8566] q29x11f3_part_0056 q29x11f3_part_0057 q29x11f3_part_0058 q29x11f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0061 : Tree := (.leaf [o29x8381])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0062 : Tree := (.leaf [o29x8381])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0063 : Tree := (.leaf [o29x8424,o29x8818])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0064 : Tree := (.leaf [o29x8381])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0065 : Tree := (.split [o29x9847, o29x8315, o29x9990,
    o29x8477, o29x9848, o29x8318, o29x10053, o29x8503,
   o29x8810, o29x8749, o29x8528, o29x10237, o29x8529, o29x10010, o29x10080, o29x8572, o29x10223,
   o29x8885, o29x8566, o29x8623, o29x9975] q29x11f3_part_0061 q29x11f3_part_0062 q29x11f3_part_0063
    q29x11f3_part_0064)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0066 : Tree := (.leaf [o29x8381, o29x9847, o29x9808,
    o29x9848, o29x8424, o29x8810, o29x8332, o29x10223, o29x8548,
   o29x10265])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0067 : Tree := (.leaf [o29x8381, o29x9847, o29x8315,
    o29x9848, o29x8424, o29x8810, o29x8749, o29x10237,
   o29x10223, o29x8885])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0068 : Tree := (.leaf [o29x10003, o29x8478, o29x8574,
    o29x8424, o29x8503, o29x8810, o29x10063, o29x9911,
   o29x8708, o29x10017, o29x9974])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0069 : Tree := (.leaf [o29x10003, o29x8574, o29x8424,
    o29x10236, o29x10063, o29x8431, o29x8532, o29x8548,
   o29x10017, o29x10316, o29x8732, o29x9974])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0070 : Tree := (.split [o29x8477, o29x8554, o29x10053,
    o29x8380, o29x8576, o29x10054, o29x10111, o29x8529,
   o29x10004, o29x10006, o29x8616, o29x10091, o29x8580, o29x8748, o29x8824, o29x8812, o29x10080,
   o29x10028, o29x8551, o29x10088, o29x10257, o29x8566, o29x8632, o29x8623, o29x9975]
    q29x11f3_part_0066 q29x11f3_part_0067 q29x11f3_part_0068 q29x11f3_part_0069)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0071 : Tree := (.split [o29x10308, o29x8555, o29x8506,
    o29x10018, o29x10021, o29x8556, o29x10291, o29x10318,
   o29x10147, o29x10292, o29x8557, o29x8314, o29x9991, o29x8362, o29x10220, o29x10309, o29x10310,
   o29x8618, o29x10012, o29x8494, o29x8353, o29x9942, o29x8801, o29x10024, o29x10071, o29x10280,
   o29x8542, o29x8730, o29x9855, o29x8779, o29x8806, o29x10200, o29x10304, o29x10252, o29x8360,
   o29x8913, o29x8624, o29x10305, o29x10254, o29x10092, o29x10295, o29x10315, o29x10297,
   o29x10319, o29x10008, o29x10298, o29x10313, o29x10320, o29x8731, o29x8914, o29x10301,
   o29x10321, o29x10314, o29x10083, o29x8917, o29x10084, o29x8536, o29x8583, o29x8908, o29x8391,
   o29x10270, o29x10322, o29x10271, o29x10094, o29x8768, o29x10109, o29x8598, o29x10323,
   o29x10302, o29x8800] q29x11f3_part_0055 q29x11f3_part_0060 q29x11f3_part_0065 q29x11f3_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0072 : Tree := (.leaf [o29x8380, o29x10110, o29x10236,
   o29x8618, o29x8532, o29x8580, o29x8548])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0073 : Tree := (.leaf
    [o29x8498,o29x8503,o29x8810,o29x8618,o29x8616,o29x8708,o29x10094])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0074 : Tree := (.leaf
    [o29x8498,o29x8503,o29x8586,o29x8715,o29x9952,o29x8708,o29x10094,o29x8548])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0075 : Tree := (.leaf
    [o29x8380,o29x10110,o29x10236,o29x10057,o29x8532,o29x8580,o29x8638,o29x8797,o29x8548])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0076 : Tree := (.split [o29x8574, o29x8581, o29x10291,
    o29x10147, o29x10292,
   o29x10220, o29x10111, o29x10063, o29x8431, o29x10065, o29x10304, o29x8812, o29x10315,
   o29x10100, o29x8572, o29x8768, o29x10095, o29x10316] q29x11f3_part_0072 q29x11f3_part_0073
    q29x11f3_part_0074 q29x11f3_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0077 : Tree := (.leaf [o29x10063, o29x8812, o29x8885])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0078 : Tree := (.leaf
    [o29x8749,o29x8353,o29x8695,o29x8475,o29x9952,o29x10223,o29x8885])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0079 : Tree := (.leaf
    [o29x10063,o29x8695,o29x10073,o29x9952,o29x8885])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0080 : Tree := (.leaf
    [o29x10063,o29x10065,o29x8812,o29x9952])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0081 : Tree := (.split [o29x8498, o29x8478, o29x8574,
    o29x8503, o29x10291, o29x8810, o29x10220, o29x8806,
   o29x8715, o29x10304, o29x8616, o29x10092, o29x8572, o29x8708, o29x10094, o29x8768, o29x10095]
    q29x11f3_part_0077 q29x11f3_part_0078 q29x11f3_part_0079 q29x11f3_part_0080)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0082 : Tree := (.leaf [o29x10291,
   o29x8616, o29x8812, o29x8695, o29x10094])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0083 : Tree := (.leaf
    [o29x10291,o29x8810,o29x8806,o29x8616,o29x8695,o29x10094,o29x8885])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0084 : Tree := (.leaf [o29x8616,o29x8695,o29x10094])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0085 : Tree := (.leaf
    [o29x8577,o29x8695,o29x10094,o29x8548])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0086 : Tree := (.split [o29x8498, o29x8478, o29x8574,
    o29x8503, o29x8586, o29x10063, o29x10065, o29x8715,
   o29x10304, o29x8519, o29x10092, o29x10073, o29x9952, o29x8708, o29x10095] q29x11f3_part_0082
    q29x11f3_part_0083 q29x11f3_part_0084 q29x11f3_part_0085)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0087 : Tree := (.leaf [o29x10291, o29x10147, o29x10292,
   o29x10110, o29x10236, o29x10111, o29x8532, o29x10293, o29x8580, o29x9883, o29x10315, o29x8638,
   o29x8708])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0088 : Tree := (.leaf
    [o29x8498,o29x8574,o29x10291,o29x8715,o29x10304,o29x8519,o29x8708])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0089 : Tree := (.leaf
    [o29x8498,o29x8478,o29x8574,o29x9965,o29x8715,o29x8519,o29x8413,o29x8708])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0090 : Tree := (.leaf [o29x8478, o29x9965, o29x9898,
    o29x10292, o29x10110, o29x10111, o29x8482, o29x10056,
   o29x8519, o29x8580, o29x9883, o29x8413, o29x8638, o29x8708])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0091 : Tree := (.split [o29x8581, o29x8819, o29x8586,
    o29x8577, o29x10063, o29x8431, o29x10057, o29x8403,
   o29x10065, o29x10100, o29x8572, o29x9952, o29x8548] q29x11f3_part_0087 q29x11f3_part_0088
    q29x11f3_part_0089 q29x11f3_part_0090)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0092 : Tree := (.split [o29x8491, o29x10003, o29x8554,
    o29x8424, o29x10053, o29x8555, o29x8506, o29x10018,
   o29x10021, o29x8556, o29x8557, o29x9991, o29x8362, o29x10054, o29x10309, o29x8529, o29x10012,
   o29x9942, o29x8801, o29x10004, o29x10024, o29x10071, o29x8531, o29x10006, o29x10091, o29x9911,
   o29x8748, o29x8824, o29x8578, o29x10080, o29x10326, o29x10028, o29x10297, o29x8551, o29x10008,
   o29x8523, o29x10088, o29x10083, o29x8917, o29x10084, o29x8536, o29x8497, o29x10109, o29x8566,
   o29x10017, o29x8598, o29x8732] q29x11f3_part_0076 q29x11f3_part_0081 q29x11f3_part_0086
    q29x11f3_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0093 : Tree := (.leaf [o29x8460,
   o29x8297, o29x10024, o29x10293, o29x10084, o29x10263])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0094 : Tree := (.leaf
    [o29x8424,o29x10292,o29x10071,o29x10293,o29x10296,o29x8551,o29x10084,o29x10017,o29x8732])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0095 : Tree := (.leaf [o29x8424, o29x10292, o29x10024,
    o29x10071, o29x10293, o29x10296, o29x8551, o29x10084,
   o29x10017, o29x8732])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0096 : Tree := (.leaf
    [o29x8460,o29x8297,o29x8424,o29x10024,o29x8732])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0097 : Tree := (.split [o29x9866, o29x8540, o29x9898,
    o29x10049, o29x10291, o29x10147, o29x8380, o29x8362, o29x9962,
   o29x8772, o29x9969, o29x10249, o29x8408, o29x10297, o29x8768, o29x8803] q29x11f3_part_0093
    q29x11f3_part_0094 q29x11f3_part_0095 q29x11f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0098 : Tree := (.leaf [o29x9866, o29x10220, o29x10315])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0099 : Tree := (.leaf
    [o29x10220,o29x10310,o29x8618,o29x10024,o29x10304,o29x10315])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0100 : Tree := (.leaf
    [o29x10220,o29x10024,o29x10057,o29x9911,o29x10058,o29x10315,o29x10008])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0101 : Tree := (.leaf
    [o29x9866,o29x8540,o29x9898,o29x10024,o29x10056,o29x10058])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0102 : Tree := (.split [o29x8424, o29x10291, o29x10147,
    o29x10292, o29x8380, o29x8362, o29x8801, o29x10071,
   o29x10293, o29x10075, o29x10296, o29x10297, o29x8551, o29x10084, o29x8768, o29x8566,
   o29x10017, o29x8732] q29x11f3_part_0098 q29x11f3_part_0099 q29x11f3_part_0100 q29x11f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0103 : Tree := (.leaf [o29x8462, o29x10147, o29x10292,
    o29x8380, o29x10297, o29x8413, o29x8796])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0104 : Tree := (.leaf
    [o29x10147,o29x10292,o29x8380,o29x9911,o29x10297,o29x10008,o29x8796])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0105 : Tree := (.leaf
    [o29x8478,o29x10292,o29x8482,o29x9911,o29x10297,o29x10008,o29x8413,o29x8917])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0106 : Tree := (.leaf
    [o29x8478,o29x10147,o29x8380,o29x9962,o29x9911,o29x8413,o29x8475])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0107 : Tree := (.split [o29x8424, o29x9965, o29x9898,
    o29x8362, o29x10024, o29x10056, o29x10057, o29x10071,
   o29x9910, o29x10075, o29x10058, o29x9883, o29x8551, o29x10084, o29x8538, o29x8566, o29x10017,
   o29x8732] q29x11f3_part_0103 q29x11f3_part_0104 q29x11f3_part_0105 q29x11f3_part_0106)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0108 : Tree := (.leaf [o29x8460, o29x8478, o29x9986,
    o29x8362])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0109 : Tree := (.leaf
    [o29x8362,o29x10071,o29x9883,o29x8538])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0110 : Tree := (.leaf
    [o29x8478,o29x8297,o29x9967,o29x9986,o29x8362,o29x10071,o29x9883])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0111 : Tree := (.leaf
    [o29x8297,o29x9966,o29x9967,o29x10049,o29x9986,o29x9901,o29x10071,o29x9883,o29x8538])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0112 : Tree := (.split [o29x9866, o29x8326, o29x8424,
    o29x8540, o29x9898, o29x8462, o29x10147, o29x8380,
   o29x9962, o29x9969, o29x10024, o29x10056, o29x8402, o29x8408, o29x8551, o29x8413, o29x10017,
   o29x8796, o29x8732] q29x11f3_part_0108 q29x11f3_part_0109 q29x11f3_part_0110 q29x11f3_part_0111)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0113 : Tree := (.split [o29x8491, o29x10003, o29x8554,
    o29x10053, o29x8506, o29x10018, o29x10021, o29x8556,
   o29x8581, o29x8399, o29x10110, o29x10236, o29x10054, o29x10309, o29x10111, o29x8577, o29x8529,
   o29x10063, o29x10012, o29x9942, o29x10099, o29x10004, o29x9992, o29x8431, o29x8531, o29x8403,
   o29x10006, o29x8532, o29x10113, o29x10065, o29x8580, o29x8748, o29x8824, o29x8578, o29x10080,
   o29x10326, o29x9971, o29x10100, o29x8628, o29x10088, o29x10083, o29x8638, o29x8797, o29x8629,
   o29x8536, o29x8496, o29x8795, o29x8497, o29x8548, o29x10109, o29x8867, o29x8822]
    q29x11f3_part_0097 q29x11f3_part_0102 q29x11f3_part_0107 q29x11f3_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0114 : Tree := (.split [o29x10011, o29x8368, o29x9984,
    o29x10068, o29x10090, o29x10069, o29x10076, o29x9985,
   o29x10246, o29x10077, o29x10282, o29x8622, o29x8481, o29x8559, o29x10079, o29x8560, o29x8495,
   o29x8781, o29x10251, o29x10283, o29x8782, o29x8465, o29x10093, o29x10284, o29x8486, o29x10072,
   o29x8776, o29x10285, o29x10286, o29x8783, o29x8784, o29x10081, o29x8549, o29x10112, o29x10007,
   o29x10082, o29x8627, o29x10060, o29x9998, o29x8786, o29x8562, o29x8535, o29x8563, o29x10101,
   o29x10262, o29x10086, o29x10087, o29x8579, o29x10287, o29x10288, o29x8788, o29x10289,
   o29x10290, o29x8635, o29x8646] q29x11f3_part_0050 q29x11f3_part_0071 q29x11f3_part_0092
    q29x11f3_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0115 : Tree := (.leaf [o29x8328, o29x8350, o29x10228,
   o29x10243, o29x8632])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0116 : Tree := (.leaf
    [o29x8328,o29x8350,o29x8558,o29x8274,o29x10243,o29x8632])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0117 : Tree := (.leaf
    [o29x8540,o29x10069,o29x8430,o29x10243,o29x8632,o29x8657])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0118 : Tree := (.leaf
    [o29x8323,o29x8540,o29x9966,o29x8328,o29x8430,o29x10013])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0119 : Tree := (.split [o29x8637,
   o29x9772, o29x8326, o29x9796, o29x8294, o29x8362, o29x9782, o29x8386, o29x8739, o29x9789,
   o29x10239, o29x10267, o29x8327, o29x8769, o29x8841] q29x11f3_part_0115 q29x11f3_part_0116
    q29x11f3_part_0117 q29x11f3_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0120 : Tree := (.leaf [o29x8637, o29x8326,
   o29x8350, o29x8386, o29x8274, o29x10259, o29x8841])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0121 : Tree := (.leaf
    [o29x10068,o29x8350,o29x8486,o29x10151,o29x10259,o29x8657])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0122 : Tree := (.leaf
    [o29x10068,o29x8430,o29x9988,o29x8486,o29x10118,o29x10151,o29x10259])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0123 : Tree := (.leaf
    [o29x8637,o29x8258,o29x8326,o29x8540,o29x10126,o29x8430,o29x8657])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0124 : Tree := (.split [o29x9772, o29x9796, o29x8294,
    o29x8362, o29x9782, o29x8558, o29x8846, o29x9789,
   o29x10239, o29x10267, o29x10281, o29x10243, o29x8769, o29x8632] q29x11f3_part_0120
    q29x11f3_part_0121 q29x11f3_part_0122 q29x11f3_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0125 : Tree := (.leaf [o29x8637, o29x9772, o29x9782,
    o29x8846, o29x10267, o29x8769])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0126 : Tree := (.leaf
    [o29x9984,o29x10068,o29x8294,o29x8577,o29x10267])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0127 : Tree := (.leaf
    [o29x9984,o29x10068,o29x10069,o29x8577,o29x8689,o29x8563])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0128 : Tree := (.leaf
    [o29x9772,o29x9984,o29x10069,o29x8689,o29x10267])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0129 : Tree := (.split [o29x10011, o29x8258, o29x8326,
    o29x8540, o29x9968, o29x10126, o29x8362, o29x8829,
   o29x10115, o29x8430, o29x8739, o29x10013, o29x10239, o29x10118, o29x10151, o29x10271,
   o29x8497, o29x8632] q29x11f3_part_0125 q29x11f3_part_0126 q29x11f3_part_0127 q29x11f3_part_0128)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0130 : Tree := (.leaf [o29x8328,
   o29x10009, o29x10239, o29x8327])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0131 : Tree := (.leaf [o29x9968,o29x8362,o29x10239])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0132 : Tree := (.leaf
    [o29x9898,o29x10126,o29x10024,o29x8487,o29x10239])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0133 : Tree := (.leaf
    [o29x9898,o29x8328,o29x10024,o29x10009])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0134 : Tree := (.split [o29x8637, o29x8323, o29x9772,
    o29x8258, o29x8326, o29x8540, o29x9966, o29x9782,
   o29x8430, o29x8739, o29x10013, o29x8846, o29x10267, o29x10271, o29x8657] q29x11f3_part_0130
    q29x11f3_part_0131 q29x11f3_part_0132 q29x11f3_part_0133)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0135 : Tree := (.split [o29x10003, o29x9866, o29x8297,
    o29x8259, o29x10076, o29x8526,
   o29x10246, o29x8261, o29x9986, o29x9837, o29x8493, o29x8749, o29x8508, o29x8316, o29x10237,
   o29x8427, o29x10099, o29x10141, o29x8760, o29x9838, o29x10327, o29x10064, o29x10248, o29x8761,
   o29x10006, o29x8781, o29x8295, o29x8763, o29x9945, o29x10153, o29x10065, o29x8751, o29x8636,
   o29x8580, o29x9813, o29x10273, o29x8356, o29x9920, o29x10256, o29x8687, o29x8439, o29x10114,
   o29x8488, o29x8629, o29x8639, o29x8320, o29x10144, o29x9793, o29x8741, o29x10275, o29x8375,
   o29x8630, o29x8866, o29x8344, o29x10277, o29x8756, o29x10263, o29x8656] q29x11f3_part_0119
    q29x11f3_part_0124 q29x11f3_part_0129 q29x11f3_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0136 : Tree := (.leaf [o29x9968, o29x9837, o29x8294,
    o29x9789,
   o29x10267, o29x8741, o29x8252])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0137 : Tree := (.leaf
    [o29x10069,o29x8894,o29x10079,o29x8846,o29x9789,o29x10267,o29x8741])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0138 : Tree := (.leaf
    [o29x10069,o29x9968,o29x10079,o29x10115,o29x8741,o29x10329])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0139 : Tree := (.leaf
    [o29x9968,o29x9837,o29x8294,o29x10115,o29x8430,o29x9789,o29x10267,o29x8741])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0140 : Tree := (.split [o29x10003,
   o29x8261, o29x9986, o29x8314, o29x8508, o29x8558, o29x9852, o29x8353, o29x8295, o29x10065,
   o29x10252, o29x8636, o29x10273, o29x10239, o29x10285, o29x10114, o29x10259, o29x9793,
   o29x8375, o29x10281, o29x8657, o29x8420] q29x11f3_part_0136 q29x11f3_part_0137 q29x11f3_part_0138
    q29x11f3_part_0139)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0141 : Tree := (.leaf [o29x8894, o29x10248, o29x10065,
    o29x8636, o29x10273,
   o29x8375, o29x8420])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0142 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0143 : Tree := (.leaf
    [o29x10003,o29x10021,o29x8481,o29x10115,o29x10065,o29x10293,o29x8636,o29x10305,o29x10114])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0144 : Tree := (.leaf [o29x10003, o29x8894, o29x8481,
    o29x10115, o29x10065, o29x8636, o29x10273, o29x10114,
   o29x8741, o29x8375, o29x8420])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0145 : Tree := (.split [o29x10069, o29x8261, o29x9986,
    o29x8314, o29x10079, o29x8353, o29x10250, o29x8295,
   o29x10330, o29x10252, o29x10239, o29x10285, o29x8383, o29x8563, o29x10259, o29x10329,
   o29x10281, o29x8766, o29x8825] q29x11f3_part_0141 q29x11f3_part_0142 q29x11f3_part_0143
    q29x11f3_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0146 : Tree := (.leaf [o29x8261, o29x9968, o29x9986,
    o29x8314, o29x8353, o29x10252, o29x8636, o29x10273, o29x10239,
   o29x8741])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0147 : Tree := (.leaf [o29x9986, o29x10282, o29x8314,
    o29x10054, o29x8353, o29x10293, o29x10252, o29x8636,
   o29x10239, o29x10305, o29x8629])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0148 : Tree := (.leaf [o29x8540, o29x9898, o29x10282,
    o29x8314, o29x10054, o29x8577, o29x10293, o29x8636,
   o29x10305, o29x8741, o29x8497])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0149 : Tree := (.leaf [o29x8326, o29x8540, o29x9898,
    o29x8261, o29x9986, o29x8577, o29x10024, o29x10293,
   o29x10273, o29x10305, o29x8497])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0150 : Tree := (.split [o29x10003, o29x10069, o29x10021,
    o29x8481, o29x9962, o29x10079, o29x10115, o29x10065,
   o29x8405, o29x8408, o29x10072, o29x10285, o29x10114, o29x8563, o29x10329, o29x8420]
    q29x11f3_part_0146 q29x11f3_part_0147 q29x11f3_part_0148 q29x11f3_part_0149)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0151 : Tree := (.leaf [o29x8326, o29x9837, o29x8353,
    o29x10239, o29x10331,
   o29x9793, o29x8375, o29x8866, o29x8497, o29x10277])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0152 : Tree := (.leaf [o29x8314, o29x10079, o29x8353,
    o29x8295, o29x10252, o29x10239, o29x10259, o29x9793,
   o29x10329, o29x8375])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0153 : Tree := (.leaf
    [o29x8326,o29x8481,o29x8577,o29x10079,o29x10331,o29x8563,o29x10329,o29x8497])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0154 : Tree := (.leaf [o29x8326, o29x9837, o29x8577,
    o29x10239, o29x8689, o29x10331, o29x8563, o29x9793,
   o29x8375, o29x8866, o29x8497, o29x10277])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0155 : Tree := (.split [o29x10003, o29x8540, o29x10069,
    o29x8462, o29x8261, o29x9968, o29x9986, o29x8508,
   o29x9962, o29x10115, o29x10065, o29x8408, o29x8636, o29x10273, o29x10118, o29x9920, o29x10114,
   o29x8741, o29x8420, o29x8359] q29x11f3_part_0151 q29x11f3_part_0152 q29x11f3_part_0153
    q29x11f3_part_0154)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0156 : Tree := (.split [o29x10011, o29x9984, o29x9866,
    o29x8297, o29x10068, o29x10076, o29x10052, o29x9985,
   o29x10246, o29x8493, o29x8749, o29x8362, o29x8316, o29x10237, o29x8559, o29x10099, o29x10064,
   o29x8761, o29x8762, o29x8790, o29x10129, o29x8486, o29x8580, o29x8864, o29x10254, o29x10083,
   o29x10256, o29x10151, o29x8639, o29x10144, o29x8395, o29x10271, o29x10328, o29x10261,
   o29x8565, o29x10086, o29x8796, o29x10263, o29x8632, o29x10265, o29x8646] q29x11f3_part_0140
    q29x11f3_part_0145 q29x11f3_part_0150 q29x11f3_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0157 : Tree := (.leaf [o29x9837, o29x8362, o29x8689,
    o29x9920, o29x9793,
   o29x10277])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0158 : Tree := (.leaf
    [o29x8481,o29x8362,o29x8405,o29x10072,o29x10305,o29x10329])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0159 : Tree := (.leaf
    [o29x9869,o29x8481,o29x10054,o29x10283,o29x8405,o29x10072,o29x8828])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0160 : Tree := (.leaf
    [o29x8444,o29x9837,o29x8481,o29x8487,o29x9793])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0161 : Tree := (.split [o29x10076, o29x8261, o29x9986,
   o29x8749, o29x10237, o29x8559, o29x8587, o29x8762, o29x10273, o29x8864, o29x10331, o29x10144,
   o29x10086, o29x10263, o29x8359] q29x11f3_part_0157 q29x11f3_part_0158 q29x11f3_part_0159
    q29x11f3_part_0160)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0162 : Tree := (.leaf [o29x9986, o29x8749, o29x10237,
    o29x10293, o29x10273, o29x8864, o29x10331, o29x10144])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0163 : Tree := (.leaf [o29x8491,o29x10237,o29x10293])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0164 : Tree := (.leaf [o29x8491,o29x9986,o29x8732])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0165 : Tree := (.leaf
    [o29x8491,o29x9986,o29x10237,o29x10273])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0166 : Tree := (.split [o29x10076, o29x10282, o29x8481,
    o29x8362, o29x10054, o29x8559, o29x10079, o29x8762,
   o29x10283, o29x8405, o29x9879, o29x10072, o29x10127, o29x10305, o29x10086, o29x10263]
    q29x11f3_part_0162 q29x11f3_part_0163 q29x11f3_part_0164 q29x11f3_part_0165)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0167 : Tree := (.leaf [o29x8587])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0168 : Tree := (.leaf [o29x8424])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0169 : Tree := (.leaf [o29x8424])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0170 : Tree := (.leaf [o29x8424])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0171 : Tree := (.split [o29x8491, o29x8444, o29x8478,
    o29x9966, o29x9967, o29x9986, o29x8481, o29x8559,
   o29x9879, o29x10072] q29x11f3_part_0167 q29x11f3_part_0168 q29x11f3_part_0169 q29x11f3_part_0170)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0172 : Tree := (.leaf [o29x8261, o29x9804, o29x8559,
   o29x8762, o29x8487, o29x8864])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0173 : Tree := (.leaf [o29x8491,o29x8559,o29x10072])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0174 : Tree := (.leaf [o29x8491,o29x8928,o29x10072])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0175 : Tree := (.leaf [o29x8491,o29x10072])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0176 : Tree := (.split [o29x8444, o29x8478, o29x10076,
    o29x9966, o29x9967, o29x9986, o29x8481, o29x8587,
   o29x10025, o29x9879, o29x8828, o29x10144, o29x8359] q29x11f3_part_0172 q29x11f3_part_0173
    q29x11f3_part_0174 q29x11f3_part_0175)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0177 : Tree := (.split [o29x10003, o29x10011, o29x9984,
    o29x9866, o29x8297, o29x8554, o29x10068, o29x8326,
   o29x8540, o29x9898, o29x10069, o29x8506, o29x9985, o29x8462, o29x10246, o29x8493, o29x9962,
   o29x8577, o29x10012, o29x10115, o29x10099, o29x10024, o29x10064, o29x10065, o29x10074,
   o29x10013, o29x8408, o29x8580, o29x10118, o29x10083, o29x10114, o29x10151, o29x8563,
   o29x10271, o29x8497, o29x8632, o29x8657, o29x8420] q29x11f3_part_0161 q29x11f3_part_0166
    q29x11f3_part_0171 q29x11f3_part_0176)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0178 : Tree := (.leaf [o29x9943, o29x8295])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0179 : Tree := (.leaf [o29x8295,o29x8580])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0180 : Tree := (.leaf
    [o29x9984,o29x9943,o29x8864,o29x10151])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0181 : Tree := (.leaf [o29x9943,o29x8295])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0182 : Tree := (.split [o29x8637, o29x9772, o29x8398,
    o29x9837, o29x9782, o29x10025, o29x8487, o29x10009, o29x10277,
   o29x10263] q29x11f3_part_0178 q29x11f3_part_0179 q29x11f3_part_0180 q29x11f3_part_0181)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0183 : Tree := (.leaf [o29x9772])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0185 : Tree := (.leaf [o29x8444])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0186 : Tree := (.leaf [o29x8444])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0187 : Tree := (.split [o29x9984, o29x10246, o29x9837,
    o29x10126, o29x8559, o29x8580, o29x8864, o29x10083,
   o29x10151, o29x10263] q29x11f3_part_0183 q29x11f3_part_0184 q29x11f3_part_0185
    q29x11f3_part_0186)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0188 : Tree := (.leaf [o29x8398, o29x9943, o29x10153])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0189 : Tree := (.leaf [o29x10246,o29x8580])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0190 : Tree := (.leaf
    [o29x10246,o29x8481,o29x9943,o29x8828])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0191 : Tree := (.leaf [o29x8423,o29x9943,o29x10153])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0192 : Tree := (.split [o29x8444, o29x9984, o29x9837,
    o29x10126, o29x8590, o29x10132, o29x10108, o29x10151] q29x11f3_part_0188 q29x11f3_part_0189
    q29x11f3_part_0190 q29x11f3_part_0191)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0193 : Tree := (.leaf [o29x9895])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0195 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0196 : Tree := (.leaf [o29x9895])
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0197 : Tree := (.split [o29x8637, o29x8444, o29x9984,
    o29x8398, o29x9837, o29x10126, o29x9943, o29x8590,
   o29x10151] q29x11f3_part_0193 q29x11f3_part_0194 q29x11f3_part_0195 q29x11f3_part_0196)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0198 : Tree := (.split [o29x10003, o29x8323, o29x9866,
    o29x8297, o29x8258, o29x8326, o29x8540, o29x9898,
   o29x10069, o29x10076, o29x9966, o29x10052, o29x8526, o29x8462, o29x8261, o29x9986, o29x8493,
   o29x10237, o29x9962, o29x9961, o29x8577, o29x10115, o29x10099, o29x8430, o29x8760, o29x8431,
   o29x10024, o29x9838, o29x8738, o29x10064, o29x8520, o29x8403, o29x8739, o29x10065, o29x10013,
   o29x8689, o29x10118, o29x9920, o29x10114, o29x8488, o29x8639, o29x8563, o29x10144, o29x9793,
   o29x10271, o29x8505, o29x8630, o29x8866, o29x8497, o29x8656, o29x8420, o29x8359]
    q29x11f3_part_0182 q29x11f3_part_0187 q29x11f3_part_0192 q29x11f3_part_0197)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0199 : Tree := (.split [o29x8460, o29x10090, o29x10049,
    o29x8380, o29x8658, o29x10110, o29x10236, o29x10146,
   o29x8528, o29x8772, o29x9969, o29x8560, o29x8773, o29x10249, o29x8532, o29x10251, o29x9994,
   o29x8354, o29x8525, o29x10113, o29x10093, o29x9979, o29x10238, o29x10091, o29x8521, o29x8474,
   o29x8613, o29x10150, o29x8776, o29x10253, o29x8436, o29x10266, o29x10240, o29x8774, o29x10088,
   o29x8638, o29x10241, o29x10257, o29x10268, o29x8583, o29x10260, o29x10085, o29x10270,
   o29x8449, o29x9887, o29x9888, o29x8768, o29x8548, o29x8867, o29x10272, o29x8645, o29x10264,
   o29x10152, o29x8661] q29x11f3_part_0135 q29x11f3_part_0156 q29x11f3_part_0177 q29x11f3_part_0198)
/-- Generated certificate helper. -/
noncomputable def q29x11f3_part_0200 : Tree := (.split [] q29x11f3_part_0028
    q29x11f3_part_0029 q29x11f3_part_0114 q29x11f3_part_0199)

/-- Generated certificate tree. -/
noncomputable def q29x11f3 : Tree := q29x11f3_part_0200
theorem okq29x11f3 : (covered 29 dirs29 (5, 3, 3) (0, -1, 0) (1, 0, 1) q29x11f3 |||
  (sunMask% [
      "805a02014a02z31/420200002404000080880800004z83/405z22/az10/200042z32/8z41/1z28",
      "7/40008z25/1404z22/8z46/148z41/90000002z900/a0201z14/280904000000101aa80000002",
      "355z16/404z12/510410000080004002000000402802z32/20041200000002c02z33/802000130",
      "800000004000000000200048z29/24z55/2000000000101008z33/9080c00000001018z11/804z",
      "17/18z16/8z42/1000900000000022z43/808z47/2aac11000001578aa000000a0040000040800",
      "00344400008000880041z20/2z140/8881400000051428000002285000000502z12/4280000100",
      "00000001z26/4400008z11/150420800000800400000041082000002004z19/2z54/24z28/2z77",
      "/5000320000021204400000240c8z18/8z44/3a90804z11/1a92006a4201521008000024801000",
      "008402z10/100000000100002z158/2012z28/9z26/1z36/28404z18/210100000012420000000",
      "8z11/2z52/4002z20/40c8000000az16/864z17/12040002z54/8z65/1004z18/8z48/az20/2z1",
      "2/4z45/206cz24/16z18/106004z55/4z27/68z17/1408z57/88000000001002z16/8z54/80024",
      "0000088z27/8z13/8z79/2264z23/112z11/4800000102z57/240800000008980004z10/26z11/",
      "18000001z169/10004z25/2z24/4z46/10000002z136/28z20/8z86/5z20/1z34/4z23/1z27/8a",
      "z11/280000000200000040001z24/2248z38/348z12/1001a00005008z28/401z27/418z34/1z1",
      "0/64z429/40001000001z999/800a210000000001442z59/2z135/442z79/8400000001z121/10",
      "000008000001z233/19z55/8021000001z129/800161z10/2c2z61/184004204z659/20001z15/",
      "102818081z22/50bz28/12000803z13/1z57/4z164/100108210019cz28/48c00000000118z33/",
      "1180000006070000cz10/400033z11/108z70/4c0c0001z54/10004z32/2z130/100008z46/40c",
      "z34/1801z11/84z56/10000000106z28/6z10/1z121/8z96/1z47/2002z73/4z212/80204z41/4",
      "z38/8z14/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
