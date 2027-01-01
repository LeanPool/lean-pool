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


/-- Subdivision tree `q29x11f1` for the tripleq29x11face1 case. -/
noncomputable def q29x11f1_part_0000 : Tree := (.leaf [o29x9938, o29x8450, o29x9801,
    o29x8669, o29x9939, o29x8358])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0001 : Tree := (.leaf [o29x9938,o29x8450,o29x9940,o29x9941])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0002 : Tree := (.leaf [o29x9938,o29x9939,o29x8358,o29x9941])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0003 : Tree := (.leaf [o29x8450,o29x9939,o29x9940,o29x8358])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0004 : Tree := (.split [o29x9836, o29x9931, o29x9740,
    o29x8444, o29x8227, o29x9805, o29x8446, o29x8504, o29x9932, o29x9933, o29x8642, o29x8385,
    o29x8511, o29x9934, o29x9935, o29x9936, o29x8248, o29x9814, o29x9937, o29x9761, o29x8675]
    q29x11f1_part_0000 q29x11f1_part_0001 q29x11f1_part_0002 q29x11f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0005 : Tree := (.leaf [o29x9836, o29x9740, o29x8227,
    o29x9805,
   o29x8446, o29x9932, o29x8642, o29x9940, o29x9941])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0007 : Tree := (.leaf [o29x8227, o29x9954, o29x9805,
    o29x9932, o29x8454, o29x9955, o29x9761, o29x9941,
   o29x9956, o29x9768])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0008 : Tree := (.leaf [o29x9740, o29x8508, o29x8446,
    o29x8642, o29x9835, o29x9957, o29x9940, o29x8488,
   o29x9765, o29x8841])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0009 : Tree := (.split [o29x9931, o29x8444, o29x9938,
    o29x8450, o29x8529, o29x9942, o29x9943, o29x8619,
   o29x8504, o29x8763, o29x9933, o29x9944, o29x9945, o29x8466, o29x8511, o29x9946, o29x9935,
   o29x9947, o29x9948, o29x9949, o29x8842, o29x8473, o29x8523, o29x9814, o29x9950, o29x9951,
   o29x9952, o29x8675, o29x8509, o29x9953] q29x11f1_part_0005 q29x11f1_part_0006 q29x11f1_part_0007
    q29x11f1_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0010 : Tree := (.leaf [o29x9959, o29x9740, o29x8456,
    o29x8499, o29x8642, o29x8385, o29x9935,
   o29x9960, o29x8743])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0011 : Tree := (.leaf
    [o29x9959,o29x9931,o29x8456,o29x8592,o29x9955,o29x8842])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0012 : Tree := (.leaf
    [o29x9959,o29x9834,o29x8456,o29x8499,o29x8678,o29x9955,o29x8743])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0013 : Tree := (.leaf
    [o29x9931,o29x9740,o29x8450,o29x8504,o29x8642,o29x8385,o29x9935,o29x9936,o29x9814])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0014 : Tree := (.split [o29x8710, o29x8444, o29x8227,
    o29x8293, o29x9938, o29x9805, o29x9958, o29x8515,
   o29x8619, o29x9932, o29x9933, o29x8511, o29x9934, o29x9946, o29x9937, o29x9761, o29x9941,
   o29x8675] q29x11f1_part_0010 q29x11f1_part_0011 q29x11f1_part_0012 q29x11f1_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0015 : Tree := (.leaf [o29x8460, o29x8227, o29x9804,
    o29x9962, o29x9932, o29x8511, o29x9934,
   o29x8278, o29x9963])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0016 : Tree := (.leaf
    [o29x8460,o29x8444,o29x9804,o29x9949,o29x8488,o29x9950])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0017 : Tree := (.leaf
    [o29x8444,o29x8227,o29x9938,o29x9932,o29x9933,o29x8511,o29x9934,o29x9937,o29x8675])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0018 : Tree := (.leaf
    [o29x8460,o29x8323,o29x9804,o29x9962,o29x9964,o29x9963,o29x8488])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0019 : Tree := (.split [o29x9836, o29x9931, o29x9740,
    o29x9826, o29x8450, o29x9961, o29x8772, o29x8446,
   o29x9943, o29x8504, o29x8642, o29x8385, o29x9945, o29x9935, o29x9936, o29x9957, o29x9814,
   o29x9940] q29x11f1_part_0015 q29x11f1_part_0016 q29x11f1_part_0017 q29x11f1_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0020 : Tree := (.split [o29x9894, o29x8421, o29x8422,
    o29x9895, o29x9896, o29x9897,
    o29x8540, o29x8546, o29x8425, o29x9898, o29x9899, o29x8328, o29x9900, o29x8264, o29x9901,
    o29x9902, o29x9903, o29x8429, o29x8430, o29x8472, o29x8431, o29x9904, o29x9905, o29x9906,
    o29x8433, o29x8269, o29x8434, o29x9907, o29x9822, o29x9908, o29x9909, o29x9910, o29x9911,
    o29x8435, o29x8748, o29x9912, o29x8437, o29x9913, o29x9914, o29x9915, o29x9916, o29x8670,
    o29x9917, o29x8696, o29x8697, o29x9918, o29x8691, o29x9919, o29x8438, o29x9920, o29x8439,
    o29x8653, o29x8440, o29x8544, o29x8441, o29x9921, o29x8741, o29x9841, o29x9922, o29x8706,
    o29x8597, o29x8505, o29x9923, o29x9924, o29x9925, o29x8869, o29x9926, o29x8726, o29x9927,
    o29x9928, o29x9929, o29x8599, o29x8634, o29x9930] q29x11f1_part_0004 q29x11f1_part_0009
    q29x11f1_part_0014 q29x11f1_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0021 : Tree := (.leaf [o29x9982, o29x9938,
   o29x9900, o29x8510, o29x8450, o29x8264, o29x9902, o29x8429, o29x8504, o29x9983, o29x8434,
   o29x9907, o29x9933, o29x9908, o29x9918, o29x8706, o29x9926, o29x9927])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0022 : Tree := (.leaf [o29x9984, o29x8478, o29x9985,
    o29x8480, o29x8492, o29x9986, o29x8493, o29x8481,
   o29x8504, o29x9983, o29x9987, o29x8387, o29x9933, o29x8525, o29x9988, o29x8547, o29x9955,
   o29x8488])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0023 : Tree := (.leaf [o29x9984, o29x9938, o29x8492,
    o29x9900, o29x8510, o29x8481, o29x9954, o29x9989,
   o29x8504, o29x9983, o29x9987, o29x8434, o29x8387, o29x9933, o29x8525, o29x8547, o29x9955,
   o29x9918, o29x9941, o29x8706])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0024 : Tree := (.leaf [o29x8478, o29x9982, o29x8450,
    o29x9986, o29x8264, o29x8493, o29x8508, o29x9902,
   o29x8504, o29x9983, o29x9987, o29x9907, o29x9933, o29x9908, o29x8525, o29x9988, o29x9918,
   o29x9940, o29x8488, o29x8706])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0025 : Tree := (.split [o29x8422, o29x9895, o29x8425,
    o29x9898, o29x9899,
   o29x8328, o29x8472, o29x9977, o29x9905, o29x8520, o29x8432, o29x8269, o29x8763, o29x9978,
   o29x9822, o29x9944, o29x8484, o29x8511, o29x9979, o29x9935, o29x8437, o29x9913, o29x9916,
   o29x9980, o29x8473, o29x8697, o29x9981, o29x9919, o29x8440, o29x8441, o29x9951, o29x8741,
   o29x8443, o29x9922, o29x9923, o29x8869, o29x8509, o29x9953] q29x11f1_part_0021 q29x11f1_part_0022
    q29x11f1_part_0023 q29x11f1_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0026 : Tree := (.leaf [o29x8492, o29x9986, o29x8472,
   o29x9905, o29x8432, o29x8504, o29x9933, o29x8689, o29x10002])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0027 : Tree := (.leaf [o29x8491, o29x10003, o29x10004,
    o29x8500, o29x8589, o29x8495, o29x10005, o29x10006,
   o29x10007, o29x10008, o29x8563, o29x8497])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0028 : Tree := (.leaf
    [o29x10003,o29x8498,o29x8559,o29x8591,o29x10009,o29x8828,o29x10010,o29x10008,o29x8564])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0029 : Tree := (.leaf
    [o29x8491,o29x10011,o29x10012,o29x10013,o29x8621,o29x10014,o29x8522,o29x10007,o29x8563])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0030 : Tree := (.split [o29x9990, o29x8477, o29x9984,
    o29x8478, o29x9985, o29x8480, o29x9991, o29x8481,
   o29x9992, o29x9993, o29x9977, o29x8659, o29x8531, o29x8520, o29x8483, o29x8516, o29x9987,
   o29x9994, o29x9995, o29x8525, o29x9988, o29x8484, o29x8547, o29x9979, o29x8486, o29x8487,
   o29x9996, o29x9997, o29x9955, o29x9916, o29x8457, o29x9998, o29x9999, o29x8488, o29x8440,
   o29x10000, o29x8475, o29x8924, o29x10001, o29x8635] q29x11f1_part_0026 q29x11f1_part_0027
    q29x11f1_part_0028 q29x11f1_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0031 : Tree := (.leaf [o29x8498, o29x10018, o29x9938,
    o29x9954, o29x8432, o29x9983, o29x8269, o29x9822, o29x10019,
   o29x9913, o29x9918, o29x8744, o29x8440, o29x8706, o29x9923])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0032 : Tree := (.leaf [o29x8498, o29x8477, o29x10020,
    o29x10018, o29x10021, o29x9938, o29x9991, o29x8531,
   o29x8520, o29x9994, o29x9822, o29x9988, o29x8591, o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0033 : Tree := (.leaf [o29x8498, o29x8477, o29x10020,
    o29x10018, o29x10021, o29x9938, o29x9983, o29x9994,
   o29x9822, o29x8591, o29x9913, o29x9918, o29x8596, o29x8706, o29x10022, o29x10023, o29x9923])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0034 : Tree := (.leaf [o29x8477, o29x8328, o29x8480,
    o29x9991, o29x9954, o29x8520, o29x8432, o29x9994,
   o29x9822, o29x9988, o29x9913, o29x9981, o29x8440])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0035 : Tree := (.split [o29x9984, o29x8478, o29x8422,
    o29x9895, o29x8425, o29x9899, o29x9985, o29x8492,
   o29x10015, o29x8481, o29x8499, o29x8500, o29x8472, o29x9977, o29x9905, o29x8518, o29x8483,
   o29x8516, o29x9987, o29x9978, o29x9933, o29x9944, o29x8525, o29x8719, o29x8484, o29x8511,
   o29x8437, o29x10010, o29x9955, o29x8457, o29x10008, o29x8697, o29x9919, o29x8441, o29x8475,
   o29x9951, o29x8564, o29x10016, o29x8741, o29x8443, o29x9925, o29x10017, o29x10001]
    q29x11f1_part_0031 q29x11f1_part_0032 q29x11f1_part_0033 q29x11f1_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0036 : Tree := (.leaf [o29x10011, o29x8506, o29x8450,
    o29x8508, o29x8269, o29x9978, o29x9907, o29x9822, o29x8437,
   o29x8774, o29x9916, o29x9918, o29x8706, o29x10027, o29x8869])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0037 : Tree := (.leaf [o29x9990, o29x10011, o29x8326,
    o29x8506, o29x9985, o29x8450, o29x8481, o29x9992,
   o29x9977, o29x8483, o29x8269, o29x8547, o29x10013, o29x9916])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0038 : Tree := (.leaf [o29x9990, o29x9899, o29x9985,
    o29x8481, o29x8508, o29x9977, o29x8483, o29x8269,
   o29x8547, o29x8437, o29x9916, o29x8443])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0039 : Tree := (.leaf [o29x9990, o29x8323, o29x8326,
    o29x8506, o29x9985, o29x8450, o29x8483, o29x8269,
   o29x8387, o29x10013, o29x8437, o29x10028, o29x9918, o29x8706, o29x10029, o29x8631,
   o29x8869])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0040 : Tree := (.split [o29x9984, o29x8478, o29x8422,
    o29x9895, o29x9898, o29x8328, o29x8480, o29x9986,
   o29x8490, o29x8493, o29x9962, o29x8472, o29x10024, o29x10005, o29x9905, o29x8520, o29x8432,
   o29x8504, o29x9987, o29x8763, o29x10025, o29x9994, o29x9995, o29x8525, o29x9979, o29x9935,
   o29x8522, o29x9913, o29x9980, o29x10007, o29x9998, o29x8473, o29x9981, o29x10026, o29x9919,
   o29x8488, o29x10000, o29x8563, o29x8741, o29x9922, o29x8505, o29x8497, o29x8635]
    q29x11f1_part_0036 q29x11f1_part_0037 q29x11f1_part_0038 q29x11f1_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0041 : Tree := (.split [o29x9931, o29x8444, o29x8423,
    o29x9897, o29x9965, o29x8546, o29x9966, o29x8584,
   o29x8462, o29x9967, o29x8652, o29x9968, o29x9797, o29x9901, o29x8463, o29x8529, o29x9845,
   o29x8428, o29x9969, o29x9942, o29x9798, o29x8430, o29x8431, o29x9943, o29x8289, o29x9904,
   o29x9906, o29x8619, o29x8465, o29x8466, o29x9946, o29x9947, o29x8435, o29x9912, o29x9948,
   o29x9949, o29x9915, o29x9970, o29x9971, o29x8523, o29x8594, o29x8691, o29x8653, o29x8797,
   o29x9952, o29x9972, o29x8470, o29x9973, o29x9929, o29x8623, o29x8599, o29x9974, o29x9975,
   o29x8634, o29x9930, o29x9976] q29x11f1_part_0025 q29x11f1_part_0030 q29x11f1_part_0035
    q29x11f1_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0042 : Tree := (.leaf [o29x8710, o29x8421, o29x9900,
    o29x9806])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0043 : Tree := (.leaf
    [o29x8462,o29x8517,o29x8663,o29x9904,o29x8870,o29x9806,o29x9975])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0044 : Tree := (.leaf
    [o29x8421,o29x10035,o29x8293,o29x8663,o29x9904,o29x9806])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0045 : Tree := (.leaf
    [o29x8462,o29x9900,o29x9904,o29x9907,o29x9927])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0046 : Tree := (.split [o29x9959, o29x8498, o29x9894,
    o29x8546, o29x9898, o29x8456,
   o29x9805, o29x9902, o29x8499, o29x8515, o29x10032, o29x9932, o29x10033, o29x9908, o29x10034,
   o29x8678, o29x8748, o29x9912, o29x9913, o29x9915, o29x8670, o29x8744, o29x8620, o29x8869,
   o29x9956, o29x9768] q29x11f1_part_0042 q29x11f1_part_0043 q29x11f1_part_0044 q29x11f1_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0047 : Tree := (.leaf [o29x9894, o29x9898, o29x9967,
    o29x8663, o29x9805, o29x10034])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0048 : Tree := (.leaf
    [o29x9984,o29x9967,o29x8518,o29x8483,o29x10023])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0049 : Tree := (.leaf
    [o29x9894,o29x8684,o29x9967,o29x8517,o29x8663,o29x8518,o29x8483,o29x10023])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0050 : Tree := (.leaf [o29x9898,o29x9798,o29x8465])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0051 : Tree := (.split [o29x9959, o29x8498, o29x10020,
    o29x8546, o29x8462, o29x9968, o29x8492, o29x8456,
   o29x10015, o29x10036, o29x8499, o29x8515, o29x10032, o29x9904, o29x9987, o29x8678, o29x10037,
   o29x10019, o29x10010, o29x9913, o29x8870, o29x9915, o29x8744, o29x10038, o29x10001, o29x9974,
   o29x9975] q29x11f1_part_0047 q29x11f1_part_0048 q29x11f1_part_0049 q29x11f1_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0052 : Tree := (.leaf [o29x8546, o29x9898, o29x8607,
    o29x10023, o29x9956, o29x9768])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0053 : Tree := (.leaf [o29x8491,o29x8546,o29x9968,o29x8518])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0054 : Tree := (.leaf
    [o29x8491,o29x9771,o29x9898,o29x8607,o29x8518,o29x9956,o29x9768])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0055 : Tree := (.leaf [o29x8546,o29x9898,o29x9915,o29x9975])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0056 : Tree := (.split [o29x9959, o29x8498, o29x9894,
    o29x8421, o29x10035, o29x10020, o29x8684, o29x8462,
   o29x9967, o29x8517, o29x8492, o29x8456, o29x8663, o29x10036, o29x9805, o29x8499, o29x8515,
   o29x10032, o29x9904, o29x9932, o29x10033, o29x8678, o29x9913, o29x8870, o29x8620]
    q29x11f1_part_0052 q29x11f1_part_0053 q29x11f1_part_0054 q29x11f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0057 : Tree := (.leaf [o29x9959, o29x8456, o29x9900,
    o29x9805,
   o29x9902, o29x8499, o29x9932, o29x8763, o29x9907, o29x9908, o29x8465, o29x9935, o29x8842,
   o29x9768, o29x9927])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0058 : Tree := (.leaf [o29x8498, o29x8492, o29x8456,
    o29x9900, o29x8264, o29x8481, o29x9902, o29x8499,
   o29x9987, o29x8465, o29x10019, o29x8870, o29x8473, o29x8744, o29x10039, o29x9972, o29x10001])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0059 : Tree := (.leaf [o29x9959, o29x8498, o29x8456,
    o29x9805, o29x9902, o29x8499, o29x10032, o29x9932,
   o29x8678, o29x8870, o29x8744, o29x8620])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0060 : Tree := (.leaf [o29x9900, o29x8450, o29x8264,
    o29x9902, o29x8504, o29x8763, o29x9907, o29x9908,
   o29x9945, o29x9935, o29x9971, o29x8842, o29x8473, o29x9972, o29x9953, o29x9927])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0061 : Tree := (.split [o29x9894, o29x8546, o29x9898,
    o29x8462, o29x9942, o29x9989, o29x8431, o29x9904,
   o29x8434, o29x8466, o29x9947, o29x9912, o29x9913, o29x9915, o29x8523, o29x8440, o29x9952,
   o29x9921, o29x8869, o29x9926, o29x9975] q29x11f1_part_0057 q29x11f1_part_0058 q29x11f1_part_0059
    q29x11f1_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0062 : Tree := (.split [o29x9931, o29x8444, o29x8422,
    o29x9895, o29x9896, o29x9897, o29x9965, o29x8425,
   o29x9899, o29x8328, o29x9938, o29x8510, o29x9954, o29x9797, o29x9901, o29x8463, o29x8529,
   o29x8464, o29x8428, o29x8430, o29x8472, o29x9977, o29x8448, o29x8738, o29x8289, o29x9905,
   o29x9906, o29x8619, o29x9983, o29x8269, o29x9978, o29x9933, o29x9822, o29x9944, o29x8719,
   o29x8484, o29x8511, o29x9946, o29x9911, o29x8435, o29x8591, o29x8592, o29x8437, o29x8512,
   o29x9955, o29x9916, o29x9970, o29x10030, o29x8513, o29x8697, o29x9918, o29x8691, o29x9919,
   o29x8653, o29x8544, o29x8441, o29x8923, o29x9951, o29x9941, o29x8741, o29x8443, o29x8706,
   o29x8675, o29x10022, o29x9923, o29x9925, o29x10031, o29x10017, o29x8509, o29x9929, o29x8599,
   o29x9930, o29x9976] q29x11f1_part_0046 q29x11f1_part_0051 q29x11f1_part_0056 q29x11f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0063 : Tree := (.leaf [o29x9836, o29x9894, o29x10048,
    o29x8292])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0064 : Tree := (.leaf
    [o29x9967,o29x10049,o29x10048,o29x8430,o29x10050,o29x8292,o29x8623])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0065 : Tree := (.leaf
    [o29x9967,o29x8264,o29x8430,o29x8433,o29x9926])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0066 : Tree := (.leaf
    [o29x9894,o29x8297,o29x9826,o29x10048,o29x8430,o29x8292])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0067 : Tree := (.split [o29x8460, o29x8323, o29x8421,
    o29x9897, o29x8425, o29x9804,
   o29x9962, o29x9961, o29x8446, o29x8429, o29x8553, o29x8434, o29x8642, o29x9908, o29x8780,
   o29x9964, o29x9911, o29x8435, o29x8437, o29x8653, o29x9843, o29x10027, o29x9923, o29x10047,
   o29x9765, o29x8841] q29x11f1_part_0063 q29x11f1_part_0064 q29x11f1_part_0065 q29x11f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0068 : Tree := (.leaf [o29x8421, o29x8425, o29x8462,
    o29x10048, o29x8446, o29x8780])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0069 : Tree := (.leaf
    [o29x8478,o29x8462,o29x10024,o29x9994,o29x8631])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0070 : Tree := (.leaf [o29x8425,o29x8289,o29x9946])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0071 : Tree := (.leaf
    [o29x8421,o29x10052,o29x8462,o29x10049,o29x10048,o29x10024,o29x9994,o29x8631])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0072 : Tree := (.split [o29x8460, o29x8323, o29x8326,
    o29x9897, o29x9967, o29x8652, o29x9804, o29x9986,
   o29x8490, o29x8493, o29x9962, o29x9961, o29x8430, o29x8553, o29x8525, o29x9964, o29x10051,
   o29x8437, o29x10050, o29x8774, o29x8522, o29x8653, o29x10027, o29x8623, o29x8287, o29x8635,
   o29x9976] q29x11f1_part_0068 q29x11f1_part_0069 q29x11f1_part_0070 q29x11f1_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0073 : Tree := (.leaf [o29x8460, o29x9804, o29x8264,
    o29x9962,
   o29x8446, o29x8429, o29x9983, o29x8434, o29x8642, o29x9944, o29x8511, o29x9946, o29x9950,
   o29x9765, o29x9926])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0074 : Tree := (.leaf [o29x8323, o29x9900, o29x9804,
    o29x9986, o29x8264, o29x8493, o29x9962, o29x8429,
   o29x8525, o29x9946, o29x10050, o29x8774, o29x10007, o29x9971, o29x9951, o29x10027, o29x8635])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0075 : Tree := (.leaf [o29x9938, o29x9900, o29x8264,
    o29x8429, o29x9983, o29x8434, o29x9933, o29x9944,
   o29x8511, o29x9946, o29x9971, o29x9950, o29x9951, o29x9972, o29x8509, o29x9926])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0076 : Tree := (.leaf [o29x8460, o29x8323, o29x9804,
    o29x9962, o29x8446, o29x8429, o29x8553, o29x8642,
   o29x9964, o29x10050, o29x10027, o29x10047])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0077 : Tree := (.split [o29x8421, o29x9897, o29x8425,
    o29x9967, o29x8529, o29x9902, o29x8430, o29x9906,
   o29x9908, o29x8466, o29x9947, o29x8435, o29x8437, o29x9916, o29x8523, o29x8691, o29x8653,
   o29x9952, o29x9923, o29x9927, o29x8623] q29x11f1_part_0073 q29x11f1_part_0074 q29x11f1_part_0075
    q29x11f1_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0078 : Tree := (.leaf [o29x9897, o29x8425, o29x9837,
    o29x8631, o29x9765, o29x8841])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0079 : Tree := (.leaf
    [o29x10003,o29x9897,o29x8652,o29x10024])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0080 : Tree := (.leaf [o29x9897,o29x8425,o29x8653,o29x8623])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0081 : Tree := (.leaf
    [o29x10003,o29x8637,o29x8425,o29x9837,o29x10024,o29x9765,o29x8841])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0082 : Tree := (.split [o29x8460, o29x8323, o29x9894,
    o29x8421, o29x8297, o29x8326, o29x10052, o29x8462,
   o29x9967, o29x10049, o29x9804, o29x9986, o29x10048, o29x8493, o29x9962, o29x9961, o29x8446,
   o29x8430, o29x8553, o29x8642, o29x8272, o29x9964, o29x8437, o29x10050, o29x10047]
    q29x11f1_part_0078 q29x11f1_part_0079 q29x11f1_part_0080 q29x11f1_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0083 : Tree := (.split [o29x9931, o29x8444, o29x8422,
    o29x9895, o29x8423, o29x8540, o29x8546, o29x9898,
   o29x9899, o29x8328, o29x9982, o29x8450, o29x8508, o29x9797, o29x9901, o29x9845, o29x8428,
   o29x9969, o29x9942, o29x9798, o29x8472, o29x8431, o29x9943, o29x9904, o29x9905, o29x8520,
   o29x10040, o29x10041, o29x8432, o29x8504, o29x8269, o29x8763, o29x10025, o29x9907, o29x9822,
   o29x9945, o29x9979, o29x9935, o29x10013, o29x8748, o29x9912, o29x10042, o29x9913, o29x10043,
   o29x9915, o29x9980, o29x9917, o29x10044, o29x8473, o29x9981, o29x9918, o29x9814, o29x9919,
   o29x9940, o29x8488, o29x8440, o29x8797, o29x10045, o29x10046, o29x9921, o29x8741, o29x9922,
   o29x8706, o29x8505, o29x8630, o29x8497, o29x10029, o29x8869, o29x9953, o29x8599, o29x9974,
   o29x8634, o29x9930] q29x11f1_part_0067 q29x11f1_part_0072 q29x11f1_part_0077 q29x11f1_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0084 : Tree := (.split [o29x9866, o29x8397, o29x8398,
    o29x9867, o29x9868, o29x8690, o29x8399,
    o29x9869, o29x8541, o29x8400, o29x9870, o29x9871, o29x9872, o29x9873, o29x8401, o29x8402,
    o29x8403, o29x9874, o29x8404, o29x9875, o29x8739, o29x9876, o29x9877, o29x8746, o29x9878,
    o29x8405, o29x8406, o29x9879, o29x9880, o29x9881, o29x8604, o29x8725, o29x9882, o29x8409,
    o29x9883, o29x8410, o29x8411, o29x9884, o29x8412, o29x8922, o29x9885, o29x8413, o29x9886,
    o29x9887, o29x8416, o29x9888, o29x9889, o29x8417, o29x8418, o29x8419, o29x9890, o29x9891,
    o29x9892, o29x9893] q29x11f1_part_0020 q29x11f1_part_0041 q29x11f1_part_0062 q29x11f1_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0086 : Tree := (.leaf [o29x8498,o29x10011])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0087 : Tree := (.leaf [o29x8498])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0088 : Tree := (.leaf [o29x10011])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0089 : Tree := (.split [o29x8397, o29x9966, o29x8584,
    o29x8431, o29x9977, o29x9906, o29x8520, o29x9988,
   o29x8547, o29x9970, o29x10007, o29x10008, o29x8797, o29x8563, o29x10067] q29x11f1_part_0085
    q29x11f1_part_0086 q29x11f1_part_0087 q29x11f1_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0090 : Tree := (.leaf [o29x8498])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0091 : Tree := (.leaf [o29x8498])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0092 : Tree := (.leaf [o29x8498])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0093 : Tree := (.leaf [o29x10011])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0094 : Tree := (.split [o29x8554, o29x10068, o29x8503,
    o29x10069, o29x10070, o29x8576, o29x8560, o29x8431,
   o29x10071, o29x9906, o29x10072, o29x8824, o29x10007, o29x10008, o29x8563, o29x8564, o29x10067,
   o29x8548] q29x11f1_part_0090 q29x11f1_part_0091 q29x11f1_part_0092 q29x11f1_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0095 : Tree := (.leaf [o29x8498, o29x10068, o29x8584,
    o29x10070, o29x8499, o29x8570, o29x10072, o29x8693,
   o29x8824, o29x10008, o29x10073, o29x8564, o29x10067])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0096 : Tree := (.leaf [o29x10011, o29x8554, o29x9966,
    o29x8576, o29x9962, o29x10074, o29x10075, o29x10072,
   o29x8824, o29x8578, o29x10007, o29x8563, o29x8548])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0097 : Tree := (.split [o29x9931, o29x8444, o29x9896,
    o29x8540, o29x8425, o29x9898, o29x8462, o29x9967,
   o29x8586, o29x8541, o29x10063, o29x9870, o29x8482, o29x8430, o29x8589, o29x10064, o29x9904,
   o29x10006, o29x8465, o29x10065, o29x9946, o29x8519, o29x9881, o29x8725, o29x10066, o29x8545]
    q29x11f1_part_0089 q29x11f1_part_0094 q29x11f1_part_0095 q29x11f1_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0098 : Tree := (.leaf [o29x8628, o29x10089, o29x10067,
    o29x8548])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0100 : Tree := (.leaf [o29x10089,o29x10067])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0101 : Tree := (.leaf [o29x8628,o29x8548])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0102 : Tree := (.split [o29x8498, o29x10011,
   o29x8423, o29x9965, o29x8425, o29x9898, o29x8462, o29x9967, o29x8541, o29x9870, o29x8589,
   o29x10006, o29x8695, o29x10088] q29x11f1_part_0098 q29x11f1_part_0099 q29x11f1_part_0100
    q29x11f1_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0103 : Tree := (.leaf [o29x8423, o29x9965])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0104 : Tree := (.leaf
    [o29x10093,o29x8616,o29x10094,o29x10095])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0105 : Tree := (.leaf [o29x8423,o29x10096,o29x8616])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0106 : Tree := (.leaf [o29x9965,o29x8577,o29x10093])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0107 : Tree := (.split [o29x8498, o29x10011, o29x10090,
    o29x8574, o29x8589, o29x10006, o29x8715, o29x10091,
   o29x10092, o29x8695, o29x10088, o29x8917] q29x11f1_part_0103 q29x11f1_part_0104
    q29x11f1_part_0105 q29x11f1_part_0106)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0108 : Tree := (.leaf [o29x8462, o29x10097, o29x8616])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0109 : Tree := (.leaf
    [o29x10011,o29x10090,o29x10097,o29x8616,o29x10092,o29x8885])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0110 : Tree := (.leaf
    [o29x10097,o29x8616,o29x10098,o29x8885])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0111 : Tree := (.leaf
    [o29x10011,o29x10090,o29x8462,o29x10088])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0112 : Tree := (.split [o29x8498, o29x8574, o29x8423,
    o29x8425, o29x9967, o29x8609, o29x10096, o29x8589,
   o29x10006, o29x8695, o29x10073, o29x8567, o29x10067] q29x11f1_part_0108 q29x11f1_part_0109
    q29x11f1_part_0110 q29x11f1_part_0111)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0113 : Tree := (.leaf [o29x9967, o29x8581, o29x10093])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0114 : Tree := (.leaf
    [o29x8498,o29x8574,o29x8581,o29x10093,o29x8917,o29x10101])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0115 : Tree := (.leaf [o29x8498,o29x8574,o29x9967,o29x8695])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0116 : Tree := (.leaf
    [o29x8581,o29x10093,o29x8638,o29x10101])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0117 : Tree := (.split [o29x10011, o29x10090, o29x9965,
    o29x9898, o29x8462, o29x8577, o29x10099, o29x8589,
   o29x10006, o29x8578, o29x10100, o29x10088, o29x8548] q29x11f1_part_0113 q29x11f1_part_0114
    q29x11f1_part_0115 q29x11f1_part_0116)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0118 : Tree := (.split [o29x8554, o29x10068, o29x10076,
    o29x8555, o29x8398, o29x8556, o29x10077, o29x8819,
   o29x8557, o29x10078, o29x8586, o29x8559, o29x10079, o29x10063, o29x10012, o29x8801, o29x8482,
   o29x8560, o29x10064, o29x10071, o29x10065, o29x8519, o29x9911, o29x10072, o29x8748, o29x8824,
   o29x10080, o29x10081, o29x8549, o29x10007, o29x8513, o29x8551, o29x10082, o29x8627, o29x10008,
   o29x8572, o29x8562, o29x10083, o29x10084, o29x8563, o29x8564, o29x10046, o29x10085, o29x8602,
   o29x8708, o29x10023, o29x10086, o29x10087, o29x8631, o29x8566] q29x11f1_part_0102
    q29x11f1_part_0107 q29x11f1_part_0112 q29x11f1_part_0117)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0119 : Tree := (.leaf [o29x8444, o29x10035])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0120 : Tree := (.leaf
    [o29x10076,o29x10064,o29x10065,o29x10085,o29x8631])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0121 : Tree := (.leaf [o29x10035,o29x10020,o29x10097])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0122 : Tree := (.leaf [o29x8444,o29x8541,o29x8430])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0123 : Tree := (.split [o29x9931, o29x9965, o29x9898,
    o29x8584, o29x8573, o29x8499, o29x9904, o29x8693, o29x8725] q29x11f1_part_0119
    q29x11f1_part_0120 q29x11f1_part_0121 q29x11f1_part_0122)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0124 : Tree := (.leaf [o29x8584, o29x8573, o29x8499,
    o29x8575, o29x8428,
   o29x10064, o29x10065, o29x10104])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0125 : Tree := (.leaf
    [o29x8573,o29x8575,o29x10064,o29x10065,o29x10104,o29x8627,o29x8932])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0126 : Tree := (.leaf
    [o29x8573,o29x8499,o29x8575,o29x8428,o29x10104,o29x8932])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0127 : Tree := (.leaf [o29x8573, o29x10078, o29x8428,
    o29x10064, o29x10006, o29x10065, o29x8725, o29x10080,
   o29x8627, o29x8563])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0128 : Tree := (.split [o29x10076, o29x10097, o29x10012,
    o29x8801, o29x8616, o29x8693, o29x10098, o29x10084,
   o29x8567, o29x10085, o29x8631] q29x11f1_part_0124 q29x11f1_part_0125 q29x11f1_part_0126
    q29x11f1_part_0127)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0129 : Tree := (.leaf [o29x9931, o29x10035, o29x10106])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0130 : Tree := (.leaf [o29x8397,o29x10107,o29x8801])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0131 : Tree := (.leaf
    [o29x9931,o29x10035,o29x10107,o29x8801])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0132 : Tree := (.leaf [o29x9931,o29x9898])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0133 : Tree := (.split [o29x10020, o29x8584, o29x8573,
    o29x10097, o29x8499, o29x8575, o29x8428, o29x9904,
   o29x8568, o29x8616, o29x8693, o29x10104, o29x10105, o29x10098, o29x8567, o29x10085]
    q29x11f1_part_0129 q29x11f1_part_0130 q29x11f1_part_0131 q29x11f1_part_0132)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0134 : Tree := (.leaf [o29x9931, o29x10078, o29x9904])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0135 : Tree := (.leaf
    [o29x10076,o29x10097,o29x10078,o29x8576,o29x10098,o29x10080,o29x8627,o29x8544])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0136 : Tree := (.leaf
    [o29x10076,o29x8573,o29x10097,o29x8499,o29x9904,o29x8693,o29x10098,o29x8544])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0137 : Tree := (.leaf
    [o29x10011,o29x10069,o29x10076,o29x10097,o29x9986,o29x8576,o29x8541,o29x8544])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0138 : Tree := (.split [o29x9965, o29x9898, o29x8584,
    o29x9901, o29x8428, o29x10064, o29x10006, o29x10065,
   o29x8725, o29x8563, o29x10085, o29x8631] q29x11f1_part_0134 q29x11f1_part_0135 q29x11f1_part_0136
    q29x11f1_part_0137)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0139 : Tree := (.split [o29x8498, o29x8554, o29x10068,
    o29x9896, o29x8425, o29x8503, o29x8462, o29x9967,
   o29x8819, o29x8557, o29x10070, o29x8586, o29x8559, o29x8609, o29x9870, o29x10096, o29x8482,
   o29x8560, o29x9873, o29x8589, o29x10071, o29x9906, o29x8570, o29x8571, o29x8519, o29x10072,
   o29x10102, o29x8824, o29x9970, o29x8695, o29x10081, o29x10008, o29x8572, o29x8562, o29x10083,
   o29x10073, o29x10089, o29x8564, o29x10103, o29x10067, o29x8565, o29x10086, o29x8566]
    q29x11f1_part_0123 q29x11f1_part_0128 q29x11f1_part_0133 q29x11f1_part_0138)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0140 : Tree := (.leaf [o29x9931, o29x8297])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0141 : Tree := (.leaf
    [o29x8555,o29x8482,o29x8519,o29x8551,o29x10023])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0142 : Tree := (.leaf [o29x9931,o29x9870,o29x9904])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0143 : Tree := (.leaf [o29x8297,o29x8326,o29x8581])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0144 : Tree := (.split [o29x8444, o29x8423, o29x8425,
    o29x9966, o29x10110, o29x9962, o29x8430, o29x10075,
   o29x9881] q29x11f1_part_0140 q29x11f1_part_0141 q29x11f1_part_0142 q29x11f1_part_0143)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0145 : Tree := (.leaf [o29x9966, o29x10110, o29x10111,
    o29x9901, o29x9962,
   o29x8482, o29x8519, o29x9881])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0146 : Tree := (.leaf
    [o29x10110,o29x10111,o29x8482,o29x8519,o29x8580,o29x10112,o29x10084])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0147 : Tree := (.leaf [o29x8819, o29x10110, o29x9901,
    o29x8482, o29x8589, o29x8519, o29x9881, o29x10008,
   o29x8572, o29x10084])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0148 : Tree := (.leaf
    [o29x10110,o29x10111,o29x9901,o29x9962,o29x9881,o29x10112])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0149 : Tree := (.split [o29x8555, o29x8581, o29x8559,
    o29x10079, o29x10093, o29x10075, o29x10100, o29x8551,
   o29x8627, o29x8638, o29x10023] q29x11f1_part_0145 q29x11f1_part_0146 q29x11f1_part_0147
    q29x11f1_part_0148)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0150 : Tree := (.leaf [o29x8444, o29x8819, o29x8430])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0151 : Tree := (.leaf
    [o29x8555,o29x8581,o29x8819,o29x10070,o29x9917,o29x8572,o29x8638,o29x10084])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0152 : Tree := (.leaf
    [o29x8498,o29x8503,o29x8555,o29x8581,o29x8492,o29x10070,o29x9870,o29x9917])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0153 : Tree := (.leaf
    [o29x8555,o29x8581,o29x10110,o29x9962,o29x8430,o29x10075,o29x9917,o29x8638])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0154 : Tree := (.split [o29x8423, o29x8425, o29x9966,
    o29x9901, o29x8559, o29x8482, o29x8589, o29x8519,
   o29x9881, o29x8551, o29x10008, o29x10023] q29x11f1_part_0150 q29x11f1_part_0151
    q29x11f1_part_0152 q29x11f1_part_0153)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0155 : Tree := (.leaf [o29x8444, o29x8297, o29x8648])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0156 : Tree := (.leaf [o29x9866,o29x8380,o29x10079])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0157 : Tree := (.leaf [o29x8444,o29x8425])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0158 : Tree := (.leaf
    [o29x8444,o29x8297,o29x8380,o29x10079])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0159 : Tree := (.split [o29x8326, o29x9966, o29x8581,
    o29x10110, o29x10111, o29x9901, o29x9962, o29x8430,
   o29x10113, o29x10093, o29x10075, o29x9881, o29x10100, o29x8551, o29x10114, o29x8638]
    q29x11f1_part_0155 q29x11f1_part_0156 q29x11f1_part_0157 q29x11f1_part_0158)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0160 : Tree := (.split [o29x10011, o29x8554, o29x10068,
    o29x8540, o29x9898, o29x10069, o29x8462, o29x9967,
   o29x10077, o29x10078, o29x8576, o29x8541, o29x8577, o29x10063, o29x10012, o29x10099, o29x8560,
   o29x8431, o29x10064, o29x10071, o29x8403, o29x10006, o29x10065, o29x10074, o29x10108,
   o29x8474, o29x10072, o29x8824, o29x8578, o29x10080, o29x10081, o29x8549, o29x10007, o29x8569,
   o29x8628, o29x10088, o29x8562, o29x10083, o29x8563, o29x10086, o29x8548, o29x10109, o29x8566]
    q29x11f1_part_0144 q29x11f1_part_0149 q29x11f1_part_0154 q29x11f1_part_0159)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0161 : Tree := (.split [o29x8491, o29x10003, o29x9984,
    o29x8478, o29x8424, o29x10053, o29x8506, o29x10018,
   o29x8526, o29x10021, o29x9991, o29x8481, o29x8528, o29x10054, o29x10055, o29x8529, o29x8494,
   o29x9942, o29x8530, o29x10004, o29x9992, o29x10024, o29x10056, o29x10057, o29x8495, o29x8531,
   o29x8518, o29x8532, o29x8453, o29x10058, o29x10059, o29x8457, o29x9883, o29x10060, o29x9998,
   o29x8413, o29x10061, o29x10000, o29x8536, o29x8475, o29x8538, o29x8497, o29x10062, o29x10017]
    q29x11f1_part_0097 q29x11f1_part_0118 q29x11f1_part_0139 q29x11f1_part_0160)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0162 : Tree := (.leaf [o29x8607])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0163 : Tree := (.leaf [o29x10021,o29x8607,o29x10125])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0164 : Tree := (.leaf [o29x10021,o29x8607,o29x10125])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0165 : Tree := (.leaf [o29x10053,o29x10021,o29x8607])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0166 : Tree := (.split [o29x9771, o29x9894, o29x8421,
    o29x8663, o29x8541, o29x8472, o29x8694, o29x8700,
   o29x9930] q29x11f1_part_0162 q29x11f1_part_0163 q29x11f1_part_0164 q29x11f1_part_0165)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0167 : Tree := (.leaf [o29x8472])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0168 : Tree := (.leaf [o29x9984])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0169 : Tree := (.leaf [o29x8472])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0170 : Tree := (.leaf [o29x9984])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0171 : Tree := (.split
    [o29x10003,o29x8478,o29x8421,o29x10021,o29x8609] q29x11f1_part_0167 q29x11f1_part_0168
    q29x11f1_part_0169 q29x11f1_part_0170)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0172 : Tree := (.leaf [o29x8663])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0173 : Tree := (.leaf [o29x8609,o29x8792])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0174 : Tree := (.leaf [o29x8609])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0175 : Tree := (.leaf [o29x10003,o29x8609])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0176 : Tree := (.split [o29x9771, o29x8421, o29x10021,
    o29x8607, o29x8573, o29x8472, o29x8694, o29x8682,
   o29x10125] q29x11f1_part_0172 q29x11f1_part_0173 q29x11f1_part_0174 q29x11f1_part_0175)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0177 : Tree := (.leaf [o29x9771, o29x9894,
   o29x8421, o29x8663, o29x8694, o29x9923, o29x9930])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0178 : Tree := (.leaf
    [o29x10003,o29x9771,o29x9984,o29x8478])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0179 : Tree := (.leaf
    [o29x10003,o29x9771,o29x8609,o29x9923])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0180 : Tree := (.leaf
    [o29x9984,o29x8478,o29x8525,o29x9923,o29x9975])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0181 : Tree := (.split [o29x10053, o29x10021, o29x8541,
    o29x8464, o29x8472] q29x11f1_part_0177 q29x11f1_part_0178 q29x11f1_part_0179 q29x11f1_part_0180)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0182 : Tree := (.split [o29x9959, o29x8491,
   o29x9866, o29x8397, o29x8422, o29x10035, o29x9775, o29x10020, o29x8684, o29x8690, o29x8517,
   o29x8456, o29x8426, o29x9901, o29x8463, o29x8529, o29x8550, o29x9871, o29x10122, o29x8448,
   o29x8600, o29x9906, o29x8619, o29x9874, o29x8874, o29x9944, o29x8570, o29x8435, o29x9996,
   o29x10002, o29x8870, o29x10123, o29x8691, o29x10022, o29x10124, o29x8620, o29x9925, o29x10017]
    q29x11f1_part_0166 q29x11f1_part_0171 q29x11f1_part_0176 q29x11f1_part_0181)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0183 : Tree := (.leaf [o29x8422, o29x9901])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0185 : Tree := (.leaf [o29x8422])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0186 : Tree := (.leaf [o29x8422,o29x9901])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0187 : Tree := (.split [o29x9959, o29x8619]
    q29x11f1_part_0183 q29x11f1_part_0184 q29x11f1_part_0185 q29x11f1_part_0186)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0188 : Tree := (.leaf [o29x9959])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0189 : Tree := (.leaf [o29x9959])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0190 : Tree := (.leaf [o29x9959])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0191 : Tree := (.leaf [o29x8506,o29x8529,o29x8413,o29x8565])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0192 : Tree := (.split [o29x8554, o29x10068, o29x8574,
    o29x8517, o29x10107, o29x10097, o29x8721, o29x8528,
   o29x8463, o29x9942, o29x10129, o29x10130, o29x8725, o29x8824] q29x11f1_part_0188
    q29x11f1_part_0189 q29x11f1_part_0190 q29x11f1_part_0191)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0193 : Tree := (.leaf [o29x8619])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0194 : Tree := (.leaf [o29x8824])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0195 : Tree := (.leaf [o29x8619,o29x8824])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0196 : Tree := (.leaf [o29x8619,o29x8824])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0197 : Tree := (.split [o29x9959] q29x11f1_part_0193
    q29x11f1_part_0194 q29x11f1_part_0195 q29x11f1_part_0196)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0198 : Tree := (.leaf [o29x9996])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0199 : Tree := (.leaf [o29x8554,o29x8506,o29x8824])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0200 : Tree := (.leaf [o29x9959,o29x8824])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0201 : Tree := (.leaf [o29x8554,o29x8506,o29x8824])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0202 : Tree := (.split
    [o29x8444,o29x9901,o29x9942,o29x10106,o29x10072,o29x8725] q29x11f1_part_0198 q29x11f1_part_0199
    q29x11f1_part_0200 q29x11f1_part_0201)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0203 : Tree := (.split [o29x8491, o29x10003, o29x9984,
    o29x8478, o29x9866, o29x8397, o29x10035, o29x10020,
   o29x8684, o29x10021, o29x8573, o29x10070, o29x10126, o29x9991, o29x10054, o29x8559, o29x8609,
   o29x8494, o29x8550, o29x9992, o29x8500, o29x10056, o29x10071, o29x9906, o29x8532, o29x8570,
   o29x8519, o29x10127, o29x10105, o29x10128, o29x8562, o29x8475, o29x10103, o29x8497, o29x10017]
    q29x11f1_part_0187 q29x11f1_part_0192 q29x11f1_part_0197 q29x11f1_part_0202)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0204 : Tree := (.leaf [o29x9866, o29x8617])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0205 : Tree := (.leaf [o29x8478,o29x9866,o29x8525,o29x8784])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0206 : Tree := (.leaf [o29x8617,o29x8723])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0207 : Tree := (.leaf [o29x8478,o29x9866,o29x8870,o29x8784])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0208 : Tree := (.split [o29x9771, o29x8421, o29x8422,
    o29x10131, o29x8456, o29x8607, o29x8448, o29x10132,
   o29x8621, o29x10133, o29x10124] q29x11f1_part_0204 q29x11f1_part_0205 q29x11f1_part_0206
    q29x11f1_part_0207)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0209 : Tree := (.leaf [o29x10003, o29x8422, o29x8692])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0210 : Tree := (.leaf [o29x10003,o29x9991])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0211 : Tree := (.leaf [o29x8607,o29x8692])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0212 : Tree := (.leaf [o29x10003,o29x8422,o29x9991])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0213 : Tree := (.split [o29x9984, o29x8478, o29x8421,
    o29x10131, o29x8456, o29x8525, o29x8784, o29x10134] q29x11f1_part_0209 q29x11f1_part_0210
    q29x11f1_part_0211 q29x11f1_part_0212)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0214 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0217 : Tree := (.leaf [o29x8525])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0218 : Tree := (.split [o29x9771, o29x8478, o29x8421,
    o29x8422, o29x10131, o29x8456, o29x8607, o29x8622,
   o29x8784, o29x10134] q29x11f1_part_0214 q29x11f1_part_0215 q29x11f1_part_0216 q29x11f1_part_0217)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0219 : Tree := (.leaf [o29x9771,o29x9984])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0220 : Tree := (.leaf [o29x9984])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0221 : Tree := (.leaf [o29x9771,o29x9984])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0222 : Tree := (.leaf [o29x9984,o29x9901,o29x10124])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0223 : Tree := (.split
    [o29x10003,o29x8478,o29x8422,o29x10106] q29x11f1_part_0219 q29x11f1_part_0220 q29x11f1_part_0221
    q29x11f1_part_0222)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0224 : Tree := (.split [o29x9959, o29x8491, o29x8397,
    o29x10035, o29x9775, o29x10020, o29x8574, o29x8555,
   o29x8684, o29x10021, o29x8517, o29x8573, o29x8611, o29x10054, o29x8426, o29x8529, o29x8609,
   o29x10122, o29x10056, o29x9906, o29x8619, o29x9944, o29x8568, o29x8612, o29x9996, o29x10127,
   o29x10002, o29x10123, o29x8685, o29x8694, o29x10128, o29x8691, o29x9925, o29x10017, o29x10125]
    q29x11f1_part_0208 q29x11f1_part_0213 q29x11f1_part_0218 q29x11f1_part_0223)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0225 : Tree := (.leaf [o29x9959, o29x8464, o29x9983,
    o29x10022])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0226 : Tree := (.leaf [o29x8491,o29x8519])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0227 : Tree := (.leaf [o29x9959,o29x8491])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0228 : Tree := (.leaf [o29x8464,o29x9988,o29x8519,o29x8797])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0229 : Tree := (.split [o29x8422, o29x10015,
   o29x8426, o29x8609, o29x8511, o29x10009, o29x10019, o29x8437, o29x9925, o29x10017, o29x8419]
    q29x11f1_part_0225 q29x11f1_part_0226 q29x11f1_part_0227 q29x11f1_part_0228)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0230 : Tree := (.leaf [o29x8479])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0231 : Tree := (.leaf [o29x10072])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0232 : Tree := (.leaf [o29x8479])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0233 : Tree := (.leaf [o29x8479])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0234 : Tree := (.split
    [o29x8491,o29x8684,o29x10070,o29x10015,o29x8494,o29x8519,o29x8497] q29x11f1_part_0230
    q29x11f1_part_0231 q29x11f1_part_0232 q29x11f1_part_0233)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0235 : Tree := (.leaf
    [o29x9959,o29x8491,o29x8422,o29x10035,o29x8494,o29x10017])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0236 : Tree := (.leaf [o29x10009,o29x8797])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0237 : Tree := (.leaf [o29x8797])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0238 : Tree := (.leaf [o29x10009])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0239 : Tree := (.leaf [o29x8797])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0240 : Tree := (.split
    [o29x8491,o29x8479,o29x8494,o29x8519,o29x8497,o29x10017] q29x11f1_part_0236 q29x11f1_part_0237
    q29x11f1_part_0238 q29x11f1_part_0239)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0241 : Tree := (.split [o29x10003, o29x8444, o29x9984,
    o29x8478, o29x9866, o29x8397, o29x10053, o29x9985,
   o29x10021, o29x9991, o29x9901, o29x8463, o29x8529, o29x9870, o29x9942, o29x8500, o29x10056,
   o29x8531, o29x8532, o29x8619, o29x9874, o29x8483, o29x8570, o29x10106, o29x9996, o29x8476,
   o29x8792, o29x8457, o29x8922, o29x8475, o29x10124, o29x8623] q29x11f1_part_0229
    q29x11f1_part_0234 q29x11f1_part_0235 q29x11f1_part_0240)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0242 : Tree := (.split [o29x9931, o29x8498, o29x8477,
    o29x9896, o29x9897, o29x9965, o29x8425, o29x8503,
   o29x8584, o29x10018, o29x8462, o29x9967, o29x8492, o29x8585, o29x10036, o29x8586, o29x8499,
   o29x8428, o29x10115, o29x8482, o29x9872, o29x9977, o29x10116, o29x8589, o29x9904, o29x8518,
   o29x10117, o29x8516, o29x9987, o29x8719, o29x8484, o29x8405, o29x9946, o29x8501, o29x8408,
   o29x8591, o29x10102, o29x10058, o29x10118, o29x8592, o29x10010, o29x8625, o29x9955, o29x9970,
   o29x10008, o29x10119, o29x8594, o29x8595, o29x10120, o29x10073, o29x8653, o29x10084,
   o29x10089, o29x8596, o29x8564, o29x8416, o29x10067, o29x8597, o29x10023, o29x10031, o29x8598,
   o29x9929, o29x8599, o29x10001, o29x10121, o29x9976, o29x9893] q29x11f1_part_0182
    q29x11f1_part_0203 q29x11f1_part_0224 q29x11f1_part_0241)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0243 : Tree := (.leaf [o29x9837])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0244 : Tree := (.leaf [o29x8526,o29x9837,o29x8656])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0245 : Tree := (.leaf [o29x8424,o29x8526,o29x9837])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0246 : Tree := (.leaf [o29x8526,o29x9837,o29x8656])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0247 : Tree := (.split [o29x8637, o29x9894, o29x8421,
    o29x10048, o29x9870, o29x9905, o29x8638, o29x8869, o29x8599] q29x11f1_part_0243
    q29x11f1_part_0244 q29x11f1_part_0245 q29x11f1_part_0246)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0248 : Tree := (.leaf [o29x9905])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0249 : Tree := (.leaf [o29x8478])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0250 : Tree := (.leaf [o29x8478])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0251 : Tree := (.leaf [o29x9905])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0252 : Tree := (.split
    [o29x8491,o29x9984,o29x9894,o29x9985,o29x10099] q29x11f1_part_0248 q29x11f1_part_0249
    q29x11f1_part_0250 q29x11f1_part_0251)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0253 : Tree := (.leaf [o29x8637, o29x9894, o29x8421,
   o29x10048, o29x10143, o29x8869, o29x8599])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0254 : Tree := (.leaf [o29x8491,o29x8637,o29x9984,o29x8478])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0255 : Tree := (.leaf
    [o29x9984,o29x8478,o29x9987,o29x8869,o29x8623])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0256 : Tree := (.leaf
    [o29x8491,o29x8637,o29x10099,o29x8869])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0257 : Tree := (.split [o29x8424, o29x8526, o29x9797,
    o29x9870, o29x9905] q29x11f1_part_0253 q29x11f1_part_0254 q29x11f1_part_0255 q29x11f1_part_0256)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0258 : Tree := (.leaf [o29x10048])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0259 : Tree := (.leaf [o29x10099,o29x10145])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0260 : Tree := (.leaf [o29x8491,o29x10099])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0261 : Tree := (.leaf [o29x10099])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0262 : Tree := (.split [o29x8637, o29x9894, o29x8526,
    o29x10110, o29x9837, o29x9905, o29x8638, o29x10144,
   o29x8656] q29x11f1_part_0258 q29x11f1_part_0259 q29x11f1_part_0260 q29x11f1_part_0261)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0263 : Tree := (.split [o29x8460, o29x10003, o29x9866,
   o29x8397, o29x8297, o29x9895, o29x8258, o29x8326, o29x10052, o29x9867, o29x10049, o29x9804,
   o29x10140, o29x8400, o29x9845, o29x8428, o29x9969, o29x9942, o29x10141, o29x8431, o29x9943,
   o29x8401, o29x10005, o29x10041, o29x10142, o29x8763, o29x10074, o29x8487, o29x9912, o29x8689,
   o29x10050, o29x8687, o29x9921, o29x8505, o29x8497, o29x10029, o29x8471, o29x10047]
    q29x11f1_part_0247 q29x11f1_part_0252 q29x11f1_part_0257 q29x11f1_part_0262)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0264 : Tree := (.leaf [o29x9895, o29x8428])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0265 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0266 : Tree := (.leaf [o29x9895,o29x8428])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0267 : Tree := (.leaf [o29x9895])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0268 : Tree := (.split [o29x8460, o29x9943]
    q29x11f1_part_0264 q29x11f1_part_0265 q29x11f1_part_0266 q29x11f1_part_0267)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0269 : Tree := (.leaf [o29x8460])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0270 : Tree := (.leaf [o29x8460])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0271 : Tree := (.leaf
    [o29x10018,o29x9942,o29x9883,o29x10109])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0272 : Tree := (.leaf [o29x8460])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0273 : Tree := (.split [o29x8554, o29x10068, o29x10090,
    o29x10049, o29x8581, o29x10147, o29x8380, o29x10054,
   o29x8529, o29x9969, o29x8928, o29x9881, o29x10072, o29x8776] q29x11f1_part_0269
    q29x11f1_part_0270 q29x11f1_part_0271 q29x11f1_part_0272)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0274 : Tree := (.leaf [o29x8487])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0275 : Tree := (.leaf [o29x10068,o29x10018,o29x10072])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0276 : Tree := (.leaf [o29x10068,o29x10018,o29x10072])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0277 : Tree := (.leaf [o29x8460,o29x10072])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0278 : Tree := (.split
    [o29x9931,o29x8529,o29x8428,o29x8648,o29x9881,o29x8824] q29x11f1_part_0274 q29x11f1_part_0275
    q29x11f1_part_0276 q29x11f1_part_0277)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0279 : Tree := (.leaf [o29x9943])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0280 : Tree := (.leaf [o29x10072])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0281 : Tree := (.leaf [o29x9943,o29x10072])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0282 : Tree := (.leaf [o29x9943,o29x10072])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0283 : Tree := (.split [o29x8460] q29x11f1_part_0279
    q29x11f1_part_0280 q29x11f1_part_0281 q29x11f1_part_0282)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0284 : Tree := (.split [o29x8491, o29x10003, o29x9984,
    o29x8478, o29x9866, o29x8397, o29x8297, o29x8326,
   o29x10052, o29x9985, o29x10110, o29x10146, o29x8622, o29x8481, o29x8528, o29x10055, o29x10140,
   o29x10012, o29x10099, o29x8560, o29x8431, o29x10056, o29x8531, o29x10005, o29x8532, o29x10065,
   o29x10074, o29x8613, o29x10081, o29x8569, o29x9998, o29x10114, o29x8639, o29x8497, o29x10017]
    q29x11f1_part_0268 q29x11f1_part_0273 q29x11f1_part_0278 q29x11f1_part_0283)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0285 : Tree := (.leaf [o29x8460, o29x9797, o29x8387,
    o29x10029])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0286 : Tree := (.leaf [o29x10003,o29x10065])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0287 : Tree := (.leaf
    [o29x9797,o29x10065,o29x8547,o29x9970])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0288 : Tree := (.leaf [o29x8460,o29x10003])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0289 : Tree := (.split [o29x9895, o29x8490,
   o29x9845, o29x10099, o29x9935, o29x8621, o29x8774, o29x9913, o29x8505, o29x8497, o29x9892]
    q29x11f1_part_0285 q29x11f1_part_0286 q29x11f1_part_0287 q29x11f1_part_0288)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0290 : Tree := (.leaf [o29x10149])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0291 : Tree := (.leaf [o29x8824])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0292 : Tree := (.leaf [o29x10149])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0293 : Tree := (.leaf [o29x10149])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0294 : Tree := (.split
    [o29x10003,o29x10052,o29x8490,o29x8576,o29x10055,o29x10065,o29x8497] q29x11f1_part_0290
    q29x11f1_part_0291 q29x11f1_part_0292 q29x11f1_part_0293)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0295 : Tree := (.leaf [o29x8621,o29x9970])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0296 : Tree := (.leaf [o29x9970])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0297 : Tree := (.leaf [o29x9970])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0298 : Tree := (.leaf [o29x8621])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0299 : Tree := (.split
    [o29x10003,o29x10149,o29x10055,o29x10065,o29x8497,o29x10017] q29x11f1_part_0295
    q29x11f1_part_0296 q29x11f1_part_0297 q29x11f1_part_0298)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0300 : Tree := (.leaf
    [o29x8460,o29x10003,o29x8297,o29x9895,o29x10055,o29x8497])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0301 : Tree := (.split [o29x8491, o29x9931, o29x9984,
    o29x8478, o29x9866, o29x8397, o29x8424, o29x9985,
   o29x8480, o29x8481, o29x8541, o29x8529, o29x8428, o29x9969, o29x9942, o29x9992, o29x9943,
   o29x10056, o29x8401, o29x10005, o29x8532, o29x9994, o29x8648, o29x10074, o29x8487, o29x10148,
   o29x9998, o29x10145, o29x10000, o29x9888, o29x8471, o29x9975] q29x11f1_part_0289
    q29x11f1_part_0294 q29x11f1_part_0299 q29x11f1_part_0300)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0302 : Tree := (.leaf [o29x8397, o29x9838])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0303 : Tree := (.leaf
    [o29x9984,o29x8397,o29x9987,o29x10151])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0304 : Tree := (.leaf
    [o29x9984,o29x8397,o29x10050,o29x10151])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0305 : Tree := (.leaf [o29x9838,o29x10152])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0306 : Tree := (.split [o29x8637, o29x9894, o29x9895,
    o29x8658, o29x9804, o29x9837, o29x10041, o29x8407,
   o29x8660, o29x10009, o29x8471] q29x11f1_part_0302 q29x11f1_part_0303 q29x11f1_part_0304
    q29x11f1_part_0305)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0307 : Tree := (.leaf [o29x8491, o29x9895, o29x10153])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0308 : Tree := (.leaf [o29x8491,o29x8481])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0309 : Tree := (.leaf [o29x8491,o29x9895,o29x8481])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0310 : Tree := (.leaf [o29x9837,o29x10153])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0311 : Tree := (.split [o29x9984, o29x8478, o29x9894,
    o29x8658, o29x9804, o29x9987, o29x10151, o29x8661] q29x11f1_part_0307 q29x11f1_part_0308
    q29x11f1_part_0309 q29x11f1_part_0310)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0312 : Tree := (.leaf [o29x8637,o29x8478])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0313 : Tree := (.leaf [o29x8478])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0314 : Tree := (.leaf [o29x8478,o29x8428,o29x8471])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0315 : Tree := (.leaf [o29x8637,o29x8478])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0316 : Tree := (.split [o29x8491,o29x9984,o29x9895,o29x8648]
    q29x11f1_part_0312 q29x11f1_part_0313 q29x11f1_part_0314 q29x11f1_part_0315)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0317 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0318 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0319 : Tree := (.leaf [o29x9987])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0320 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0321 : Tree := (.split [o29x8637, o29x9984, o29x9894,
    o29x9895, o29x8658, o29x9804, o29x9837, o29x10126,
   o29x10151, o29x8661] q29x11f1_part_0317 q29x11f1_part_0318 q29x11f1_part_0319 q29x11f1_part_0320)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0322 : Tree := (.split [o29x8460, o29x10003, o29x9866,
    o29x8297, o29x8258, o29x10090, o29x8326, o29x10076,
   o29x10052, o29x8526, o29x10049, o29x10110, o29x10146, o29x8528, o29x9845, o29x9942, o29x10099,
   o29x8431, o29x9943, o29x10005, o29x8532, o29x8763, o29x10113, o29x8487, o29x8613, o29x10150,
   o29x8689, o29x8687, o29x10114, o29x8638, o29x8639, o29x9921, o29x8505, o29x8497, o29x8656]
    q29x11f1_part_0306 q29x11f1_part_0311 q29x11f1_part_0316 q29x11f1_part_0321)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0323 : Tree := (.split [o29x9990, o29x8444, o29x10011,
    o29x8423, o29x8540, o29x8546, o29x9898, o29x10069,
   o29x9966, o29x8506, o29x8462, o29x9967, o29x9986, o29x10135, o29x8493, o29x9901, o29x9962,
   o29x8587, o29x10063, o29x8430, o29x10024, o29x10064, o29x8402, o29x8520, o29x8590, o29x10006,
   o29x10025, o29x8552, o29x9995, o29x8525, o29x8465, o29x10136, o29x9979, o29x9879, o29x8474,
   o29x10013, o29x8453, o29x10137, o29x10118, o29x8625, o29x10042, o29x8522, o29x8626, o29x8578,
   o29x9915, o29x10138, o29x10028, o29x10007, o29x8627, o29x8628, o29x9884, o29x8488, o29x8797,
   o29x8563, o29x9973, o29x8415, o29x8630, o29x8548, o29x9924, o29x8631, o29x10139, o29x8632,
   o29x9890, o29x9974, o29x8634, o29x9930, o29x8635] q29x11f1_part_0263 q29x11f1_part_0284
    q29x11f1_part_0301 q29x11f1_part_0322)
/-- Generated certificate helper. -/
noncomputable def q29x11f1_part_0324 : Tree := (.split [] q29x11f1_part_0084
    q29x11f1_part_0161 q29x11f1_part_0242 q29x11f1_part_0323)

/-- Generated certificate tree. -/
noncomputable def q29x11f1 : Tree := q29x11f1_part_0324
theorem okq29x11f1 : (covered 29 dirs29 (5, 3, 3) (-1, 0, 0) (0, 1, 1) q29x11f1 |||
  (sunMask% [
      "100000480da02009a02z36/8022004000000880800004z32/2011010000000009808z34/800003",
      "010000000202004z11/2z29/200001801081z13/4002z25/1z14/2z33/815002000000002z35/8",
      "01000010020001004z47/80800400c406z38/60808z24/1z137/20000000108z18/1002z13/8z2",
      "14/8z78/8z14/1z14/8z59/1a8z41/ae0007z14/c004z53/12004z26/14408220000000408z11/",
      "2z71/58008000000000200200000004001z38/10cz34/ez17/1840084z98/a20001z52/40002z1",
      "9/119a080000001341z15/400400040000000041041000008z51/2z11/42z13/8008z11/8z214/",
      "8z172/100082000500000004208z18/8z16/8z32/11202z32/911z16/44400000008022z11/800",
      "000002z44/8081000000013028z15/808z13/28z14/1z20/47002z31/2z18/400421040008z55/",
      "8z27/8z13/4z58/2044z10/2az34/a000000060000004z88/a204000200000204z11/1z65/1200",
      "042c0040000000003001000020000008z38/4ez39/788z15/620044001z82/bz21/8z56/240000",
      "14500088000003000014008000000a0000000300200000801z24/2z23/81440400000000aa064z",
      "30/220640001c040000008008032z64/25000850008000000000400200000004z49/54z46/a000",
      "00004z52/2z10/251048z16/14402000000000110080000201z12/4z10/2z37/1a004z26/14008",
      "200400000008z42/8b01z32/7808cz14/e2200020404601180000000004z28/1z34/1b044z10/5",
      "8020c01000008020008z14/1z24/38z52/30001z104/2z60/6a01z39/2a0105008000020100000",
      "02z55/688z28/51000880000001z80/9600016z12/180000001z45/270008z35/3800400000000",
      "0600120010002z43/80000008z32/d00000000280004z51/2011a0000328z45/34009000280000",
      "01001a00005008z14/20cz11/418z26/1418z38/208000060000000004z25/2804z55/28000004",
      "08z252/c4z69/6004001z23/1044z10/822z35/2888z23/4440000200000008z267/8800000000",
      "200002000000001z59/250az20/1008z12/42800000009z14/4004z64/32304z10/1030608c180",
      "00000000c1z10/104018000000001z48/c28220000029411128020000050040000000080200001",
      "1z12/2z19/4894z27/894z13/1z11/1200040000000002z64/1028z13/28z25/4z32/1c00a0010",
      "008008014000004z92/211101800000008a80cz22/4006z13/5018000202000004z12/20000000",
      "2z44/8400204z47/2z25/c1402z29/8280005z23/80000000az14/2000048z27/20012z28/8240",
      "00000001800000000100001z11/8z508/8z59/38bz36/404008b0005z14/4z68/82z17/14c0026",
      "0000000c0000000008z75/48z12/2z43/100000000208802z25/1c812z19/190049004z12/1z13",
      "/1z69/820001z51/840800050az15/10az10/4z503/2z21/30008z26/2z34/8z22/312028z24/1",
      "100280d014z14/140504040000002z19/8z12/100088z37/8008802088z10/88z10/41z15/2z23",
      "/8a802z26/a8z18/a0000000100000000024z93/4z50/40000000010482z34/1528800000a0000",
      "0004820000104000000020001z74/22z11/2z85/ac40000800000031000000220008z39/1474z2",
      "7/404000000003az16/60004z86/3z21/8z29/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
