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


/-- Subdivision tree `q29x11f5` for the tripleq29x11face5 case. -/
noncomputable def q29x11f5_part_0000 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0001 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0002 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0003 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0004 : Tree := (.leaf [o29x9899,o29x8547,o29x8519])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0005 : Tree := (.leaf [o29x9899,o29x8519,o29x8891])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0006 : Tree := (.split [o29x8710, o29x9834, o29x9741,
    o29x8426, o29x8273, o29x8568, o29x9934, o29x8679, o29x8897,
   o29x10162, o29x10123, o29x10098, o29x10206, o29x10197] q29x11f5_part_0002 q29x11f5_part_0003
    q29x11f5_part_0004 q29x11f5_part_0005)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0007 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0008 : Tree := (.leaf [o29x8710, o29x8491, o29x9771,
    o29x9834, o29x9741, o29x8679])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0009 : Tree := (.leaf
    [o29x9834,o29x8556,o29x8897,o29x8890,o29x10197,o29x8891])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0010 : Tree := (.leaf [o29x8491,o29x9771,o29x9834,o29x8685])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0011 : Tree := (.leaf
    [o29x8491,o29x9771,o29x8556,o29x10056,o29x8685,o29x8890,o29x10298,o29x8891])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0012 : Tree := (.split [o29x8255, o29x8256, o29x8397,
    o29x9899, o29x10015, o29x10054, o29x8426, o29x8600,
   o29x9856, o29x8568, o29x8547, o29x9934, o29x8519, o29x8925, o29x9880, o29x10209, o29x10123,
   o29x10098, o29x10206] q29x11f5_part_0008 q29x11f5_part_0009 q29x11f5_part_0010
    q29x11f5_part_0011)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0013 : Tree := (.leaf [o29x9834, o29x8255,
   o29x8397, o29x8426, o29x9799, o29x8369, o29x8897, o29x10206])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0014 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0015 : Tree := (.leaf
    [o29x8491,o29x8255,o29x8397,o29x8426,o29x8400,o29x8685])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0016 : Tree := (.leaf
    [o29x8491,o29x8255,o29x8397,o29x10021,o29x8426,o29x8685])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0017 : Tree := (.split [o29x8556, o29x10107, o29x10015,
    o29x10054, o29x10309, o29x8575, o29x10056, o29x8483,
   o29x10168, o29x8782, o29x8568, o29x8519, o29x8925, o29x9880, o29x10123, o29x10098, o29x10326,
   o29x8890, o29x10298, o29x8891, o29x8892, o29x8899, o29x8893] q29x11f5_part_0013
    q29x11f5_part_0014 q29x11f5_part_0015 q29x11f5_part_0016)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0018 : Tree := (.split [o29x10020, o29x8574, o29x9776,
    o29x8555, o29x9779, o29x8517, o29x10131, o29x8607,
   o29x10155, o29x8266, o29x10183, o29x9903, o29x8482, o29x10004, o29x8500, o29x8667, o29x8603,
   o29x8589, o29x10367, o29x10175, o29x8617, o29x10117, o29x9983, o29x9933, o29x8730, o29x9944,
   o29x10368, o29x8484, o29x8692, o29x8485, o29x8612, o29x8276, o29x10130, o29x10231, o29x9811,
   o29x10177, o29x8290, o29x10104, o29x8467, o29x9818, o29x8888, o29x8843, o29x8468, o29x9832,
   o29x8722, o29x8686, o29x9791, o29x8699, o29x10223, o29x10369, o29x8700, o29x8620, o29x10370,
   o29x8702, o29x9956, o29x9766, o29x8709, o29x10222, o29x10371, o29x10372, o29x9770]
    q29x11f5_part_0006 q29x11f5_part_0007 q29x11f5_part_0012 q29x11f5_part_0017)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0019 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0020 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0021 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0022 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0023 : Tree := (.leaf [o29x8397, o29x9776, o29x8684,
    o29x10021, o29x8607, o29x10015, o29x10368, o29x8519,
   o29x8925, o29x8784, o29x8697, o29x9791, o29x9919, o29x10372, o29x9770])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0024 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0025 : Tree := (.split [o29x8554, o29x8574, o29x9779,
    o29x10131, o29x10173, o29x9954, o29x8463, o29x9903,
   o29x10122, o29x10056, o29x8617, o29x9983, o29x10168, o29x10161, o29x8484, o29x8568, o29x8692,
   o29x8612, o29x8276, o29x10130, o29x9997, o29x9811, o29x10177, o29x8290, o29x8467, o29x9818,
   o29x9914, o29x8843, o29x10098, o29x10377, o29x10163, o29x10128, o29x8722, o29x10298, o29x9790,
   o29x8731, o29x8914, o29x10370, o29x9766, o29x8732, o29x10378] q29x11f5_part_0021
    q29x11f5_part_0022 q29x11f5_part_0023 q29x11f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0026 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0027 : Tree := (.split [o29x8555, o29x8556, o29x8517,
    o29x10107, o29x8819, o29x9850, o29x10292, o29x10054,
   o29x10309, o29x8575, o29x8895, o29x8801, o29x8482, o29x8667, o29x8603, o29x10167, o29x10367,
   o29x10175, o29x10117, o29x8369, o29x9933, o29x8730, o29x8782, o29x9944, o29x8273, o29x8511,
   o29x8818, o29x10231, o29x9833, o29x8897, o29x8888, o29x8561, o29x8468, o29x10326, o29x10373,
   o29x8890, o29x10374, o29x8891, o29x10299, o29x8929, o29x10223, o29x10067, o29x10109,
   o29x10375, o29x8709, o29x10222, o29x8899, o29x10376, o29x8893] q29x11f5_part_0019
    q29x11f5_part_0020 q29x11f5_part_0025 q29x11f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0028 : Tree := (.split [o29x9959, o29x8304, o29x8492,
    o29x8872, o29x10070, o29x10219, o29x10036,
    o29x10220, o29x10221, o29x10217, o29x10191, o29x8609, o29x8618, o29x8550, o29x10194,
    o29x8363, o29x10071, o29x8874, o29x9800, o29x8920, o29x10195, o29x8877, o29x10192, o29x10359,
    o29x8878, o29x10092, o29x10185, o29x10178, o29x10235, o29x8743, o29x10360, o29x8319,
    o29x8744, o29x8881, o29x8682, o29x10320, o29x8729, o29x9863, o29x10361, o29x8885, o29x8566,
    o29x10362, o29x10363, o29x10364, o29x10365, o29x8703, o29x10366, o29x9864, o29x10121,
    o29x8723, o29x10125] q29x11f5_part_0000 q29x11f5_part_0001 q29x11f5_part_0018
    q29x11f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0029 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0030 : Tree := (.leaf [o29x9899, o29x10221, o29x8845,
   o29x10365, o29x10121])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0031 : Tree := (.leaf
    [o29x9899,o29x10221,o29x10309,o29x10368,o29x10365,o29x10121])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0032 : Tree := (.leaf
    [o29x9834,o29x9896,o29x8584,o29x9899,o29x9904,o29x8591])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0033 : Tree := (.leaf
    [o29x9896,o29x8503,o29x9904,o29x10365,o29x10121,o29x10290])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0034 : Tree := (.split [o29x9771,
   o29x8255, o29x10020, o29x8304, o29x10155, o29x10219, o29x8266, o29x10183, o29x9877, o29x8276,
   o29x8878, o29x8843, o29x10218, o29x9956, o29x10222] q29x11f5_part_0030 q29x11f5_part_0031
    q29x11f5_part_0032 q29x11f5_part_0033)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0035 : Tree := (.leaf [o29x9771, o29x10020,
   o29x10221, o29x10183, o29x10368, o29x8891, o29x9956])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0036 : Tree := (.leaf
    [o29x8554,o29x10221,o29x9997,o29x8784,o29x8891,o29x10290])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0037 : Tree := (.leaf
    [o29x9771,o29x9775,o29x10020,o29x9896,o29x8622,o29x9904,o29x10290])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0038 : Tree := (.leaf
    [o29x8554,o29x9904,o29x8547,o29x9997,o29x8625,o29x8784,o29x8891])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0039 : Tree := (.split [o29x8255, o29x8304, o29x10155,
    o29x10219, o29x8266, o29x10309, o29x8276, o29x10177,
   o29x8878, o29x8843, o29x8892, o29x10365, o29x10222, o29x10121] q29x11f5_part_0035
    q29x11f5_part_0036 q29x11f5_part_0037 q29x11f5_part_0038)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0040 : Tree := (.leaf [o29x9899,
   o29x8621, o29x8878, o29x10218])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0041 : Tree := (.leaf [o29x8652,o29x10219,o29x8878])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0042 : Tree := (.leaf [o29x8425,o29x9899,o29x8518,o29x8621])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0043 : Tree := (.leaf
    [o29x8425,o29x8622,o29x8518,o29x9996,o29x8878])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0044 : Tree := (.split [o29x9771, o29x8498, o29x8255,
    o29x9775, o29x10020, o29x9896, o29x8584, o29x8266,
   o29x9904, o29x9877, o29x8591, o29x10177, o29x8843, o29x8914, o29x10290] q29x11f5_part_0040
    q29x11f5_part_0041 q29x11f5_part_0042 q29x11f5_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0045 : Tree := (.leaf [o29x9771, o29x8255, o29x8266,
    o29x10177, o29x8843, o29x10222])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0046 : Tree := (.leaf
    [o29x8478,o29x8554,o29x10155,o29x10191,o29x8843])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0047 : Tree := (.leaf
    [o29x8255,o29x8478,o29x8503,o29x10002,o29x8843])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0048 : Tree := (.leaf
    [o29x8478,o29x8554,o29x8503,o29x10096,o29x10002,o29x10008])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0049 : Tree := (.split [o29x8498, o29x9775, o29x10020,
    o29x9896, o29x8652, o29x8622, o29x10219, o29x8587,
   o29x9816, o29x9904, o29x9877, o29x8591, o29x8878, o29x8625, o29x8784, o29x8914, o29x10017,
   o29x10121] q29x11f5_part_0045 q29x11f5_part_0046 q29x11f5_part_0047 q29x11f5_part_0048)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0050 : Tree := (.split [o29x8491, o29x8397, o29x10035,
    o29x9776, o29x8555, o29x10021,
   o29x8556, o29x9779, o29x8492, o29x8607, o29x10036, o29x9954, o29x10220, o29x10217, o29x8609,
   o29x8618, o29x9903, o29x8482, o29x8667, o29x10167, o29x8589, o29x10367, o29x10175, o29x8600,
   o29x10201, o29x8617, o29x9944, o29x9800, o29x8692, o29x8485, o29x8519, o29x8925, o29x10195,
   o29x9811, o29x8290, o29x10104, o29x10123, o29x8685, o29x9955, o29x9914, o29x10206, o29x10178,
   o29x8696, o29x8468, o29x9832, o29x10128, o29x8682, o29x9791, o29x9919, o29x10380, o29x8699,
   o29x8700, o29x10031, o29x10370, o29x10381, o29x10362, o29x8709, o29x10125] q29x11f5_part_0034
    q29x11f5_part_0039 q29x11f5_part_0044 q29x11f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0051 : Tree := (.leaf [o29x8652, o29x8607, o29x10155,
    o29x8276, o29x8843, o29x9919,
   o29x9766])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0052 : Tree := (.leaf
    [o29x8503,o29x10292,o29x8801,o29x8276,o29x10177,o29x8843,o29x9919])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0053 : Tree := (.leaf
    [o29x8652,o29x8607,o29x10155,o29x8587,o29x9904,o29x8276,o29x8843,o29x9919])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0054 : Tree := (.leaf
    [o29x8503,o29x8652,o29x8587,o29x8801,o29x9919,o29x8900])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0055 : Tree := (.split [o29x8491, o29x9779,
   o29x8492, o29x9850, o29x9954, o29x10309, o29x10191, o29x8363, o29x9800, o29x8818, o29x8519,
   o29x8925, o29x9811, o29x8878, o29x8783, o29x8685, o29x8891, o29x9791, o29x10380, o29x8892,
   o29x10290, o29x10378] q29x11f5_part_0051 q29x11f5_part_0052 q29x11f5_part_0053
    q29x11f5_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0056 : Tree := (.leaf [o29x10292, o29x8667, o29x8519,
    o29x8925, o29x9811, o29x8729,
   o29x10378])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0057 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0058 : Tree := (.leaf [o29x8491, o29x10292, o29x9991,
    o29x8587, o29x8519, o29x8925, o29x9811, o29x8685,
   o29x9919, o29x10380, o29x10378])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0059 : Tree := (.leaf
    [o29x8491,o29x8526,o29x9991,o29x8587,o29x10202,o29x8519,o29x9811,o29x8643,o29x8685])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0060 : Tree := (.split [o29x8503, o29x9779, o29x8492,
    o29x9850, o29x10191, o29x8801, o29x8762, o29x8369,
   o29x9800, o29x8818, o29x10192, o29x8878, o29x8783, o29x10008, o29x8891, o29x10299, o29x10382,
   o29x8900, o29x8892] q29x11f5_part_0056 q29x11f5_part_0057 q29x11f5_part_0058 q29x11f5_part_0059)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0061 : Tree := (.leaf [o29x10020, o29x8607, o29x10191,
    o29x8878, o29x10384,
   o29x9791, o29x10380, o29x8700, o29x10370, o29x10017])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0062 : Tree := (.leaf [o29x9850, o29x10191, o29x8801,
    o29x9800, o29x8818, o29x8878, o29x8891, o29x9791,
   o29x10380, o29x8900])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0063 : Tree := (.leaf [o29x10020, o29x8607, o29x10096,
    o29x8878, o29x10002, o29x10384, o29x10008, o29x9791,
   o29x10380, o29x8700, o29x10370, o29x10017])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0064 : Tree := (.leaf
    [o29x10020,o29x9991,o29x10096,o29x8801,o29x10384,o29x10008,o29x8900,o29x10017])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0065 : Tree := (.split [o29x8491, o29x9896, o29x8503,
    o29x9967, o29x9779, o29x8652, o29x8492, o29x9954,
   o29x8587, o29x8499, o29x8519, o29x8925, o29x10137, o29x9811, o29x8625, o29x8685, o29x8696,
   o29x9919, o29x10378, o29x10383] q29x11f5_part_0061 q29x11f5_part_0062 q29x11f5_part_0063
    q29x11f5_part_0064)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0066 : Tree := (.leaf [o29x9779, o29x8652, o29x8492,
    o29x9850, o29x10191, o29x8818, o29x8925, o29x9811, o29x8878,
   o29x9919])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0067 : Tree := (.leaf [o29x8492, o29x9850, o29x8527,
    o29x8528, o29x10191, o29x8818, o29x10202, o29x9811,
   o29x8878, o29x8643, o29x10206])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0068 : Tree := (.leaf [o29x10020, o29x9896, o29x8425,
    o29x9779, o29x8492, o29x10096, o29x8518, o29x10202,
   o29x8925, o29x10014, o29x10017])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0069 : Tree := (.leaf [o29x9896, o29x8425, o29x9850,
    o29x8527, o29x8528, o29x10096, o29x10202, o29x9811,
   o29x10014, o29x9919, o29x10017])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0070 : Tree := (.split [o29x8491, o29x8503, o29x8526,
    o29x9991, o29x8587, o29x8499, o29x8801, o29x8519,
   o29x9879, o29x10137, o29x8824, o29x8783, o29x8685, o29x10008, o29x8900, o29x10378]
    q29x11f5_part_0066 q29x11f5_part_0067 q29x11f5_part_0068 q29x11f5_part_0069)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0071 : Tree := (.split [o29x8498, o29x8478, o29x8397,
    o29x10035, o29x8554, o29x8555, o29x8684, o29x8480,
   o29x8556, o29x10219, o29x10036, o29x10220, o29x10217, o29x8609, o29x8618, o29x10012, o29x8482,
   o29x10167, o29x9853, o29x10330, o29x8928, o29x9997, o29x10104, o29x10010, o29x10230, o29x8784,
   o29x8549, o29x8468, o29x10128, o29x8698, o29x8929, o29x8682, o29x10203, o29x8914, o29x10109,
   o29x8566, o29x10363, o29x8709, o29x8899, o29x10303, o29x10121] q29x11f5_part_0055
    q29x11f5_part_0060 q29x11f5_part_0065 q29x11f5_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0072 : Tree := (.leaf [o29x8619, o29x9800])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0073 : Tree := (.leaf [o29x9800,o29x10104])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0074 : Tree := (.leaf [o29x8619,o29x9800])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0075 : Tree := (.leaf
    [o29x8478,o29x8619,o29x10230,o29x8784])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0076 : Tree := (.split [o29x9771, o29x8255, o29x8556,
    o29x8607, o29x8266, o29x8719, o29x8621, o29x9996, o29x8700,
   o29x8709] q29x11f5_part_0072 q29x11f5_part_0073 q29x11f5_part_0074 q29x11f5_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0077 : Tree := (.leaf [o29x8255])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0079 : Tree := (.leaf [o29x9931])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0080 : Tree := (.leaf [o29x9931])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0081 : Tree := (.split [o29x8478, o29x8556, o29x8607,
    o29x8622, o29x10012, o29x10104, o29x10230, o29x8784,
   o29x8549, o29x8709] q29x11f5_part_0077 q29x11f5_part_0078 q29x11f5_part_0079 q29x11f5_part_0080)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0082 : Tree := (.leaf [o29x8422])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0084 : Tree := (.leaf [o29x8422])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0086 : Tree := (.split [o29x9771, o29x9931, o29x8478,
    o29x9868, o29x8607, o29x8622, o29x10116, o29x8619,
   o29x8784] q29x11f5_part_0082 q29x11f5_part_0083 q29x11f5_part_0084 q29x11f5_part_0085)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0087 : Tree := (.leaf [o29x8556, o29x8619, o29x8692])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0088 : Tree := (.leaf [o29x8556,o29x10104])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0089 : Tree := (.leaf [o29x9965,o29x8619,o29x8692])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0090 : Tree := (.leaf
    [o29x8556,o29x9991,o29x8619,o29x10014])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0091 : Tree := (.split [o29x9931, o29x8478, o29x8607,
    o29x8622, o29x10116, o29x8571, o29x8407, o29x8784] q29x11f5_part_0087 q29x11f5_part_0088
    q29x11f5_part_0089 q29x11f5_part_0090)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0092 : Tree := (.split [o29x8491, o29x8498, o29x8397,
    o29x10035, o29x9775, o29x10020, o29x9896, o29x8425,
   o29x8503, o29x8555, o29x8584, o29x8684, o29x10021, o29x9967, o29x9779, o29x8492, o29x10036,
   o29x8587, o29x8609, o29x8499, o29x8618, o29x8515, o29x10096, o29x8482, o29x9977, o29x9873,
   o29x9904, o29x10175, o29x8518, o29x9906, o29x10040, o29x8617, o29x9877, o29x8519, o29x8591,
   o29x10002, o29x8625, o29x8685, o29x9955, o29x8696, o29x10128, o29x10008, o29x8682, o29x9791,
   o29x8914, o29x9925, o29x10031, o29x10370, o29x10017, o29x10125, o29x10378, o29x10383]
    q29x11f5_part_0076 q29x11f5_part_0081 q29x11f5_part_0086 q29x11f5_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0093 : Tree := (.leaf [o29x8607, o29x10219, o29x10002,
    o29x8696, o29x9791, o29x8700])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0094 : Tree := (.leaf
    [o29x9991,o29x10219,o29x9879,o29x8824,o29x10014,o29x8900])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0095 : Tree := (.leaf
    [o29x9931,o29x8607,o29x9991,o29x9996,o29x9791])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0096 : Tree := (.leaf
    [o29x8399,o29x9991,o29x8528,o29x8779,o29x9879,o29x8824,o29x10014])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0097 : Tree := (.split [o29x8555, o29x9779, o29x8492,
    o29x10220, o29x8618,
   o29x10012, o29x10115, o29x10330, o29x8925, o29x10384, o29x10230, o29x8682, o29x8566, o29x8709,
   o29x10383] q29x11f5_part_0093 q29x11f5_part_0094 q29x11f5_part_0095 q29x11f5_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0098 : Tree := (.leaf [o29x8492, o29x10220, o29x8618,
    o29x10202, o29x8925, o29x10384, o29x10230, o29x8682])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0099 : Tree := (.leaf [o29x10003,o29x8618,o29x10202])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0100 : Tree := (.leaf
    [o29x10003,o29x8492,o29x8618,o29x8925])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0101 : Tree := (.leaf [o29x10003,o29x8492,o29x10272])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0102 : Tree := (.split [o29x8555, o29x8527, o29x9991,
    o29x10219, o29x8528, o29x10012, o29x8801, o29x10330,
   o29x8779, o29x8405, o29x9879, o29x8613, o29x8824, o29x10014, o29x8566, o29x8709]
    q29x11f5_part_0098 q29x11f5_part_0099 q29x11f5_part_0100 q29x11f5_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0103 : Tree := (.leaf [o29x9779, o29x8456, o29x10012,
   o29x10330, o29x9996, o29x10230])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0104 : Tree := (.leaf [o29x10003,o29x10012,o29x8824])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0105 : Tree := (.leaf [o29x10003,o29x8824])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0106 : Tree := (.leaf [o29x10003,o29x10129,o29x8824])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0107 : Tree := (.split [o29x9931, o29x9984, o29x8555,
    o29x8584, o29x8462, o29x8492, o29x9991, o29x10115,
   o29x8719, o29x8405, o29x10014, o29x8682, o29x10383] q29x11f5_part_0103 q29x11f5_part_0104
    q29x11f5_part_0105 q29x11f5_part_0106)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0108 : Tree := (.leaf [o29x10115])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0109 : Tree := (.leaf [o29x10053])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0110 : Tree := (.leaf [o29x10053])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0111 : Tree := (.leaf [o29x10053])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0112 : Tree := (.split [o29x10003, o29x9931, o29x9984,
    o29x8584, o29x8462, o29x8492, o29x9991, o29x10012,
   o29x8405, o29x8824] q29x11f5_part_0108 q29x11f5_part_0109 q29x11f5_part_0110 q29x11f5_part_0111)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0113 : Tree := (.split [o29x8491, o29x8498, o29x8478,
    o29x8397, o29x10035, o29x8554, o29x10068, o29x10020,
   o29x9896, o29x8425, o29x8503, o29x10018, o29x10021, o29x9967, o29x8556, o29x10036, o29x8559,
   o29x8587, o29x8609, o29x8499, o29x10096, o29x8482, o29x8518, o29x8570, o29x8519, o29x8591,
   o29x10137, o29x10104, o29x8625, o29x8685, o29x8784, o29x8549, o29x10008, o29x8914, o29x10017,
   o29x10121, o29x10290, o29x10378] q29x11f5_part_0097 q29x11f5_part_0102 q29x11f5_part_0107
    q29x11f5_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0114 : Tree := (.split [o29x9959, o29x8574, o29x8517,
    o29x10107, o29x10131, o29x8573, o29x8872, o29x8611,
   o29x10054, o29x8463, o29x9958, o29x10122, o29x8603, o29x10056, o29x10071, o29x8483, o29x10168,
   o29x9987, o29x8730, o29x8484, o29x8920, o29x8715, o29x8568, o29x8616, o29x8612, o29x10130,
   o29x10231, o29x10102, o29x10127, o29x8467, o29x8877, o29x10019, o29x8888, o29x10209,
   o29x10098, o29x9970, o29x8695, o29x8921, o29x8551, o29x8890, o29x8722, o29x10298, o29x10379,
   o29x8411, o29x8922, o29x8731, o29x10223, o29x10067, o29x10211, o29x8732, o29x10366, o29x8723,
   o29x8893, o29x10134] q29x11f5_part_0050 q29x11f5_part_0071 q29x11f5_part_0092 q29x11f5_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0115 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0116 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0117 : Tree := (.leaf [o29x8491, o29x8397, o29x10035,
    o29x8526, o29x8492, o29x8528, o29x8587, o29x10079,
   o29x8519, o29x9879, o29x10230, o29x10393, o29x8892])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0118 : Tree := (.leaf
    [o29x10394,o29x8397,o29x8424,o29x8749])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0119 : Tree := (.split [o29x9959,
   o29x8517, o29x10220, o29x10054, o29x8463, o29x8618, o29x9958, o29x10122, o29x8887, o29x8369,
   o29x8806, o29x8928, o29x8818, o29x10231, o29x8878, o29x8643, o29x9970, o29x8695, o29x8549,
   o29x8468, o29x8579, o29x10391, o29x8709, o29x10392] q29x11f5_part_0115 q29x11f5_part_0116
    q29x11f5_part_0117 q29x11f5_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0120 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0121 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0122 : Tree := (.leaf
    [o29x8317,o29x8424,o29x10168,o29x9970,o29x8549])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0123 : Tree := (.leaf
    [o29x9990,o29x8318,o29x8424,o29x9970,o29x8768])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0124 : Tree := (.split [o29x10394, o29x8302, o29x8315,
    o29x8368, o29x9848, o29x8749, o29x8558, o29x8559,
   o29x10079, o29x8378, o29x10194, o29x8369, o29x10395, o29x10313, o29x8907, o29x10396, o29x8908,
   o29x10397] q29x11f5_part_0120 q29x11f5_part_0121 q29x11f5_part_0122 q29x11f5_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0125 : Tree := (.leaf [o29x10035, o29x8499, o29x8618,
    o29x8369, o29x8818, o29x10230, o29x8685, o29x8468])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0126 : Tree := (.leaf
    [o29x8424,o29x8506,o29x8749,o29x8369,o29x8806,o29x8818,o29x8468,o29x8627])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0127 : Tree := (.leaf
    [o29x10035,o29x8424,o29x8425,o29x8499,o29x10096,o29x10137,o29x8685,o29x10060,o29x10017])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0128 : Tree := (.leaf
    [o29x10003,o29x8506,o29x8818,o29x10137,o29x8627,o29x10017])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0129 : Tree := (.split [o29x9959, o29x8491, o29x8397,
    o29x8526, o29x10246, o29x8517, o29x8528, o29x10054,
   o29x8558, o29x8559, o29x8463, o29x8587, o29x10079, o29x10194, o29x10122, o29x8519, o29x9879,
   o29x8613, o29x8625, o29x8643, o29x9970, o29x8695, o29x8549, o29x10393, o29x8709]
    q29x11f5_part_0125 q29x11f5_part_0126 q29x11f5_part_0127 q29x11f5_part_0128)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0130 : Tree := (.leaf [o29x8397, o29x8517, o29x10237,
   o29x8463, o29x10194, o29x10127, o29x8906, o29x8907, o29x10396])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0131 : Tree := (.leaf
    [o29x10394,o29x8302,o29x8315,o29x8318,o29x10194,o29x10396])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0132 : Tree := (.leaf [o29x10003, o29x8397, o29x10053,
    o29x8517, o29x8463, o29x10194, o29x8519, o29x10085,
   o29x8497, o29x10017])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0133 : Tree := (.leaf [o29x10003, o29x10053, o29x10237,
    o29x8518, o29x8519, o29x10098, o29x10085, o29x10086,
   o29x8497, o29x10017, o29x10272])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0134 : Tree := (.split [o29x8491, o29x9990, o29x8368,
    o29x8424, o29x8506, o29x10018, o29x8526, o29x10246,
   o29x8749, o29x8528, o29x8558, o29x8586, o29x8559, o29x10079, o29x8378, o29x9942, o29x8560,
   o29x9906, o29x8806, o29x8818, o29x9970, o29x8695, o29x8549, o29x10393, o29x8627, o29x10060,
   o29x8596, o29x8787, o29x9972, o29x8565, o29x8701] q29x11f5_part_0130 q29x11f5_part_0131
    q29x11f5_part_0132 q29x11f5_part_0133)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0135 : Tree := (.split [o29x10068, o29x10107, o29x8573,
    o29x8872, o29x9850, o29x10097,
   o29x8810, o29x8894, o29x8721, o29x10070, o29x10219, o29x10309, o29x10191, o29x8609, o29x8575,
   o29x9992, o29x10032, o29x10056, o29x10330, o29x10200, o29x8568, o29x10202, o29x10072,
   o29x10104, o29x10010, o29x8764, o29x10286, o29x10387, o29x10196, o29x8890, o29x10298,
   o29x8731, o29x8914, o29x8572, o29x10073, o29x10199, o29x8815, o29x8583, o29x8882, o29x8807,
   o29x8567, o29x10270, o29x8898, o29x10388, o29x8766, o29x10223, o29x10067, o29x10211,
   o29x10389, o29x10363, o29x8899, o29x8623, o29x10121, o29x10390, o29x8646] q29x11f5_part_0119
    q29x11f5_part_0124 q29x11f5_part_0129 q29x11f5_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0136 : Tree := (.leaf [o29x8611,
   o29x8331, o29x10317, o29x10401, o29x8899])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0137 : Tree := (.leaf
    [o29x9990,o29x8331,o29x10295,o29x10317,o29x8899])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0138 : Tree := (.leaf [o29x9990,o29x8899])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0139 : Tree := (.leaf [o29x9990,o29x10317,o29x10086])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0140 : Tree := (.split [o29x10394, o29x8302, o29x8315,
    o29x9848, o29x8318, o29x10291, o29x10324,
   o29x10220, o29x8618, o29x9942, o29x10250, o29x8369, o29x8572, o29x8906] q29x11f5_part_0136
    q29x11f5_part_0137 q29x11f5_part_0138 q29x11f5_part_0139)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0141 : Tree := (.leaf [o29x8331, o29x8572])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0142 : Tree := (.leaf [o29x8331,o29x10325])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0143 : Tree := (.leaf [o29x9990,o29x8572])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0144 : Tree := (.leaf [o29x9990,o29x8572])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0145 : Tree := (.split [o29x10394, o29x8302, o29x8315,
    o29x9848, o29x8318, o29x10291, o29x10147, o29x8314,
   o29x8329, o29x10324, o29x10220, o29x8618, o29x10250, o29x8369, o29x10295, o29x10317,
   o29x10401, o29x8906, o29x10086] q29x11f5_part_0141 q29x11f5_part_0142 q29x11f5_part_0143
    q29x11f5_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0146 : Tree := (.leaf [o29x10394, o29x8302, o29x8315,
    o29x8318, o29x10053, o29x10291, o29x10194, o29x10067,
   o29x8768, o29x8899])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0147 : Tree := (.leaf [o29x10394, o29x8302, o29x8315,
    o29x8318, o29x10053, o29x10291, o29x10220, o29x8618,
   o29x10101, o29x8768])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0148 : Tree := (.leaf [o29x8491, o29x10090, o29x10053,
    o29x8872, o29x8586, o29x10056, o29x9906, o29x10067,
   o29x8497, o29x8701, o29x10272, o29x9976])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0149 : Tree := (.leaf [o29x8491, o29x9984, o29x10090,
    o29x10053, o29x10069, o29x10291, o29x8586, o29x8748,
   o29x8497, o29x10087, o29x9976])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0150 : Tree := (.split [o29x9990, o29x10068, o29x8424,
    o29x10107, o29x10070, o29x8528, o29x8575, o29x9942,
   o29x10032, o29x8495, o29x10093, o29x8715, o29x9911, o29x10072, o29x10104, o29x8695, o29x8890,
   o29x8572, o29x10199, o29x8596, o29x10085, o29x10086, o29x8623, o29x9975, o29x10121]
    q29x11f5_part_0146 q29x11f5_part_0147 q29x11f5_part_0148 q29x11f5_part_0149)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0151 : Tree := (.leaf [o29x10394])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0152 : Tree := (.leaf [o29x10394])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0153 : Tree := (.leaf [o29x10394])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0154 : Tree := (.leaf [o29x10053,o29x10252])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0155 : Tree := (.split [o29x8302, o29x8315, o29x9990,
    o29x8477, o29x9848, o29x8318, o29x8424, o29x10069,
   o29x10291, o29x10220, o29x10054, o29x8618, o29x9942, o29x8522, o29x10080, o29x10101,
   o29x10086, o29x8768, o29x8623, o29x9975] q29x11f5_part_0151 q29x11f5_part_0152 q29x11f5_part_0153
    q29x11f5_part_0154)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0156 : Tree := (.split [o29x8368, o29x10076, o29x8506,
    o29x10018, o29x8526, o29x10246, o29x10077, o29x9850,
   o29x8810, o29x8805, o29x8894, o29x8721, o29x10219, o29x8481, o29x8749, o29x8558, o29x10237,
   o29x8559, o29x10055, o29x10191, o29x8529, o29x10079, o29x8378, o29x8560, o29x8518, o29x10251,
   o29x10398, o29x9854, o29x8887, o29x8782, o29x8806, o29x8818, o29x10200, o29x10304, o29x8360,
   o29x10010, o29x10286, o29x10399, o29x8643, o29x10092, o29x10196, o29x8712, o29x8549,
   o29x10395, o29x8627, o29x10060, o29x10298, o29x10313, o29x10320, o29x8731, o29x8705, o29x8914,
   o29x8917, o29x8815, o29x8582, o29x8563, o29x8583, o29x8787, o29x8807, o29x8908, o29x8391,
   o29x10270, o29x10271, o29x10223, o29x8565, o29x10095, o29x10139, o29x8808, o29x10400,
   o29x10390] q29x11f5_part_0140 q29x11f5_part_0145 q29x11f5_part_0150 q29x11f5_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0157 : Tree := (.leaf [o29x9959, o29x10035,
   o29x8518, o29x10202, o29x8627, o29x8709])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0158 : Tree := (.leaf
    [o29x10053,o29x9850,o29x8560,o29x10202,o29x8627,o29x8882,o29x10085,o29x8497,o29x10272])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0159 : Tree := (.leaf
    [o29x9959,o29x10035,o29x10053,o29x8518,o29x10272])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0160 : Tree := (.leaf [o29x10053, o29x8894, o29x8560,
    o29x8518, o29x10202, o29x8627, o29x8882, o29x10085,
   o29x8497, o29x10272])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0161 : Tree := (.split [o29x8397,
   o29x9896, o29x8425, o29x8517, o29x10107, o29x8810, o29x8721, o29x10219, o29x8463, o29x8499,
   o29x9958, o29x8603, o29x10137, o29x8807, o29x10223, o29x10391] q29x11f5_part_0157
    q29x11f5_part_0158 q29x11f5_part_0159 q29x11f5_part_0160)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0162 : Tree := (.leaf [o29x8397, o29x8749, o29x8787])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0163 : Tree := (.leaf
    [o29x8749,o29x10237,o29x8378,o29x8518,o29x8806,o29x8787])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0164 : Tree := (.leaf
    [o29x8397,o29x9896,o29x8425,o29x8518,o29x8532,o29x8453])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0165 : Tree := (.leaf
    [o29x8749,o29x8530,o29x8518,o29x8453,o29x8748,o29x8563,o29x8787])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0166 : Tree := (.split [o29x10053, o29x10107, o29x8810,
    o29x8894, o29x8721, o29x10219, o29x10079, o29x8560,
   o29x10202, o29x8693, o29x8627, o29x8882, o29x8807, o29x10085, o29x10223, o29x10086, o29x8497,
   o29x10272] q29x11f5_part_0162 q29x11f5_part_0163 q29x11f5_part_0164 q29x11f5_part_0165)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0167 : Tree := (.leaf [o29x9959, o29x9984, o29x8492,
    o29x10219])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0168 : Tree := (.leaf
    [o29x10219,o29x8560,o29x8413,o29x10062])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0169 : Tree := (.leaf
    [o29x10035,o29x8584,o29x8462,o29x8517,o29x8492,o29x8428,o29x8560,o29x8413,o29x10062])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0170 : Tree := (.leaf
    [o29x9984,o29x10035,o29x8462,o29x8492,o29x10219,o29x8560,o29x8413])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0171 : Tree := (.split [o29x8397, o29x10020, o29x9896,
    o29x10053, o29x8425, o29x9967, o29x10107, o29x8721,
   o29x8463, o29x8499, o29x8603, o29x8518, o29x8532, o29x10137, o29x9883, o29x10085, o29x8497,
   o29x10272, o29x10363] q29x11f5_part_0167 q29x11f5_part_0168 q29x11f5_part_0169
    q29x11f5_part_0170)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0172 : Tree := (.leaf [o29x9967, o29x10107, o29x8894,
    o29x8721, o29x9883, o29x8807, o29x10363])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0173 : Tree := (.leaf
    [o29x10107,o29x8894,o29x8721,o29x8748,o29x8563,o29x8807,o29x10363])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0174 : Tree := (.leaf
    [o29x9984,o29x10107,o29x8721,o29x8499,o29x8748,o29x9883,o29x9998])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0175 : Tree := (.leaf
    [o29x9984,o29x8894,o29x10064,o29x8748,o29x10092,o29x9883,o29x8563,o29x8807])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0176 : Tree := (.split [o29x8423, o29x10053, o29x8425,
    o29x10219, o29x8530, o29x8560, o29x8518, o29x8532,
   o29x9909, o29x8453, o29x8693, o29x8627, o29x8413, o29x10085, o29x10086, o29x8497, o29x10062,
   o29x10272] q29x11f5_part_0172 q29x11f5_part_0173 q29x11f5_part_0174 q29x11f5_part_0175)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0177 : Tree := (.split [o29x8491, o29x10003, o29x10068,
    o29x8424, o29x8506, o29x10018, o29x8526, o29x10246,
   o29x8573, o29x8872, o29x10097, o29x9869, o29x8528, o29x8558, o29x8586, o29x8559, o29x8529,
   o29x8609, o29x8575, o29x10096, o29x9942, o29x9992, o29x9873, o29x10032, o29x10056, o29x8495,
   o29x8531, o29x9906, o29x8568, o29x8519, o29x9911, o29x10072, o29x10104, o29x10098, o29x9970,
   o29x10206, o29x8695, o29x8549, o29x8890, o29x10060, o29x8572, o29x10073, o29x10089, o29x9972,
   o29x8567, o29x10067, o29x8565, o29x10211, o29x10232, o29x10017, o29x10402] q29x11f5_part_0161
    q29x11f5_part_0166 q29x11f5_part_0171 q29x11f5_part_0176)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0178 : Tree := (.leaf [o29x10107, o29x8573, o29x8872,
    o29x10237,
   o29x10056, o29x10104, o29x10067])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0179 : Tree := (.leaf
    [o29x10011,o29x10069,o29x10291,o29x10237,o29x10093,o29x10087,o29x10095])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0180 : Tree := (.leaf
    [o29x10107,o29x8573,o29x8872,o29x8530,o29x10056,o29x10104,o29x10098,o29x9970,o29x10067])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0181 : Tree := (.leaf
    [o29x10011,o29x10069,o29x10063,o29x10091,o29x8523,o29x10067,o29x10087,o29x10095])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0182 : Tree := (.split [o29x10090, o29x10097, o29x8810,
    o29x8894, o29x8721,
   o29x8749, o29x8586, o29x8575, o29x9906, o29x8806, o29x8519, o29x10080, o29x10199, o29x8787,
   o29x8567, o29x10223, o29x10094, o29x8701] q29x11f5_part_0178 q29x11f5_part_0179
    q29x11f5_part_0180 q29x11f5_part_0181)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0183 : Tree := (.leaf [o29x8586, o29x10199, o29x10101])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0184 : Tree := (.leaf
    [o29x10220,o29x10191,o29x9998,o29x8523,o29x10088,o29x10101,o29x8768])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0185 : Tree := (.leaf
    [o29x8586,o29x8519,o29x8523,o29x10199])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0186 : Tree := (.leaf
    [o29x8586,o29x8578,o29x8523,o29x10088,o29x10101])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0187 : Tree := (.split [o29x10011, o29x9984, o29x10090,
    o29x10069, o29x10291, o29x8810, o29x8749, o29x8806,
   o29x10093, o29x10304, o29x10091, o29x10080, o29x8917, o29x10223, o29x10094, o29x10087,
   o29x10095] q29x11f5_part_0183 q29x11f5_part_0184 q29x11f5_part_0185 q29x11f5_part_0186)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0188 : Tree := (.leaf [o29x8573, o29x8872, o29x8810,
   o29x8894, o29x8721, o29x8575, o29x10056, o29x10202, o29x10104, o29x10098, o29x8413, o29x8787,
   o29x10087])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0189 : Tree := (.leaf
    [o29x10011,o29x10090,o29x8810,o29x8806,o29x10065,o29x10091,o29x10087])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0190 : Tree := (.leaf [o29x9984, o29x8423, o29x8425,
    o29x8573, o29x8894, o29x8575, o29x10064, o29x8532,
   o29x10065, o29x10104, o29x10098, o29x9883, o29x8413, o29x10087])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0191 : Tree := (.leaf
    [o29x10011,o29x9984,o29x10090,o29x8423,o29x10065,o29x10091,o29x8578,o29x10087])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0192 : Tree := (.split [o29x10097, o29x10078, o29x8586,
    o29x10063, o29x10096, o29x8530, o29x9873, o29x9906,
   o29x8519, o29x10080, o29x8523, o29x8567, o29x10067] q29x11f5_part_0188 q29x11f5_part_0189
    q29x11f5_part_0190 q29x11f5_part_0191)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0193 : Tree := (.leaf [o29x8810,
   o29x10093, o29x10088, o29x10199, o29x10095])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0194 : Tree := (.leaf
    [o29x10291,o29x8810,o29x10093,o29x10304,o29x10088,o29x10101,o29x10095])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0195 : Tree := (.leaf
    [o29x10096,o29x10088,o29x10067,o29x10095])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0196 : Tree := (.leaf [o29x10093,o29x10088,o29x10095])
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0197 : Tree := (.split [o29x10011, o29x9984, o29x10090,
    o29x10069, o29x8586, o29x10063, o29x8806, o29x10065,
   o29x8519, o29x10091, o29x8578, o29x8523, o29x8917, o29x10094, o29x10087] q29x11f5_part_0193
    q29x11f5_part_0194 q29x11f5_part_0195 q29x11f5_part_0196)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0198 : Tree := (.split [o29x8491, o29x10003, o29x10068,
    o29x8424, o29x10053, o29x10076, o29x8506, o29x10018,
   o29x8526, o29x10246, o29x10077, o29x10219, o29x8481, o29x8528, o29x8558, o29x8559, o29x8529,
   o29x10079, o29x9942, o29x8560, o29x9992, o29x8589, o29x8495, o29x8518, o29x8715, o29x9911,
   o29x10072, o29x8748, o29x10092, o29x8695, o29x8549, o29x8627, o29x10060, o29x8572, o29x10073,
   o29x8563, o29x9952, o29x8537, o29x8596, o29x8807, o29x10085, o29x10262, o29x10086, o29x8497,
   o29x10017, o29x10139, o29x10272] q29x11f5_part_0182 q29x11f5_part_0187 q29x11f5_part_0192
    q29x11f5_part_0197)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0199 : Tree := (.split [o29x8498, o29x10308, o29x8478,
    o29x8554, o29x8574, o29x8503, o29x8555, o29x8480,
   o29x8556, o29x8527, o29x8557, o29x10126, o29x9991, o29x10012, o29x8801, o29x10004, o29x10367,
   o29x10071, o29x10280, o29x8730, o29x8779, o29x8931, o29x9946, o29x8616, o29x10130, o29x9997,
   o29x8824, o29x8913, o29x10285, o29x8783, o29x10059, o29x10081, o29x10008, o29x8562, o29x10083,
   o29x10151, o29x10084, o29x8536, o29x8475, o29x10385, o29x8932, o29x8564, o29x8602, o29x8708,
   o29x10306, o29x8885, o29x10109, o29x8566, o29x8933, o29x8934, o29x8657, o29x10001, o29x10303,
   o29x10386, o29x8827] q29x11f5_part_0135 q29x11f5_part_0156 q29x11f5_part_0177 q29x11f5_part_0198)
/-- Generated certificate helper. -/
noncomputable def q29x11f5_part_0200 : Tree := (.split [] q29x11f5_part_0028
    q29x11f5_part_0029 q29x11f5_part_0114 q29x11f5_part_0199)

/-- Generated certificate tree. -/
noncomputable def q29x11f5 : Tree := q29x11f5_part_0200
theorem okq29x11f5 : (covered 29 dirs29 (5, 3, 3) (0, 0, -1) (1, 1, 0) q29x11f5 |||
  (sunMask% [
      "6020008z20/c08a1640ca16011004z30/81204040000000808000040000000081008z134/287a0",
      "0c87a83c00000014002z19/228302001001000200000200006z26/480000400000050300290000",
      "2000000018014z27/20010004z50/80c00620e00600000007003z24/60064004001z21/1008000",
      "48z24/12z67/2z16/800a01z13/200200a002904z49/20380000800001000004z27/4000480000",
      "6z61/28z15/2020008z13/888082008082z17/20008z15/82z22/2z37/88z47/1z58/1024z47/4",
      "8z18/4z131/d222208000000a46401244441000000232008z10/22208z13/88200080000000080",
      "0000002z32/140004640480600000002423z43/2z47/18010110020200c808z27/1z15/8z53/11",
      "8a080000002941z15/640404040808000000041000008z63/62z17/880008z62/801z46/282000",
      "0000004z244/42z41/2z18/8z115/20240000000048z14/8z904/10404480000803z23/20448z2",
      "3/480000022z41/1009z11/242z15/8z69/21z11/8001z23/2z68/1200200000001211z10/8z10",
      "/42200000000011z13/2z45/48448z31/840800000000204z13/800000200000201z38/1z28/cz",
      "24/4z45/1z108/2z36/32z23/1202z21/2z21/40648z32/608z22/208080002z183/18z24/8z82",
      "/3z24/1z45/14z108/80004z34/4z33/8z27/40000001z35/218z10/cz13/8z10/4z10/4z29/32",
      "4z31/90002c000000001a00005008z201/20000000100000004z360/801z35/2088z24/46004z8",
      "91/2000008400341z13/4007820008z33/2z15/811040002z150/8002z40/8z68/100000000820",
      "8z32/208z14/1z15/2000008z21/2022z45/10000000001040002001z150/1z71/80001a4z11/1",
      "08z78/291200400120003c82000108z16/2c20000c2z55/184007204808z225/1z137/4z28/2z4",
      "5/4z104/1000802002z32/8z45/4z44/40a108z14/a108z38/4z77/a4z29/8000004200000008z",
      "139/20048cz15/48cz44/11800000060000008z115/842z77/84z13/8z118/2000008z19/4z843",
      "/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
