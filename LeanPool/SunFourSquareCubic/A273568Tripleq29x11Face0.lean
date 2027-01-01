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


/-- Subdivision tree `q29x11f0` for the tripleq29x11face0 case. -/
noncomputable def q29x11f0_part_0000 : Tree := (.leaf [o29x8456, o29x9804, o29x9805,
    o29x8446])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0001 : Tree := (.leaf [o29x8456,o29x9804])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0002 : Tree := (.leaf [o29x8456,o29x8446])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0003 : Tree := (.leaf [o29x9804,o29x9805])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0004 : Tree := (.split [o29x8304, o29x9796, o29x9797,
    o29x8464, o29x9798,
    o29x8289, o29x9799, o29x8295, o29x8296, o29x9800, o29x9801, o29x8636, o29x8669, o29x8844,
    o29x8299, o29x9802, o29x9803] q29x11f0_part_0000 q29x11f0_part_0001 q29x11f0_part_0002
    q29x11f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0005 : Tree := (.leaf [o29x8456, o29x9804, o29x9801,
    o29x8636,
   o29x8669, o29x9806, o29x8729, o29x9807, o29x8292])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0006 : Tree := (.leaf [o29x8302, o29x9808, o29x9809,
    o29x8303, o29x8456, o29x9804, o29x8307, o29x9810,
   o29x8729, o29x9807])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0007 : Tree := (.leaf
    [o29x8901,o29x8456,o29x8669,o29x9811,o29x9806,o29x8729])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0008 : Tree := (.leaf
    [o29x9812,o29x9804,o29x9801,o29x8636,o29x9807,o29x8292])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0009 : Tree := (.split [o29x8304, o29x9796, o29x9797,
    o29x8464, o29x9798, o29x8289, o29x8295, o29x9800,
   o29x8844, o29x8299, o29x9802, o29x9803] q29x11f0_part_0005 q29x11f0_part_0006 q29x11f0_part_0007
    q29x11f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0010 : Tree := (.leaf [o29x8446, o29x8295, o29x8296,
    o29x9803])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0011 : Tree := (.leaf [o29x8295,o29x8675])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0012 : Tree := (.leaf [o29x8675])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0013 : Tree := (.leaf [o29x8295,o29x9802,o29x9803,o29x8292])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0014 : Tree := (.split [o29x8304, o29x8901, o29x8456,
    o29x9796, o29x9797, o29x8464, o29x9798, o29x8289,
   o29x9799, o29x9800, o29x8669, o29x9811, o29x8290, o29x8844, o29x8299, o29x8729]
    q29x11f0_part_0010 q29x11f0_part_0011 q29x11f0_part_0012 q29x11f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0015 : Tree := (.leaf [o29x9799, o29x9800, o29x9814])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0016 : Tree := (.leaf [o29x9800,o29x9814])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0017 : Tree := (.leaf [o29x9800,o29x8844,o29x9806,o29x8299])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0018 : Tree := (.leaf [o29x9814])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0019 : Tree := (.split [o29x8304, o29x9812, o29x9796,
    o29x9804, o29x9797, o29x8464, o29x9798, o29x8289,
   o29x8295, o29x8296, o29x9801, o29x8636, o29x9813, o29x9802, o29x9803, o29x9807]
    q29x11f0_part_0015 q29x11f0_part_0016 q29x11f0_part_0017 q29x11f0_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0020 : Tree := (.split [o29x8637, o29x9771, o29x9772,
    o29x8255, o29x8256, o29x9773, o29x8257, o29x9774, o29x8258,
    o29x9775, o29x8259, o29x9776, o29x9777, o29x8260, o29x9778, o29x8662, o29x9779, o29x8261,
    o29x9780, o29x8262, o29x8265, o29x9781, o29x9782, o29x8266, o29x9783, o29x9784, o29x8665,
    o29x8267, o29x9785, o29x8668, o29x8269, o29x9786, o29x9787, o29x9788, o29x8271, o29x8273,
    o29x8276, o29x9789, o29x8670, o29x8279, o29x9790, o29x9791, o29x9792, o29x8441, o29x9793,
    o29x9794, o29x8285, o29x9795] q29x11f0_part_0004 q29x11f0_part_0009 q29x11f0_part_0014
    q29x11f0_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0021 : Tree := (.leaf [o29x9824, o29x8317, o29x8901,
    o29x9812])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0022 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0023 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0024 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0025 : Tree := (.split [o29x8256, o29x9777, o29x8260,
   o29x9779, o29x8261, o29x9821, o29x9784, o29x8377, o29x8267, o29x8269, o29x9822, o29x8670,
   o29x9823, o29x8441, o29x8312] q29x11f0_part_0021 q29x11f0_part_0022 q29x11f0_part_0023
    q29x11f0_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0026 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0027 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0028 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0029 : Tree := (.split [o29x8302, o29x9808, o29x9772,
    o29x8255, o29x8257, o29x9774, o29x8259, o29x9776,
   o29x9809, o29x8303, o29x8304, o29x8305, o29x9796, o29x9815, o29x8265, o29x9781, o29x8829,
   o29x8351, o29x9816, o29x9817, o29x8307, o29x9786, o29x9787, o29x9788, o29x9810, o29x8270,
   o29x8271, o29x8273, o29x8335, o29x8275, o29x9818, o29x8324, o29x9819, o29x8279, o29x8309,
   o29x9820, o29x8341, o29x9792, o29x8283, o29x9794] q29x11f0_part_0025 q29x11f0_part_0026
    q29x11f0_part_0027 q29x11f0_part_0028)
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0030 : Tree := (.leaf [o29x8637, o29x9834, o29x8261,
    o29x9797, o29x8679])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0031 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0032 : Tree := (.leaf
    [o29x9834,o29x8426,o29x9810,o29x9835,o29x8679,o29x8686])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0033 : Tree := (.leaf
    [o29x8637,o29x8317,o29x8261,o29x9797,o29x9798,o29x9810])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0034 : Tree := (.split [o29x9771, o29x8259, o29x9780,
    o29x8262,
   o29x9783, o29x8464, o29x8289, o29x8668, o29x9800, o29x9833, o29x8670, o29x9806, o29x8674,
   o29x8675] q29x11f0_part_0030 q29x11f0_part_0031 q29x11f0_part_0032 q29x11f0_part_0033)
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0035 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0036 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0037 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0038 : Tree := (.split [o29x8710, o29x8257, o29x9774,
    o29x9776, o29x9777, o29x9826, o29x9778, o29x8662,
   o29x9779, o29x8304, o29x8901, o29x8456, o29x8607, o29x9821, o29x9827, o29x9784, o29x8377,
   o29x9817, o29x8515, o29x9828, o29x9785, o29x8617, o29x9786, o29x9787, o29x9788, o29x8273,
   o29x9829, o29x9830, o29x8276, o29x8669, o29x8290, o29x9789, o29x9831, o29x8324, o29x8844,
   o29x9819, o29x8279, o29x9832, o29x9790, o29x8299, o29x8729, o29x8438, o29x9820, o29x9792,
   o29x8312, o29x8883, o29x8915, o29x8321] q29x11f0_part_0034 q29x11f0_part_0035 q29x11f0_part_0036
    q29x11f0_part_0037)
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0039 : Tree := (.leaf [o29x9771, o29x8323, o29x9779,
    o29x8464, o29x9844])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0040 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0041 : Tree := (.leaf
    [o29x9771,o29x9824,o29x9779,o29x8464,o29x8289,o29x8307])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0042 : Tree := (.leaf
    [o29x8323,o29x9845,o29x8307,o29x8454,o29x9844,o29x9846])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0043 : Tree := (.split [o29x8637, o29x9776, o29x9780,
    o29x8262,
   o29x9797, o29x8665, o29x9798, o29x9785, o29x8295, o29x8765, o29x9842, o29x9814, o29x9843,
   o29x8292] q29x11f0_part_0039 q29x11f0_part_0040 q29x11f0_part_0041 q29x11f0_part_0042)
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0044 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0045 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0046 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0047 : Tree := (.split [o29x9836, o29x8257, o29x9774,
    o29x8259, o29x8293, o29x8260, o29x9778, o29x8662,
   o29x8261, o29x9812, o29x9796, o29x9804, o29x9837, o29x9821, o29x8351, o29x8332, o29x8352,
   o29x8377, o29x8301, o29x8267, o29x9838, o29x8668, o29x9788, o29x8270, o29x8271, o29x8273,
   o29x8335, o29x8275, o29x9801, o29x8276, o29x9813, o29x9789, o29x8641, o29x9818, o29x8279,
   o29x9790, o29x9839, o29x9823, o29x9840, o29x8341, o29x9792, o29x9802, o29x8320, o29x9803,
   o29x9807, o29x9841, o29x8283, o29x9794] q29x11f0_part_0043 q29x11f0_part_0044 q29x11f0_part_0045
    q29x11f0_part_0046)
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0048 : Tree := (.split [o29x9740, o29x8227, o29x9741,
    o29x8228, o29x8229, o29x8230, o29x8231,
    o29x9742, o29x9743, o29x9744, o29x9745, o29x9746, o29x8232, o29x8233, o29x8234, o29x8235,
    o29x9747, o29x9748, o29x9749, o29x9750, o29x9751, o29x8236, o29x8237, o29x8238, o29x8239,
    o29x9752, o29x9753, o29x9754, o29x9755, o29x8241, o29x8242, o29x8243, o29x8680, o29x8245,
    o29x9756, o29x9757, o29x8248, o29x8389, o29x8338, o29x8250, o29x9758, o29x8339, o29x8835,
    o29x9759, o29x9760, o29x9761, o29x9762, o29x9763, o29x8367, o29x9764, o29x9765, o29x9766,
    o29x9767, o29x9768, o29x8252, o29x8253, o29x9769, o29x9770, o29x8254, o29x8775]
    q29x11f0_part_0020 q29x11f0_part_0029 q29x11f0_part_0038 q29x11f0_part_0047)
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0049 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0050 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0051 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0052 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0053 : Tree := (.split [o29x8381, o29x9847, o29x8315,
    o29x9848, o29x8318, o29x8263, o29x9849, o29x9850,
   o29x9851, o29x8886, o29x8314, o29x9827, o29x9852, o29x8301, o29x8363, o29x9853, o29x8234,
   o29x9854, o29x9787, o29x8298, o29x9747, o29x8790, o29x9855, o29x8271, o29x9856, o29x9857,
   o29x9858, o29x8319, o29x9859, o29x8299, o29x9860, o29x9861, o29x8282, o29x9803, o29x9862,
   o29x9863, o29x8861, o29x9864, o29x8322, o29x8759, o29x9865] q29x11f0_part_0049 q29x11f0_part_0050
    q29x11f0_part_0051 q29x11f0_part_0052)
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0054 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0055 : Tree := (.leaf [o29x9825])
/-- Generated certificate helper. -/
noncomputable def q29x11f0_part_0056 : Tree := (.split [] q29x11f0_part_0048
    q29x11f0_part_0053 q29x11f0_part_0054 q29x11f0_part_0055)

/-- Generated certificate tree. -/
noncomputable def q29x11f0 : Tree := q29x11f0_part_0056
theorem okq29x11f0 : (covered 29 dirs29 (5, 3, 3) (1, 0, 0) (0, 1, 1) q29x11f0 |||
  (sunMask% [
      "4z403/4z109/82z15/8000000008z146/204z54/1z51/2z316/4060000018z42/8z425/208z23/",
      "1000000001z72/2z479/1z350/1z107/8008z53/4z48/2084000021z33/2z1782/2z318/480000",
      "01z80/1z27/2z306/2z18/1z92/9z15/2z566/8z85/8z3270/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
