/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x11 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x11f0` for the tripleq23x11face0 case. -/
noncomputable def q23x11f0_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0004 : Tree := (.split [o23x6981, o23x7866, o23x7867,
    o23x7868, o23x7869] q23x11f0_part_0000 q23x11f0_part_0001 q23x11f0_part_0002 q23x11f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0005 : Tree := (.leaf [o23x7868,o23x7869])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0006 : Tree := (.leaf [o23x7873,o23x6687])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0007 : Tree := (.leaf [o23x7873,o23x6687,o23x7874])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0008 : Tree := (.leaf [o23x7873,o23x6687,o23x6700])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0009 : Tree := (.split
    [o23x6693,o23x7870,o23x7871,o23x6675,o23x7872] q23x11f0_part_0005 q23x11f0_part_0006
    q23x11f0_part_0007 q23x11f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0010 : Tree := (.leaf [o23x7869])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0011 : Tree := (.leaf [o23x7010,o23x6687])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0012 : Tree := (.leaf [o23x7010,o23x6687,o23x7128])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0013 : Tree := (.leaf [o23x7869])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0014 : Tree := (.split
    [o23x7870,o23x7866,o23x7875,o23x7868,o23x6675] q23x11f0_part_0010 q23x11f0_part_0011
    q23x11f0_part_0012 q23x11f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0015 : Tree := (.leaf [o23x7868])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0016 : Tree := (.leaf [o23x7873,o23x7876])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0017 : Tree := (.leaf [o23x7868])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0018 : Tree := (.leaf [o23x7873,o23x7876,o23x7877])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0019 : Tree := (.split
    [o23x6693,o23x6981,o23x6679,o23x7869,o23x7871] q23x11f0_part_0015 q23x11f0_part_0016
    q23x11f0_part_0017 q23x11f0_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0020 : Tree := (.split [o23x6965, o23x7841, o23x7842,
    o23x6645, o23x6646, o23x7843, o23x7844, o23x7845, o23x6647, o23x7846, o23x6648, o23x6649,
    o23x7847, o23x6650, o23x6651, o23x7848, o23x6652, o23x7849, o23x6653, o23x7850, o23x7007,
    o23x6729, o23x7851, o23x7852, o23x7853, o23x7854, o23x6656, o23x6657, o23x7855, o23x7856,
    o23x6658, o23x6659, o23x6660, o23x7857, o23x6661, o23x7858, o23x7859, o23x6662, o23x6665,
    o23x6666, o23x7860, o23x7861, o23x7862, o23x6689, o23x7863, o23x7864, o23x6734, o23x7865]
    q23x11f0_part_0004 q23x11f0_part_0009 q23x11f0_part_0014 q23x11f0_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0021 : Tree := (.leaf [o23x7893, o23x6702, o23x7894,
    o23x6655])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0022 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0023 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0024 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0025 : Tree := (.split [o23x6646, o23x6647, o23x7846,
    o23x6699, o23x7887, o23x7888, o23x6693, o23x6694, o23x7849,
   o23x6653, o23x7889, o23x7870, o23x7890, o23x7007, o23x7852, o23x6654, o23x7856, o23x6661,
   o23x7891, o23x7892] q23x11f0_part_0021 q23x11f0_part_0022 q23x11f0_part_0023 q23x11f0_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0026 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0027 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0028 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0029 : Tree := (.split [o23x6685, o23x7878, o23x7842,
    o23x6645, o23x6686, o23x7847, o23x6651, o23x7879,
   o23x6652, o23x7850, o23x7150, o23x6729, o23x7851, o23x7880, o23x6659, o23x7873, o23x6660,
   o23x7857, o23x7858, o23x6687, o23x6688, o23x7881, o23x7862, o23x6689, o23x7882, o23x7883,
   o23x7884, o23x7864, o23x6734, o23x6691, o23x6676, o23x7885, o23x7886, o23x6692]
    q23x11f0_part_0025 q23x11f0_part_0026 q23x11f0_part_0027 q23x11f0_part_0028)
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0030 : Tree := (.leaf [o23x6965, o23x7868])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0031 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0032 : Tree := (.leaf [o23x7905,o23x7868])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0033 : Tree := (.leaf [o23x6965,o23x6702,o23x7868])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0034 : Tree := (.split [o23x7841, o23x6817, o23x6650,
    o23x7850, o23x6729, o23x7854, o23x7855,
   o23x6662, o23x6986, o23x7903, o23x7864, o23x7904] q23x11f0_part_0030 q23x11f0_part_0031
    q23x11f0_part_0032 q23x11f0_part_0033)
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0035 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0036 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0037 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0038 : Tree := (.split [o23x7025, o23x7844, o23x7845,
    o23x6647, o23x6686, o23x7847, o23x7887, o23x7896,
   o23x6652, o23x7849, o23x6653, o23x7870, o23x6981, o23x7890, o23x7007, o23x7851, o23x7852,
   o23x7897, o23x7875, o23x6657, o23x7010, o23x7856, o23x6659, o23x6660, o23x6661, o23x7858,
   o23x6687, o23x7859, o23x7898, o23x6731, o23x7899, o23x7900, o23x7860, o23x6864, o23x7901,
   o23x7862, o23x6989, o23x6689, o23x7863, o23x6869, o23x7871, o23x7874, o23x6701, o23x6734,
   o23x7902] q23x11f0_part_0034 q23x11f0_part_0035 q23x11f0_part_0036 q23x11f0_part_0037)
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0039 : Tree := (.leaf [o23x7841, o23x7869])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0040 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0041 : Tree := (.leaf [o23x7841,o23x7893,o23x7869])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0042 : Tree := (.leaf [o23x6710,o23x7869])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0043 : Tree := (.split [o23x6965, o23x7914, o23x7848,
    o23x6652, o23x7851, o23x6657, o23x7915,
   o23x6696, o23x6662, o23x6689, o23x7106, o23x6684] q23x11f0_part_0039 q23x11f0_part_0040
    q23x11f0_part_0041 q23x11f0_part_0042)
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0044 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0045 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0046 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0047 : Tree := (.split [o23x7906, o23x7846, o23x6648,
    o23x6649, o23x6699, o23x6651, o23x7879, o23x6693,
   o23x7849, o23x6653, o23x6705, o23x7850, o23x7007, o23x6729, o23x7852, o23x6654, o23x7866,
   o23x7854, o23x6679, o23x6674, o23x7907, o23x7856, o23x6658, o23x7873, o23x6660, o23x7857,
   o23x6661, o23x7858, o23x7876, o23x6663, o23x7908, o23x6666, o23x7909, o23x7021, o23x7910,
   o23x7862, o23x7911, o23x6707, o23x7864, o23x7912, o23x6734, o23x7865, o23x6700, o23x6675,
   o23x7913] q23x11f0_part_0043 q23x11f0_part_0044 q23x11f0_part_0045 q23x11f0_part_0046)
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0048 : Tree := (.split [o23x7817, o23x6625, o23x6626,
    o23x7818, o23x7819, o23x6627, o23x6628,
    o23x7820, o23x6629, o23x7821, o23x6751, o23x7822, o23x6630, o23x7823, o23x7824, o23x6746,
    o23x7825, o23x6631, o23x7826, o23x7167, o23x7827, o23x6632, o23x6633, o23x6634, o23x7828,
    o23x7829, o23x6635, o23x6636, o23x7830, o23x7831, o23x6720, o23x6637, o23x7832, o23x6639,
    o23x7833, o23x6640, o23x7834, o23x7835, o23x7836, o23x7837, o23x6641, o23x6642, o23x6643,
    o23x7838, o23x6735, o23x7839, o23x6644, o23x7840] q23x11f0_part_0020 q23x11f0_part_0029
    q23x11f0_part_0038 q23x11f0_part_0047)
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0049 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0050 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0051 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0052 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0053 : Tree := (.split [o23x6755, o23x7916, o23x6697,
    o23x6920, o23x7917, o23x7096, o23x7145, o23x6774,
   o23x7918, o23x7919, o23x7920, o23x7921, o23x7163, o23x7922, o23x7168, o23x7923, o23x7924,
   o23x7925, o23x7926, o23x6689, o23x7927, o23x7882, o23x7928, o23x7864, o23x7929, o23x6724,
   o23x7930, o23x7146, o23x7143, o23x7885, o23x7148, o23x7931, o23x7932, o23x7933, o23x7934]
    q23x11f0_part_0049 q23x11f0_part_0050 q23x11f0_part_0051 q23x11f0_part_0052)
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0054 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0055 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f0_part_0056 : Tree := (.split [] q23x11f0_part_0048
    q23x11f0_part_0053 q23x11f0_part_0054 q23x11f0_part_0055)

/-- Generated certificate tree. -/
noncomputable def q23x11f0 : Tree := q23x11f0_part_0056
theorem okq23x11f0 : (covered 23 dirs23 (5, 3, 3) (1, 0, 0) (0, 1, 1) q23x11f0 |||
  (sunMask% [
      "1z1293/2z1148/300000000024008z166/4z109/6z12/2z140/42z28/1z92/8z407/2z2089/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
