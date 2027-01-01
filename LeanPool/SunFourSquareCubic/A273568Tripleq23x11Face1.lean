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


/-- Subdivision tree `q23x11f1` for the tripleq23x11face1 case. -/
noncomputable def q23x11f1_part_0000 : Tree := (.leaf [o23x7987, o23x6826])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0001 : Tree := (.leaf [o23x7988,o23x7987,o23x6826])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0002 : Tree := (.leaf [o23x7988,o23x6826])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0003 : Tree := (.leaf [o23x6833,o23x7987])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0004 : Tree := (.split [o23x7906, o23x7983, o23x7817,
    o23x6816, o23x6625, o23x7984, o23x6862, o23x7985, o23x6819, o23x7986, o23x7031, o23x7834,
    o23x6642] q23x11f1_part_0000 q23x11f1_part_0001 q23x11f1_part_0002 q23x11f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0005 : Tree := (.leaf [o23x7906, o23x7817, o23x6625,
   o23x7985, o23x6819, o23x7986, o23x7031])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0006 : Tree := (.leaf [o23x6822, o23x7997, o23x7998,
    o23x6883, o23x7999, o23x6823, o23x7986, o23x7031,
   o23x6925, o23x8000])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0007 : Tree := (.leaf [o23x6625, o23x6650, o23x6822,
    o23x6819, o23x7998, o23x6883, o23x7031, o23x8001,
   o23x6925, o23x7032])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0008 : Tree := (.leaf [o23x7817, o23x7848, o23x7985,
    o23x7997, o23x7999, o23x6823, o23x7986, o23x8000,
   o23x6711, o23x8002])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0009 : Tree := (.split [o23x7983, o23x6816, o23x7984,
    o23x6862, o23x7988, o23x6818, o23x7989, o23x6833,
   o23x6768, o23x7990, o23x7991, o23x6825, o23x6836, o23x7992, o23x7993, o23x7045, o23x6828,
   o23x6931, o23x7994, o23x7995, o23x7996, o23x6842] q23x11f1_part_0005 q23x11f1_part_0006
    q23x11f1_part_0007 q23x11f1_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0010 : Tree := (.leaf [o23x8003,
   o23x7817, o23x7848, o23x7892])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0011 : Tree := (.leaf [o23x8003,o23x7983,o23x7030])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0012 : Tree := (.leaf [o23x8003,o23x8004,o23x8005,o23x6883])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0013 : Tree := (.leaf [o23x7983,o23x7817,o23x6642])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0014 : Tree := (.split [o23x7025, o23x6816, o23x6625,
    o23x6821, o23x6650, o23x7984, o23x6862, o23x6822,
   o23x7988, o23x6833, o23x6825, o23x6826, o23x7031, o23x7891, o23x6931] q23x11f1_part_0010
    q23x11f1_part_0011 q23x11f1_part_0012 q23x11f1_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0015 : Tree := (.leaf [o23x6829,
   o23x6625, o23x6650, o23x7891])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0016 : Tree := (.leaf [o23x6829,o23x6816,o23x8007])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0017 : Tree := (.leaf [o23x6816,o23x6625,o23x7834])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0018 : Tree := (.leaf [o23x6829,o23x6844,o23x6954,o23x7999])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0019 : Tree := (.split [o23x7906, o23x7983, o23x7817,
    o23x8006, o23x7984, o23x6862, o23x7848, o23x7988,
   o23x7997, o23x6833, o23x7986, o23x7987, o23x7991, o23x7892, o23x7995] q23x11f1_part_0015
    q23x11f1_part_0016 q23x11f1_part_0017 q23x11f1_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0020 : Tree := (.split [o23x7844, o23x7845, o23x6648,
    o23x6649, o23x7962, o23x6799,
    o23x7963, o23x6800, o23x7964, o23x6802, o23x6863, o23x7965, o23x6803, o23x7966, o23x6805,
    o23x6806, o23x7967, o23x7968, o23x6808, o23x6696, o23x6658, o23x7859, o23x7969, o23x6810,
    o23x7117, o23x6900, o23x7970, o23x6988, o23x7971, o23x7972, o23x7973, o23x7901, o23x7868,
    o23x7869, o23x7021, o23x6874, o23x7911, o23x7863, o23x6812, o23x6814, o23x6701, o23x7974,
    o23x7975, o23x7976, o23x7977, o23x6867, o23x7978, o23x7100, o23x7979, o23x6841, o23x6966,
    o23x7980, o23x6945, o23x7981, o23x7982, o23x6843] q23x11f1_part_0004 q23x11f1_part_0009
    q23x11f1_part_0014 q23x11f1_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0021 : Tree := (.leaf [o23x6822, o23x8021, o23x7997,
    o23x6932,
   o23x7986, o23x6696, o23x7969, o23x7031, o23x8001, o23x6711])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0022 : Tree := (.leaf [o23x8022, o23x6850, o23x6846,
    o23x8023, o23x6822, o23x7997, o23x6847, o23x8024,
   o23x6848, o23x8025, o23x6891, o23x8026])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0023 : Tree := (.leaf [o23x8022, o23x8023, o23x6822,
    o23x6932, o23x6847, o23x8024, o23x7859, o23x8025,
   o23x7969, o23x7031, o23x8001, o23x6891])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0024 : Tree := (.leaf [o23x6850, o23x6846, o23x8021,
    o23x7997, o23x6847, o23x8024, o23x7986, o23x6696,
   o23x6848, o23x6658, o23x6711, o23x8026])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0025 : Tree := (.split [o23x8004, o23x7844, o23x7845,
    o23x6648, o23x6649, o23x6844, o23x6800,
   o23x6818, o23x7989, o23x7964, o23x6805, o23x8007, o23x7030, o23x7968, o23x7117, o23x7972,
   o23x7973, o23x6874, o23x7863, o23x6812, o23x6931, o23x6845, o23x6814, o23x7974, o23x7995,
   o23x7976, o23x8020, o23x6966, o23x7981] q23x11f1_part_0021 q23x11f1_part_0022 q23x11f1_part_0023
    q23x11f1_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0026 : Tree := (.leaf [o23x6805,
   o23x8032, o23x6807, o23x7968, o23x7117, o23x7972, o23x6811])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0027 : Tree := (.leaf
    [o23x8033,o23x6954,o23x8005,o23x6890,o23x7072,o23x8034,o23x8035])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0028 : Tree := (.leaf
    [o23x8033,o23x6855,o23x8005,o23x6807,o23x6856])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0029 : Tree := (.leaf
    [o23x6853,o23x8036,o23x6954,o23x8032,o23x8037])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0030 : Tree := (.split [o23x8027, o23x6849, o23x8022,
    o23x6850, o23x8004, o23x6846, o23x8023, o23x6844,
   o23x6872, o23x8028, o23x8029, o23x6801, o23x6847, o23x8024, o23x6848, o23x8025, o23x8001,
   o23x6711, o23x8030, o23x6956, o23x6888, o23x6931, o23x8031, o23x7995] q23x11f1_part_0026
    q23x11f1_part_0027 q23x11f1_part_0028 q23x11f1_part_0029)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0031 : Tree := (.leaf [o23x6855, o23x6648, o23x6649,
   o23x6844, o23x6818, o23x7974, o23x7976, o23x8040])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0032 : Tree := (.leaf
    [o23x6855,o23x6849,o23x6846,o23x6844,o23x8029,o23x6888])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0033 : Tree := (.leaf
    [o23x6855,o23x6849,o23x6648,o23x6821,o23x7974,o23x8041,o23x8040])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0034 : Tree := (.leaf
    [o23x6849,o23x6846,o23x6648,o23x6649,o23x6844,o23x6818])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0035 : Tree := (.split [o23x8022, o23x6850, o23x8004,
    o23x7844, o23x7845, o23x8023, o23x8028, o23x8005,
   o23x6822, o23x6800, o23x7989, o23x7964, o23x6932, o23x6805, o23x8032, o23x8024, o23x6848,
   o23x8025, o23x7031, o23x8001, o23x7117, o23x6811, o23x6812, o23x6891, o23x7995, o23x8038,
   o23x6681, o23x7975, o23x8026, o23x8039, o23x6870] q23x11f1_part_0031 q23x11f1_part_0032
    q23x11f1_part_0033 q23x11f1_part_0034)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0036 : Tree := (.leaf [o23x8036, o23x8004, o23x7844,
   o23x7845, o23x7989, o23x6845, o23x8044])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0037 : Tree := (.leaf
    [o23x8027,o23x8036,o23x8004,o23x8023,o23x6801,o23x8031])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0038 : Tree := (.leaf
    [o23x8027,o23x8004,o23x7844,o23x7845,o23x8023,o23x7989])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0039 : Tree := (.leaf
    [o23x8027,o23x6710,o23x8006,o23x7845,o23x6861,o23x6812,o23x8044])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0040 : Tree := (.split [o23x8022, o23x6850, o23x6846,
    o23x6648, o23x6649, o23x6844, o23x6954, o23x6872,
   o23x8021, o23x6800, o23x6818, o23x7964, o23x7997, o23x6847, o23x6807, o23x7968, o23x7986,
   o23x6848, o23x8025, o23x6711, o23x7972, o23x6811, o23x8042, o23x7009, o23x6931, o23x6960,
   o23x6891, o23x7974, o23x7975, o23x8026, o23x8043] q23x11f1_part_0036 q23x11f1_part_0037
    q23x11f1_part_0038 q23x11f1_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0041 : Tree := (.split [o23x7983, o23x6816, o23x7962,
    o23x6799, o23x7963, o23x7988, o23x6833, o23x6802,
   o23x6834, o23x8008, o23x6909, o23x8009, o23x7998, o23x6883, o23x6803, o23x7966, o23x7999,
   o23x6823, o23x6806, o23x6835, o23x7967, o23x8010, o23x8011, o23x6808, o23x7991, o23x8012,
   o23x6809, o23x6825, o23x8013, o23x6873, o23x6836, o23x6925, o23x8000, o23x7992, o23x8014,
   o23x6900, o23x6837, o23x8015, o23x7971, o23x6929, o23x6828, o23x6839, o23x8016, o23x6840,
   o23x7994, o23x6902, o23x8017, o23x8018, o23x7979, o23x6841, o23x7982, o23x6843, o23x7081,
   o23x8019] q23x11f1_part_0025 q23x11f1_part_0030 q23x11f1_part_0035 q23x11f1_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0042 : Tree := (.leaf [o23x7025])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0043 : Tree := (.leaf
    [o23x6818,o23x8009,o23x8051,o23x6870,o23x7100])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0044 : Tree := (.leaf [o23x8051,o23x6870])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0045 : Tree := (.leaf [o23x6818,o23x7901,o23x7868])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0046 : Tree := (.split [o23x8003, o23x6855,
   o23x6649, o23x6821, o23x6650, o23x8005, o23x8049, o23x6909, o23x7990, o23x7117, o23x7970,
   o23x6869, o23x6841, o23x6945, o23x6843, o23x8050] q23x11f1_part_0042 q23x11f1_part_0043
    q23x11f1_part_0044 q23x11f1_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0047 : Tree := (.leaf [o23x6649, o23x6818, o23x7990,
   o23x8051, o23x7117, o23x6841, o23x6945, o23x7081])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0048 : Tree := (.leaf [o23x8022,o23x6882,o23x7999,o23x8051])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0049 : Tree := (.leaf
    [o23x6882,o23x8053,o23x8024,o23x8051,o23x8054])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0050 : Tree := (.leaf
    [o23x6649,o23x6818,o23x6882,o23x7999,o23x7117,o23x6841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0051 : Tree := (.split [o23x8003, o23x6855, o23x8023,
    o23x6821, o23x8005, o23x7963, o23x6834, o23x6909,
   o23x8009, o23x8052, o23x6835, o23x6870, o23x6843] q23x11f1_part_0047 q23x11f1_part_0048
    q23x11f1_part_0049 q23x11f1_part_0050)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0052 : Tree := (.leaf [o23x6649,
   o23x6909, o23x6841, o23x6843])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0053 : Tree := (.leaf [o23x6853,o23x6834,o23x6909,o23x6843])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0054 : Tree := (.leaf [o23x6853,o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0055 : Tree := (.leaf
    [o23x6649,o23x6909,o23x7117,o23x6841,o23x6843])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0056 : Tree := (.split [o23x8003, o23x6855, o23x8023,
    o23x6821, o23x6650, o23x8005, o23x8055, o23x8053,
   o23x6835, o23x7990, o23x7130, o23x8051, o23x6870, o23x6945, o23x8050] q23x11f1_part_0052
    q23x11f1_part_0053 q23x11f1_part_0054 q23x11f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0057 : Tree := (.leaf [o23x8003, o23x6821, o23x6650,
    o23x8005, o23x7901,
   o23x6945])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0058 : Tree := (.leaf
    [o23x6821,o23x8005,o23x6834,o23x8052,o23x7999,o23x6823,o23x7992,o23x8039])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0059 : Tree := (.leaf
    [o23x8003,o23x6821,o23x6650,o23x8005,o23x6834,o23x6870,o23x6945])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0060 : Tree := (.leaf
    [o23x6834,o23x7999,o23x6823,o23x8000,o23x7992,o23x7980,o23x6945])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0061 : Tree := (.split [o23x6649, o23x7963, o23x6818,
    o23x7965, o23x8009, o23x7966, o23x8056, o23x7967,
   o23x7990, o23x7859, o23x7969, o23x7117, o23x6869, o23x7995, o23x7976, o23x7100, o23x6841,
   o23x7996, o23x6966, o23x7081] q23x11f1_part_0057 q23x11f1_part_0058 q23x11f1_part_0059
    q23x11f1_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0062 : Tree := (.split [o23x7983, o23x6816, o23x6817,
    o23x8004, o23x7844, o23x7845, o23x6648, o23x8028,
   o23x6862, o23x6799, o23x6822, o23x7988, o23x6800, o23x7964, o23x6833, o23x6932, o23x6802,
   o23x6863, o23x7998, o23x6883, o23x6803, o23x6805, o23x6806, o23x7030, o23x6825, o23x6810,
   o23x7031, o23x6836, o23x8001, o23x6925, o23x7993, o23x6837, o23x6988, o23x7971, o23x6929,
   o23x7972, o23x6864, o23x7973, o23x7869, o23x7021, o23x6874, o23x7032, o23x7863, o23x6812,
   o23x6931, o23x6845, o23x8045, o23x7994, o23x7974, o23x6681, o23x7975, o23x8046, o23x6867,
   o23x8047, o23x7981, o23x6842, o23x8048, o23x8019, o23x8040] q23x11f1_part_0046 q23x11f1_part_0051
    q23x11f1_part_0056 q23x11f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0063 : Tree := (.leaf [o23x7906])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0064 : Tree := (.leaf
    [o23x7989,o23x6834,o23x6820,o23x7977,o23x8043])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0065 : Tree := (.leaf [o23x7989,o23x7869,o23x7021])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0066 : Tree := (.leaf [o23x6820,o23x8043])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0067 : Tree := (.split [o23x6829, o23x6710,
   o23x8006, o23x7844, o23x6954, o23x7848, o23x6831, o23x8008, o23x6768, o23x6988, o23x7972,
   o23x7913, o23x7979, o23x7980, o23x7982, o23x6978] q23x11f1_part_0063 q23x11f1_part_0064
    q23x11f1_part_0065 q23x11f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0068 : Tree := (.leaf [o23x7844, o23x7989, o23x6768,
   o23x6820, o23x7972, o23x7980, o23x7982, o23x8019])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0069 : Tree := (.leaf [o23x6850,o23x8057,o23x6883,o23x6820])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0070 : Tree := (.leaf
    [o23x7844,o23x7989,o23x8057,o23x6883,o23x7972,o23x7982])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0071 : Tree := (.leaf
    [o23x8057,o23x6878,o23x6768,o23x6820,o23x6955])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0072 : Tree := (.split [o23x6829, o23x6710, o23x8006,
    o23x6846, o23x6954, o23x6802, o23x6834, o23x8008,
   o23x8009, o23x6860, o23x8010, o23x8043, o23x7979] q23x11f1_part_0068 q23x11f1_part_0069
    q23x11f1_part_0070 q23x11f1_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0073 : Tree := (.leaf [o23x6829, o23x8006, o23x6954,
    o23x7848, o23x7021,
   o23x7980])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0074 : Tree := (.leaf
    [o23x8006,o23x6954,o23x8009,o23x7998,o23x6883,o23x6860,o23x6836,o23x6960])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0075 : Tree := (.leaf
    [o23x8009,o23x7998,o23x6883,o23x6836,o23x6925,o23x7980,o23x6945])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0076 : Tree := (.leaf
    [o23x6829,o23x8006,o23x6954,o23x7848,o23x8009,o23x8043,o23x7980])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0077 : Tree := (.split [o23x7844, o23x7989, o23x6802,
    o23x6834, o23x6863, o23x6803, o23x6768, o23x6806,
   o23x6706, o23x6696, o23x6658, o23x7972, o23x6931, o23x6814, o23x7913, o23x7977, o23x7981,
   o23x6842, o23x7982, o23x8019] q23x11f1_part_0073 q23x11f1_part_0074 q23x11f1_part_0075
    q23x11f1_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0078 : Tree := (.leaf [o23x7844,
   o23x8008, o23x7979, o23x7982])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0079 : Tree := (.leaf [o23x8033,o23x8008,o23x8009,o23x7979])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0080 : Tree := (.leaf
    [o23x7844,o23x8008,o23x7972,o23x7979,o23x7982])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0081 : Tree := (.leaf [o23x8033,o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0082 : Tree := (.split [o23x6829, o23x6710, o23x8006,
    o23x6846, o23x6954, o23x7848, o23x6757, o23x6878,
   o23x6768, o23x8010, o23x6820, o23x8058, o23x8043, o23x7980, o23x6978] q23x11f1_part_0078
    q23x11f1_part_0079 q23x11f1_part_0080 q23x11f1_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0083 : Tree := (.split [o23x7983, o23x6816, o23x7845,
    o23x6648, o23x6649, o23x6844, o23x7914, o23x7962,
   o23x6872, o23x7984, o23x7963, o23x8021, o23x7988, o23x6800, o23x7964, o23x7997, o23x6833,
   o23x7965, o23x7966, o23x7999, o23x6823, o23x8007, o23x7967, o23x7968, o23x7986, o23x6808,
   o23x7991, o23x8000, o23x6711, o23x7992, o23x7117, o23x8014, o23x6900, o23x7970, o23x8015,
   o23x7045, o23x7973, o23x7901, o23x7868, o23x6874, o23x7910, o23x6828, o23x6811, o23x8042,
   o23x6812, o23x6876, o23x8002, o23x7974, o23x7995, o23x7975, o23x6877, o23x8020, o23x7978,
   o23x6971, o23x7103, o23x7996, o23x6966, o23x8044, o23x7081] q23x11f1_part_0067 q23x11f1_part_0072
    q23x11f1_part_0077 q23x11f1_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0084 : Tree := (.split [o23x6776, o23x7935, o23x6777,
    o23x7936, o23x7937, o23x7938, o23x6778,
    o23x6779, o23x6780, o23x7939, o23x7940, o23x6781, o23x6782, o23x7941, o23x7942, o23x6783,
    o23x6784, o23x7943, o23x7944, o23x6785, o23x7945, o23x6786, o23x7946, o23x6908, o23x7947,
    o23x6787, o23x7948, o23x7048, o23x7949, o23x6788, o23x7950, o23x7951, o23x6789, o23x7952,
    o23x7953, o23x7954, o23x6790, o23x6791, o23x7046, o23x7955, o23x6792, o23x7118, o23x6794,
    o23x7956, o23x7957, o23x7102, o23x6795, o23x7958, o23x7959, o23x6796, o23x7960, o23x6797,
    o23x7961, o23x6798] q23x11f1_part_0020 q23x11f1_part_0041 q23x11f1_part_0062 q23x11f1_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0085 : Tree := (.leaf [o23x6872, o23x8028, o23x6806,
    o23x7967, o23x8037])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0086 : Tree := (.leaf [o23x6855,o23x8036,o23x8037])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0087 : Tree := (.leaf [o23x6855,o23x6856])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0088 : Tree := (.leaf [o23x8036,o23x8037])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0089 : Tree := (.split [o23x7988, o23x6833, o23x8076,
    o23x6803, o23x7966, o23x6824, o23x8077, o23x8078, o23x6788,
   o23x6839, o23x6902] q23x11f1_part_0085 q23x11f1_part_0086 q23x11f1_part_0087 q23x11f1_part_0088)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0090 : Tree := (.leaf [o23x6855, o23x8036, o23x8016,
    o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0091 : Tree := (.leaf [o23x6855,o23x8036])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0092 : Tree := (.leaf [o23x6855,o23x8053,o23x8016])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0093 : Tree := (.leaf [o23x8036,o23x6878,o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0094 : Tree := (.split [o23x7962, o23x6799, o23x7988,
    o23x6833, o23x8077, o23x8078, o23x6926, o23x8079,
   o23x8037, o23x6856] q23x11f1_part_0090 q23x11f1_part_0091 q23x11f1_part_0092 q23x11f1_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0095 : Tree := (.leaf [o23x6833, o23x6803])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0098 : Tree := (.leaf [o23x6833,o23x8037])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0099 : Tree := (.split [o23x6855, o23x6799, o23x7988,
    o23x8077, o23x6908, o23x6839, o23x8016, o23x6922,
   o23x8079, o23x6856] q23x11f1_part_0095 q23x11f1_part_0096 q23x11f1_part_0097 q23x11f1_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0100 : Tree := (.leaf [o23x7988, o23x7966])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0102 : Tree := (.leaf [o23x7988,o23x6856])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0104 : Tree := (.split [o23x8036, o23x7962, o23x6833,
    o23x7946, o23x8078, o23x6926, o23x8080, o23x6902,
   o23x8017, o23x8037] q23x11f1_part_0100 q23x11f1_part_0101 q23x11f1_part_0102 q23x11f1_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0105 : Tree := (.split [o23x7983, o23x6816, o23x7936,
    o23x6897, o23x8070, o23x6780, o23x8071, o23x6898,
   o23x8072, o23x8073, o23x6900, o23x7971, o23x8074, o23x6958, o23x6952, o23x8075]
    q23x11f1_part_0089 q23x11f1_part_0094 q23x11f1_part_0099 q23x11f1_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0110 : Tree := (.split [o23x6855, o23x8036, o23x7936,
    o23x6780, o23x6927, o23x6907,
   o23x6838, o23x8091, o23x8092, o23x8093, o23x8037] q23x11f1_part_0106 q23x11f1_part_0107
    q23x11f1_part_0108 q23x11f1_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0115 : Tree := (.split [o23x6855, o23x8036, o23x8094,
    o23x7084, o23x8053, o23x6920, o23x7921, o23x6878,
   o23x6927, o23x8093, o23x8037] q23x11f1_part_0111 q23x11f1_part_0112 q23x11f1_part_0113
    q23x11f1_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0116 : Tree := (.leaf [o23x6924,
   o23x6927])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0117 : Tree := (.leaf [o23x8036,o23x8095,o23x6927])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0118 : Tree := (.leaf [o23x8095,o23x6924])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0119 : Tree := (.leaf [o23x8036,o23x6878,o23x6927,o23x8092])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0120 : Tree := (.split [o23x6855, o23x6780, o23x8053,
    o23x6920, o23x6838, o23x8093, o23x6856] q23x11f1_part_0116 q23x11f1_part_0117 q23x11f1_part_0118
    q23x11f1_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0121 : Tree := (.leaf [o23x8096,
   o23x8093])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0122 : Tree := (.leaf [o23x6855,o23x6919,o23x8093])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0123 : Tree := (.leaf [o23x6855,o23x8053,o23x6838,o23x8093])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0124 : Tree := (.leaf [o23x6919,o23x8096])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0125 : Tree := (.split [o23x8036, o23x7936, o23x7921,
    o23x6878, o23x6927, o23x8092, o23x8037] q23x11f1_part_0121 q23x11f1_part_0122 q23x11f1_part_0123
    q23x11f1_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0126 : Tree := (.split [o23x7962, o23x6911, o23x8081,
    o23x6799, o23x7988, o23x6818, o23x7989, o23x6833,
   o23x8082, o23x6912, o23x7054, o23x8083, o23x6913, o23x8084, o23x8085, o23x6904, o23x8086,
   o23x6914, o23x7099, o23x8087, o23x8088, o23x7090, o23x6926, o23x6916, o23x8089, o23x8079,
   o23x8090, o23x6917] q23x11f1_part_0110 q23x11f1_part_0115 q23x11f1_part_0120 q23x11f1_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0127 : Tree := (.leaf [o23x6816, o23x6821])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0128 : Tree := (.leaf [o23x6923])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0129 : Tree := (.leaf [o23x6821,o23x8092])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0130 : Tree := (.leaf [o23x6816])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0131 : Tree := (.split [o23x7983, o23x6908, o23x6924,
    o23x6959, o23x8016] q23x11f1_part_0127 q23x11f1_part_0128 q23x11f1_part_0129 q23x11f1_part_0130)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0132 : Tree := (.leaf [o23x8087,o23x6908])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0133 : Tree := (.leaf [o23x8087,o23x6908])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0134 : Tree := (.leaf [o23x6821,o23x8097])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0135 : Tree := (.leaf [o23x8087])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0136 : Tree := (.split
    [o23x6833,o23x6923,o23x6924,o23x7169,o23x8089] q23x11f1_part_0132 q23x11f1_part_0133
    q23x11f1_part_0134 q23x11f1_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0137 : Tree := (.leaf [o23x7983])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0138 : Tree := (.leaf [o23x7163])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0139 : Tree := (.leaf [o23x7983])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0140 : Tree := (.leaf [o23x7983])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0141 : Tree := (.split [o23x6821,o23x8097,o23x6924,o23x6959]
    q23x11f1_part_0137 q23x11f1_part_0138 q23x11f1_part_0139 q23x11f1_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0142 : Tree := (.leaf [o23x7983,o23x6908,o23x8016])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0143 : Tree := (.leaf
    [o23x6923,o23x6920,o23x8088,o23x6924,o23x6907])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0144 : Tree := (.leaf [o23x6923,o23x6908,o23x6924,o23x8016])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0145 : Tree := (.leaf
    [o23x8036,o23x8098,o23x6907,o23x8092,o23x8037])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0146 : Tree := (.split [o23x6833,o23x8087,o23x6926,o23x6959]
    q23x11f1_part_0142 q23x11f1_part_0143 q23x11f1_part_0144 q23x11f1_part_0145)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0147 : Tree := (.split [o23x6855, o23x8004, o23x6799,
    o23x7988, o23x7989, o23x6780, o23x6834, o23x8053,
   o23x6912, o23x6913, o23x6898, o23x8085, o23x6904, o23x8086, o23x6914, o23x7099, o23x8077,
   o23x6935, o23x7971, o23x6838, o23x8093, o23x8079, o23x6921, o23x6856, o23x8075]
    q23x11f1_part_0131 q23x11f1_part_0136 q23x11f1_part_0141 q23x11f1_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0148 : Tree := (.leaf [o23x7983, o23x8006])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0149 : Tree := (.leaf [o23x8102])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0150 : Tree := (.leaf [o23x7983])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0151 : Tree := (.leaf [o23x8006,o23x6838])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0152 : Tree := (.split [o23x6816, o23x7946, o23x8096,
    o23x6902, o23x8101] q23x11f1_part_0148 q23x11f1_part_0149 q23x11f1_part_0150 q23x11f1_part_0151)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0153 : Tree := (.leaf [o23x7099,o23x7946])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0154 : Tree := (.leaf [o23x7099,o23x7946])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0155 : Tree := (.leaf [o23x7099])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0156 : Tree := (.leaf [o23x8006,o23x7946])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0157 : Tree := (.split
    [o23x7988,o23x8102,o23x8096,o23x6916,o23x8103] q23x11f1_part_0153 q23x11f1_part_0154
    q23x11f1_part_0155 q23x11f1_part_0156)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0158 : Tree := (.leaf [o23x6816,o23x7946,o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0159 : Tree := (.leaf
    [o23x8102,o23x7921,o23x8096,o23x7090,o23x8091])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0160 : Tree := (.leaf
    [o23x6855,o23x7090,o23x6838,o23x8091,o23x8090])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0161 : Tree := (.leaf [o23x8102,o23x7946,o23x8096,o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0162 : Tree := (.split [o23x7988,o23x7099,o23x8079,o23x8101]
    q23x11f1_part_0158 q23x11f1_part_0159 q23x11f1_part_0160 q23x11f1_part_0161)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0163 : Tree := (.leaf [o23x6816])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0164 : Tree := (.leaf [o23x7917])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0165 : Tree := (.leaf [o23x6816])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0166 : Tree := (.leaf [o23x6816])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0167 : Tree := (.split [o23x8006,o23x7946,o23x8096,o23x8101]
    q23x11f1_part_0163 q23x11f1_part_0164 q23x11f1_part_0165 q23x11f1_part_0166)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0168 : Tree := (.split [o23x8036, o23x6844, o23x7962,
    o23x7936, o23x6818, o23x6833, o23x8009, o23x8082,
   o23x6912, o23x7054, o23x8083, o23x8071, o23x8084, o23x8086, o23x6878, o23x8087, o23x8099,
   o23x8078, o23x6900, o23x6926, o23x6927, o23x8100, o23x8092, o23x6952, o23x8037]
    q23x11f1_part_0152 q23x11f1_part_0157 q23x11f1_part_0162 q23x11f1_part_0167)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0169 : Tree := (.split [o23x6853, o23x8033, o23x8022,
    o23x6850, o23x6879, o23x6846, o23x8023, o23x8059,
   o23x8060, o23x6776, o23x7935, o23x6880, o23x6822, o23x6881, o23x7937, o23x6779, o23x7997,
   o23x8061, o23x8057, o23x6882, o23x7998, o23x6883, o23x7942, o23x7999, o23x8062, o23x6835,
   o23x8010, o23x6884, o23x8063, o23x8064, o23x6885, o23x6886, o23x6887, o23x8065, o23x6888,
   o23x8066, o23x6875, o23x6890, o23x8067, o23x8068, o23x8031, o23x6893, o23x8035, o23x8069]
    q23x11f1_part_0105 q23x11f1_part_0126 q23x11f1_part_0147 q23x11f1_part_0168)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0170 : Tree := (.leaf [o23x6648])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0172 : Tree := (.leaf [o23x6648])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0173 : Tree := (.leaf [o23x6648])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0174 : Tree := (.split [o23x7841, o23x6862, o23x6934,
    o23x8056, o23x7021, o23x6937] q23x11f1_part_0170 q23x11f1_part_0171 q23x11f1_part_0172
    q23x11f1_part_0173)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0175 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0176 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0177 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0178 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0179 : Tree := (.split
    [o23x8033,o23x6850,o23x6880,o23x6934,o23x8009] q23x11f1_part_0175 q23x11f1_part_0176
    q23x11f1_part_0177 q23x11f1_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0180 : Tree := (.leaf [o23x8056])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0181 : Tree := (.leaf [o23x6913])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0182 : Tree := (.leaf [o23x7021,o23x6989])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0183 : Tree := (.leaf [o23x8033])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0184 : Tree := (.split
    [o23x7841,o23x6862,o23x6934,o23x8119,o23x7981,o23x6937,o23x8120] q23x11f1_part_0180
    q23x11f1_part_0181 q23x11f1_part_0182 q23x11f1_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0185 : Tree := (.leaf [o23x7841,
   o23x6648, o23x6937])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0186 : Tree := (.leaf [o23x8033,o23x7841,o23x6850])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0187 : Tree := (.leaf [o23x8033,o23x7841,o23x6934,o23x6937])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0188 : Tree := (.leaf [o23x8022,o23x6850,o23x7021])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0189 : Tree := (.split [o23x6862, o23x7942, o23x6900,
    o23x6874, o23x6856, o23x6858, o23x8040] q23x11f1_part_0185 q23x11f1_part_0186 q23x11f1_part_0187
    q23x11f1_part_0188)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0190 : Tree := (.split [o23x8003, o23x6853, o23x6817,
   o23x7844, o23x6821, o23x7935, o23x8028, o23x6799, o23x6800, o23x8055, o23x7938, o23x8057,
   o23x8053, o23x6784, o23x8051, o23x6825, o23x7031, o23x6786, o23x8001, o23x8115, o23x7012,
   o23x8045, o23x7953, o23x8116, o23x7024, o23x6945, o23x8117, o23x6797, o23x8118]
    q23x11f1_part_0174 q23x11f1_part_0179 q23x11f1_part_0184 q23x11f1_part_0189)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0191 : Tree := (.leaf [o23x8009])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0192 : Tree := (.leaf [o23x8009])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0193 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0194 : Tree := (.leaf [o23x8009])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0195 : Tree := (.split [o23x8003, o23x6941, o23x8124]
    q23x11f1_part_0191 q23x11f1_part_0192 q23x11f1_part_0193 q23x11f1_part_0194)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0196 : Tree := (.leaf [o23x8003])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0197 : Tree := (.leaf [o23x8003,o23x6898,o23x8063])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0198 : Tree := (.leaf [o23x8003,o23x8063])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0199 : Tree := (.leaf [o23x8009])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0200 : Tree := (.split
    [o23x6879,o23x8060,o23x7935,o23x8055,o23x6835,o23x8125,o23x6886] q23x11f1_part_0196
    q23x11f1_part_0197 q23x11f1_part_0198 q23x11f1_part_0199)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0201 : Tree := (.leaf [o23x6941])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0202 : Tree := (.leaf [o23x8063])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0203 : Tree := (.leaf [o23x6941,o23x8063])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0204 : Tree := (.leaf [o23x6941])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0205 : Tree := (.split [o23x8003,o23x8126,o23x8125]
    q23x11f1_part_0201 q23x11f1_part_0202 q23x11f1_part_0203 q23x11f1_part_0204)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0206 : Tree := (.leaf [o23x6941, o23x8041])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0207 : Tree := (.leaf [o23x6879])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0208 : Tree := (.leaf [o23x8003,o23x6879,o23x6941])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0209 : Tree := (.leaf [o23x6879])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0210 : Tree := (.split [o23x6816, o23x8060, o23x7935,
    o23x6951, o23x8009, o23x6835, o23x8125, o23x6886] q23x11f1_part_0206 q23x11f1_part_0207
    q23x11f1_part_0208 q23x11f1_part_0209)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0211 : Tree := (.split [o23x6853, o23x8033, o23x8022,
    o23x6850, o23x6821, o23x6776, o23x8081, o23x6799,
   o23x6880, o23x7989, o23x6939, o23x6831, o23x6780, o23x8061, o23x6802, o23x6934, o23x8053,
   o23x6912, o23x7999, o23x8121, o23x8024, o23x8001, o23x8122, o23x8077, o23x8123, o23x6924,
   o23x8079, o23x8035, o23x8069] q23x11f1_part_0195 q23x11f1_part_0200 q23x11f1_part_0205
    q23x11f1_part_0210)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0212 : Tree := (.leaf [o23x7935, o23x6946, o23x6989,
    o23x7981, o23x8117])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0213 : Tree := (.leaf [o23x6850,o23x7935])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0214 : Tree := (.leaf [o23x6924,o23x6946,o23x7035,o23x6692])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0215 : Tree := (.leaf [o23x6850,o23x7935])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0216 : Tree := (.split [o23x7841, o23x6800, o23x8051,
    o23x6994, o23x7012, o23x7953,
   o23x7102] q23x11f1_part_0212 q23x11f1_part_0213 q23x11f1_part_0214 q23x11f1_part_0215)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0217 : Tree := (.leaf [o23x8033, o23x8131])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0218 : Tree := (.leaf [o23x8033,o23x8126,o23x8063])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0219 : Tree := (.leaf [o23x6800,o23x8126,o23x8131])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0220 : Tree := (.leaf [o23x8033])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0221 : Tree := (.split [o23x8022, o23x6850, o23x8122,
    o23x8130, o23x7012, o23x7072, o23x7035, o23x6677] q23x11f1_part_0217 q23x11f1_part_0218
    q23x11f1_part_0219 q23x11f1_part_0220)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0222 : Tree := (.leaf [o23x6692])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0223 : Tree := (.leaf [o23x6692])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0224 : Tree := (.leaf [o23x6692])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0226 : Tree := (.split
    [o23x7841,o23x6850,o23x6817,o23x6800,o23x8051,o23x8132,o23x7012] q23x11f1_part_0222
    q23x11f1_part_0223 q23x11f1_part_0224 q23x11f1_part_0225)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0227 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0228 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0229 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0230 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0231 : Tree := (.split [o23x8033,o23x6850,o23x7935,o23x6784]
    q23x11f1_part_0227 q23x11f1_part_0228 q23x11f1_part_0229 q23x11f1_part_0230)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0232 : Tree := (.split [o23x8003, o23x6853, o23x6938,
    o23x8127, o23x8028, o23x8081, o23x6799, o23x6880,
   o23x8055, o23x7938, o23x6941, o23x8124, o23x6934, o23x8053, o23x6912, o23x6913, o23x8024,
   o23x6992, o23x7031, o23x8001, o23x8115, o23x7160, o23x8045, o23x8119, o23x8128, o23x8129,
   o23x6937, o23x8120] q23x11f1_part_0216 q23x11f1_part_0221 q23x11f1_part_0226 q23x11f1_part_0231)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0233 : Tree := (.leaf [o23x8003])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0234 : Tree := (.leaf [o23x6853,o23x6846,o23x6951,o23x8035])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0235 : Tree := (.leaf [o23x8003,o23x6853])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0236 : Tree := (.leaf [o23x6846,o23x6888,o23x8017])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0237 : Tree := (.split [o23x7844, o23x6821, o23x6777,
    o23x6833, o23x6941, o23x6781, o23x8053,
   o23x7942, o23x7945, o23x8012, o23x8000, o23x6900, o23x8015, o23x6902, o23x8041]
    q23x11f1_part_0233 q23x11f1_part_0234 q23x11f1_part_0235 q23x11f1_part_0236)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0238 : Tree := (.leaf [o23x6801, o23x6833, o23x6941,
    o23x8124, o23x8014, o23x8041])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0239 : Tree := (.leaf [o23x6879,o23x8060,o23x8079])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0240 : Tree := (.leaf [o23x6941,o23x8124,o23x8079,o23x8041])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0241 : Tree := (.leaf [o23x6879,o23x8060,o23x6833,o23x6952])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0242 : Tree := (.split [o23x6853, o23x6846, o23x6951,
    o23x6904, o23x8121, o23x6886, o23x6900, o23x8035] q23x11f1_part_0238 q23x11f1_part_0239
    q23x11f1_part_0240 q23x11f1_part_0241)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0244 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0246 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0247 : Tree := (.split
    [o23x8003,o23x6853,o23x8055,o23x6941,o23x8124] q23x11f1_part_0243 q23x11f1_part_0244
    q23x11f1_part_0245 q23x11f1_part_0246)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0248 : Tree := (.leaf [o23x7844, o23x7967])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0249 : Tree := (.leaf [o23x7967,o23x6952])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0250 : Tree := (.leaf [o23x7844,o23x8041])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0251 : Tree := (.leaf [o23x6872,o23x7967])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0252 : Tree := (.split [o23x6853, o23x6846, o23x6951,
    o23x6801, o23x6833, o23x8076, o23x8000, o23x6886,
   o23x8014, o23x6900, o23x6902, o23x8035] q23x11f1_part_0248 q23x11f1_part_0249 q23x11f1_part_0250
    q23x11f1_part_0251)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0253 : Tree := (.split [o23x8033, o23x6816, o23x8022,
    o23x6850, o23x7935, o23x8028, o23x6799, o23x7936,
   o23x7938, o23x7997, o23x8009, o23x6803, o23x6784, o23x6823, o23x6835, o23x8024, o23x8010,
   o23x6785, o23x6848, o23x7991, o23x7947, o23x7072, o23x6893, o23x6940, o23x8069, o23x6856,
   o23x8133] q23x11f1_part_0237 q23x11f1_part_0242 q23x11f1_part_0247 q23x11f1_part_0252)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0254 : Tree := (.split [o23x7983, o23x6855, o23x6849,
    o23x8004, o23x8023, o23x8005, o23x6822, o23x7988,
   o23x8104, o23x6779, o23x6834, o23x8008, o23x6882, o23x7998, o23x8052, o23x6883, o23x7941,
   o23x8011, o23x6809, o23x8013, o23x8105, o23x8064, o23x6908, o23x7085, o23x8054, o23x6887,
   o23x6837, o23x7971, o23x8106, o23x6929, o23x8030, o23x8107, o23x8108, o23x6959, o23x6839,
   o23x8016, o23x6931, o23x6840, o23x6891, o23x8109, o23x8092, o23x8110, o23x8031, o23x6922,
   o23x8101, o23x6903, o23x8111, o23x6895, o23x6870, o23x8075, o23x8112, o23x8113, o23x6964,
   o23x8114, o23x8047, o23x6842, o23x6795, o23x7959] q23x11f1_part_0190 q23x11f1_part_0211
    q23x11f1_part_0232 q23x11f1_part_0253)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0255 : Tree := (.leaf [o23x7845])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0257 : Tree := (.leaf [o23x7845])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0258 : Tree := (.leaf [o23x7845])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0259 : Tree := (.split [o23x6965, o23x7984, o23x8144,
    o23x6706, o23x7901, o23x8145] q23x11f1_part_0255 q23x11f1_part_0256 q23x11f1_part_0257
    q23x11f1_part_0258)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0260 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0261 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0262 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0263 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0264 : Tree := (.split
    [o23x6853,o23x8022,o23x8060,o23x6834,o23x8144] q23x11f1_part_0260 q23x11f1_part_0261
    q23x11f1_part_0262 q23x11f1_part_0263)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0265 : Tree := (.leaf [o23x6965,
   o23x7845, o23x8145])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0266 : Tree := (.leaf [o23x6853,o23x6965,o23x8022])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0267 : Tree := (.leaf [o23x8022,o23x6850,o23x7901])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0268 : Tree := (.leaf [o23x6853,o23x6965,o23x8144,o23x8145])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0269 : Tree := (.split [o23x7984, o23x6784, o23x7973,
    o23x8037, o23x6966, o23x8146, o23x8044] q23x11f1_part_0265 q23x11f1_part_0266 q23x11f1_part_0267
    q23x11f1_part_0268)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0270 : Tree := (.leaf [o23x6706])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0271 : Tree := (.leaf [o23x8084])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0272 : Tree := (.leaf [o23x6853])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0273 : Tree := (.leaf [o23x7901,o23x7912])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0274 : Tree := (.split
    [o23x6965,o23x7984,o23x8144,o23x6744,o23x8145,o23x6966,o23x8147] q23x11f1_part_0270
    q23x11f1_part_0271 q23x11f1_part_0272 q23x11f1_part_0273)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0275 : Tree := (.split [o23x6829, o23x8033, o23x8006,
   o23x6649, o23x7914, o23x7962, o23x6872, o23x6776, o23x6778, o23x6757, o23x7964, o23x6882,
   o23x7942, o23x6878, o23x7945, o23x7986, o23x7991, o23x6820, o23x6711, o23x8140, o23x8141,
   o23x7118, o23x6877, o23x6969, o23x6950, o23x7980, o23x8142, o23x8143, o23x7960]
    q23x11f1_part_0259 q23x11f1_part_0264 q23x11f1_part_0269 q23x11f1_part_0274)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0276 : Tree := (.leaf [o23x6834])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0277 : Tree := (.leaf [o23x6834])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0278 : Tree := (.leaf [o23x6834])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0279 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0280 : Tree := (.split [o23x6829, o23x6749, o23x8149]
    q23x11f1_part_0276 q23x11f1_part_0277 q23x11f1_part_0278 q23x11f1_part_0279)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0281 : Tree := (.leaf [o23x6829])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0282 : Tree := (.leaf [o23x6829,o23x8071,o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0283 : Tree := (.leaf [o23x6834])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0284 : Tree := (.leaf [o23x6829,o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0285 : Tree := (.split
    [o23x8059,o23x6776,o23x6880,o23x6757,o23x8010,o23x6773,o23x8063] q23x11f1_part_0281
    q23x11f1_part_0282 q23x11f1_part_0283 q23x11f1_part_0284)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0286 : Tree := (.leaf [o23x8149, o23x6861])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0287 : Tree := (.leaf [o23x8059])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0288 : Tree := (.leaf [o23x8059])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0289 : Tree := (.leaf [o23x6829,o23x8059,o23x8149])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0290 : Tree := (.split [o23x7983, o23x6776, o23x6880,
    o23x8150, o23x6834, o23x8010, o23x6773, o23x8063] q23x11f1_part_0286 q23x11f1_part_0287
    q23x11f1_part_0288 q23x11f1_part_0289)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0291 : Tree := (.leaf [o23x8149])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0292 : Tree := (.leaf [o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0293 : Tree := (.leaf [o23x8149])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0294 : Tree := (.leaf [o23x8149,o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0295 : Tree := (.split [o23x6829,o23x6760,o23x6773]
    q23x11f1_part_0291 q23x11f1_part_0292 q23x11f1_part_0293 q23x11f1_part_0294)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0296 : Tree := (.split [o23x6853, o23x8033, o23x8022,
    o23x6850, o23x8006, o23x7962, o23x6911, o23x8060,
   o23x7935, o23x7963, o23x6881, o23x7936, o23x8049, o23x8148, o23x6818, o23x8144, o23x6883,
   o23x8086, o23x6878, o23x6906, o23x6847, o23x8078, o23x6711, o23x7085, o23x8096, o23x8106,
   o23x6926, o23x6875, o23x6890] q23x11f1_part_0280 q23x11f1_part_0285 q23x11f1_part_0290
    q23x11f1_part_0295)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0297 : Tree := (.leaf [o23x6829])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0298 : Tree := (.leaf [o23x8033,o23x8023,o23x8150,o23x6890])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0299 : Tree := (.leaf [o23x8023,o23x6839,o23x8031])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0300 : Tree := (.leaf [o23x6829,o23x8033])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0301 : Tree := (.split [o23x8006, o23x6649, o23x7988,
    o23x7939, o23x6802, o23x7940, o23x8149,
   o23x6784, o23x6878, o23x6809, o23x6925, o23x6837, o23x7971, o23x6861, o23x8016]
    q23x11f1_part_0297 q23x11f1_part_0298 q23x11f1_part_0299 q23x11f1_part_0300)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0302 : Tree := (.leaf [o23x7988, o23x8029, o23x6749,
    o23x8149, o23x6837, o23x6861])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0303 : Tree := (.leaf [o23x8059,o23x6880,o23x6926])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0304 : Tree := (.leaf [o23x8059,o23x6880,o23x7988,o23x8075])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0305 : Tree := (.leaf [o23x6749,o23x8149,o23x6926,o23x6861])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0306 : Tree := (.split [o23x8033, o23x8023, o23x8150,
    o23x8083, o23x6906, o23x8063, o23x7971, o23x6890] q23x11f1_part_0302 q23x11f1_part_0303
    q23x11f1_part_0304 q23x11f1_part_0305)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0307 : Tree := (.leaf [o23x6649, o23x6806])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0308 : Tree := (.leaf [o23x6806,o23x8075])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0309 : Tree := (.leaf [o23x8028,o23x6806])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0310 : Tree := (.leaf [o23x6649,o23x6861])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0311 : Tree := (.split [o23x8033, o23x8023, o23x7988,
    o23x8029, o23x8150, o23x6824, o23x8063, o23x8064,
   o23x6837, o23x7971, o23x6890, o23x6839] q23x11f1_part_0307 q23x11f1_part_0308 q23x11f1_part_0309
    q23x11f1_part_0310)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0312 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0313 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0314 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0315 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0316 : Tree := (.split
    [o23x6829,o23x8033,o23x6757,o23x6749,o23x8149] q23x11f1_part_0312 q23x11f1_part_0313
    q23x11f1_part_0314 q23x11f1_part_0315)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0317 : Tree := (.split [o23x6853, o23x7983, o23x8022,
    o23x6850, o23x7962, o23x6872, o23x6776, o23x6822,
   o23x6778, o23x6780, o23x6834, o23x7998, o23x7942, o23x7966, o23x7944, o23x6835, o23x6847,
   o23x8010, o23x8025, o23x6825, o23x6787, o23x6875, o23x8074, o23x8067, o23x8034, o23x8037,
   o23x6896] q23x11f1_part_0301 q23x11f1_part_0306 q23x11f1_part_0311 q23x11f1_part_0316)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0318 : Tree := (.leaf [o23x6776, o23x8155, o23x7912,
    o23x6950, o23x6966])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0319 : Tree := (.leaf [o23x8022,o23x6776])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0320 : Tree := (.leaf [o23x8022,o23x6776])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0321 : Tree := (.leaf [o23x8155,o23x8096,o23x8156,o23x7886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0322 : Tree := (.split [o23x6965, o23x7964, o23x6820,
    o23x7867, o23x8140, o23x7118,
   o23x7958] q23x11f1_part_0318 q23x11f1_part_0319 q23x11f1_part_0320 q23x11f1_part_0321)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0323 : Tree := (.leaf [o23x6853, o23x6775])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0324 : Tree := (.leaf [o23x6853,o23x6760,o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0325 : Tree := (.leaf [o23x6853])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0326 : Tree := (.leaf [o23x7964,o23x6775,o23x6760])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0327 : Tree := (.split [o23x8022, o23x6850, o23x7085,
    o23x8140, o23x8157, o23x8034, o23x8156, o23x8158] q23x11f1_part_0323 q23x11f1_part_0324
    q23x11f1_part_0325 q23x11f1_part_0326)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0328 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0329 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0330 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0331 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0332 : Tree := (.split [o23x6853,o23x8022,o23x6776,o23x7942]
    q23x11f1_part_0328 q23x11f1_part_0329 q23x11f1_part_0330 q23x11f1_part_0331)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0333 : Tree := (.leaf [o23x7886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0334 : Tree := (.leaf [o23x7886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0335 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0336 : Tree := (.leaf [o23x7886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0337 : Tree := (.split
    [o23x6965,o23x8022,o23x7914,o23x7964,o23x6758,o23x6820,o23x8140] q23x11f1_part_0333
    q23x11f1_part_0334 q23x11f1_part_0335 q23x11f1_part_0336)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0338 : Tree := (.split [o23x6829, o23x8033, o23x6703,
    o23x8151, o23x7962, o23x6911, o23x8060, o23x6872,
   o23x6778, o23x6757, o23x8144, o23x6749, o23x8149, o23x8084, o23x8086, o23x6878, o23x6847,
   o23x7986, o23x8152, o23x6711, o23x8153, o23x8141, o23x8154, o23x6744, o23x6877, o23x8145,
   o23x6976, o23x8147] q23x11f1_part_0322 q23x11f1_part_0327 q23x11f1_part_0332 q23x11f1_part_0337)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0339 : Tree := (.split [o23x8027, o23x6816, o23x8036,
    o23x6846, o23x6844, o23x6954, o23x7937, o23x6827,
   o23x7997, o23x6833, o23x8057, o23x6909, o23x8009, o23x6783, o23x7999, o23x6860, o23x6823,
   o23x6808, o23x8012, o23x6873, o23x6955, o23x8122, o23x7946, o23x8000, o23x6910, o23x8014,
   o23x6900, o23x8123, o23x8065, o23x8015, o23x6956, o23x8080, o23x6888, o23x6957, o23x6838,
   o23x8134, o23x6958, o23x8135, o23x6959, o23x8136, o23x6961, o23x7037, o23x7995, o23x6902,
   o23x8017, o23x8101, o23x8026, o23x8018, o23x8137, o23x6952, o23x8043, o23x7957, o23x7103,
   o23x7996, o23x8138, o23x8139, o23x6962, o23x6798] q23x11f1_part_0275 q23x11f1_part_0296
    q23x11f1_part_0317 q23x11f1_part_0338)
/-- Generated certificate helper. -/
noncomputable def q23x11f1_part_0340 : Tree := (.split [] q23x11f1_part_0084
    q23x11f1_part_0169 q23x11f1_part_0254 q23x11f1_part_0339)

/-- Generated certificate tree. -/
noncomputable def q23x11f1 : Tree := q23x11f1_part_0340
theorem okq23x11f1 : (covered 23 dirs23 (5, 3, 3) (-1, 0, 0) (0, 1, 1) q23x11f1 |||
  (sunMask% [
      "10000000008z13/4z15/80908z54/4z11/1z26/1z18/240004000004z13/8z65/41z50/2z45/8z",
      "24/4z42/180000008z15/e84z153/1z27/e2000007z11/c00000c51z15/8z63/8001z10/8z12/2",
      "z41/4z70/41z43/1z24/2z72/10002z23/4z44/2000000003004080008000084z53/2004z189/4",
      "00002z17/4010804z39/4004z21/10002z23/4z38/801z13/4z32/4z69/3510820010208400000",
      "443z66/101z13/4z84/8z38/58z25/8z19/4z73/4z49/802400000002048420100000000200000",
      "08005030az17/6108z22/80004z11/21z90/42000000004z19/20004z20/2z40/400000002z58/",
      "5z22/4z47/12z22/8z25/4z46/2z14/4z25/5z45/4z31/8z30/1z32/4004z17/8z72/2z68/2z39",
      "/1z38/202z38/1z239/2z183/2z287/8z334/2z227/85000a00402z44/108z16/a00402z43/4z1",
      "6/8408z551/2004z65/8z27/204z19/42z17/8z350/48400000000148z13/4z111/9z24/1z22/1",
      "z19/48000000000141z22/4z102/8z78/14z195/808z24/804z26/4z11/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
