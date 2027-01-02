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
noncomputable def q23x11f1Part0000 : Tree := (.leaf [o23x7987, o23x6826])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0001 : Tree := (.leaf [o23x7988,o23x7987,o23x6826])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0002 : Tree := (.leaf [o23x7988,o23x6826])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0003 : Tree := (.leaf [o23x6833,o23x7987])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0004 : Tree := (.split [o23x7906, o23x7983, o23x7817,
    o23x6816, o23x6625, o23x7984, o23x6862, o23x7985, o23x6819, o23x7986, o23x7031, o23x7834,
    o23x6642] q23x11f1Part0000 q23x11f1Part0001 q23x11f1Part0002 q23x11f1Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0005 : Tree := (.leaf [o23x7906, o23x7817, o23x6625,
   o23x7985, o23x6819, o23x7986, o23x7031])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0006 : Tree := (.leaf [o23x6822, o23x7997, o23x7998,
    o23x6883, o23x7999, o23x6823, o23x7986, o23x7031,
   o23x6925, o23x8000])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0007 : Tree := (.leaf [o23x6625, o23x6650, o23x6822,
    o23x6819, o23x7998, o23x6883, o23x7031, o23x8001,
   o23x6925, o23x7032])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0008 : Tree := (.leaf [o23x7817, o23x7848, o23x7985,
    o23x7997, o23x7999, o23x6823, o23x7986, o23x8000,
   o23x6711, o23x8002])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0009 : Tree := (.split [o23x7983, o23x6816, o23x7984,
    o23x6862, o23x7988, o23x6818, o23x7989, o23x6833,
   o23x6768, o23x7990, o23x7991, o23x6825, o23x6836, o23x7992, o23x7993, o23x7045, o23x6828,
   o23x6931, o23x7994, o23x7995, o23x7996, o23x6842] q23x11f1Part0005 q23x11f1Part0006
    q23x11f1Part0007 q23x11f1Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0010 : Tree := (.leaf [o23x8003,
   o23x7817, o23x7848, o23x7892])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0011 : Tree := (.leaf [o23x8003,o23x7983,o23x7030])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0012 : Tree := (.leaf [o23x8003,o23x8004,o23x8005,o23x6883])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0013 : Tree := (.leaf [o23x7983,o23x7817,o23x6642])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0014 : Tree := (.split [o23x7025, o23x6816, o23x6625,
    o23x6821, o23x6650, o23x7984, o23x6862, o23x6822,
   o23x7988, o23x6833, o23x6825, o23x6826, o23x7031, o23x7891, o23x6931] q23x11f1Part0010
    q23x11f1Part0011 q23x11f1Part0012 q23x11f1Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0015 : Tree := (.leaf [o23x6829,
   o23x6625, o23x6650, o23x7891])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0016 : Tree := (.leaf [o23x6829,o23x6816,o23x8007])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0017 : Tree := (.leaf [o23x6816,o23x6625,o23x7834])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0018 : Tree := (.leaf [o23x6829,o23x6844,o23x6954,o23x7999])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0019 : Tree := (.split [o23x7906, o23x7983, o23x7817,
    o23x8006, o23x7984, o23x6862, o23x7848, o23x7988,
   o23x7997, o23x6833, o23x7986, o23x7987, o23x7991, o23x7892, o23x7995] q23x11f1Part0015
    q23x11f1Part0016 q23x11f1Part0017 q23x11f1Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0020 : Tree := (.split [o23x7844, o23x7845, o23x6648,
    o23x6649, o23x7962, o23x6799,
    o23x7963, o23x6800, o23x7964, o23x6802, o23x6863, o23x7965, o23x6803, o23x7966, o23x6805,
    o23x6806, o23x7967, o23x7968, o23x6808, o23x6696, o23x6658, o23x7859, o23x7969, o23x6810,
    o23x7117, o23x6900, o23x7970, o23x6988, o23x7971, o23x7972, o23x7973, o23x7901, o23x7868,
    o23x7869, o23x7021, o23x6874, o23x7911, o23x7863, o23x6812, o23x6814, o23x6701, o23x7974,
    o23x7975, o23x7976, o23x7977, o23x6867, o23x7978, o23x7100, o23x7979, o23x6841, o23x6966,
    o23x7980, o23x6945, o23x7981, o23x7982, o23x6843] q23x11f1Part0004 q23x11f1Part0009
    q23x11f1Part0014 q23x11f1Part0019)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0021 : Tree := (.leaf [o23x6822, o23x8021, o23x7997,
    o23x6932,
   o23x7986, o23x6696, o23x7969, o23x7031, o23x8001, o23x6711])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0022 : Tree := (.leaf [o23x8022, o23x6850, o23x6846,
    o23x8023, o23x6822, o23x7997, o23x6847, o23x8024,
   o23x6848, o23x8025, o23x6891, o23x8026])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0023 : Tree := (.leaf [o23x8022, o23x8023, o23x6822,
    o23x6932, o23x6847, o23x8024, o23x7859, o23x8025,
   o23x7969, o23x7031, o23x8001, o23x6891])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0024 : Tree := (.leaf [o23x6850, o23x6846, o23x8021,
    o23x7997, o23x6847, o23x8024, o23x7986, o23x6696,
   o23x6848, o23x6658, o23x6711, o23x8026])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0025 : Tree := (.split [o23x8004, o23x7844, o23x7845,
    o23x6648, o23x6649, o23x6844, o23x6800,
   o23x6818, o23x7989, o23x7964, o23x6805, o23x8007, o23x7030, o23x7968, o23x7117, o23x7972,
   o23x7973, o23x6874, o23x7863, o23x6812, o23x6931, o23x6845, o23x6814, o23x7974, o23x7995,
   o23x7976, o23x8020, o23x6966, o23x7981] q23x11f1Part0021 q23x11f1Part0022 q23x11f1Part0023
    q23x11f1Part0024)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0026 : Tree := (.leaf [o23x6805,
   o23x8032, o23x6807, o23x7968, o23x7117, o23x7972, o23x6811])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0027 : Tree := (.leaf
    [o23x8033,o23x6954,o23x8005,o23x6890,o23x7072,o23x8034,o23x8035])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0028 : Tree := (.leaf
    [o23x8033,o23x6855,o23x8005,o23x6807,o23x6856])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0029 : Tree := (.leaf
    [o23x6853,o23x8036,o23x6954,o23x8032,o23x8037])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0030 : Tree := (.split [o23x8027, o23x6849, o23x8022,
    o23x6850, o23x8004, o23x6846, o23x8023, o23x6844,
   o23x6872, o23x8028, o23x8029, o23x6801, o23x6847, o23x8024, o23x6848, o23x8025, o23x8001,
   o23x6711, o23x8030, o23x6956, o23x6888, o23x6931, o23x8031, o23x7995] q23x11f1Part0026
    q23x11f1Part0027 q23x11f1Part0028 q23x11f1Part0029)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0031 : Tree := (.leaf [o23x6855, o23x6648, o23x6649,
   o23x6844, o23x6818, o23x7974, o23x7976, o23x8040])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0032 : Tree := (.leaf
    [o23x6855,o23x6849,o23x6846,o23x6844,o23x8029,o23x6888])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0033 : Tree := (.leaf
    [o23x6855,o23x6849,o23x6648,o23x6821,o23x7974,o23x8041,o23x8040])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0034 : Tree := (.leaf
    [o23x6849,o23x6846,o23x6648,o23x6649,o23x6844,o23x6818])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0035 : Tree := (.split [o23x8022, o23x6850, o23x8004,
    o23x7844, o23x7845, o23x8023, o23x8028, o23x8005,
   o23x6822, o23x6800, o23x7989, o23x7964, o23x6932, o23x6805, o23x8032, o23x8024, o23x6848,
   o23x8025, o23x7031, o23x8001, o23x7117, o23x6811, o23x6812, o23x6891, o23x7995, o23x8038,
   o23x6681, o23x7975, o23x8026, o23x8039, o23x6870] q23x11f1Part0031 q23x11f1Part0032
    q23x11f1Part0033 q23x11f1Part0034)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0036 : Tree := (.leaf [o23x8036, o23x8004, o23x7844,
   o23x7845, o23x7989, o23x6845, o23x8044])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0037 : Tree := (.leaf
    [o23x8027,o23x8036,o23x8004,o23x8023,o23x6801,o23x8031])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0038 : Tree := (.leaf
    [o23x8027,o23x8004,o23x7844,o23x7845,o23x8023,o23x7989])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0039 : Tree := (.leaf
    [o23x8027,o23x6710,o23x8006,o23x7845,o23x6861,o23x6812,o23x8044])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0040 : Tree := (.split [o23x8022, o23x6850, o23x6846,
    o23x6648, o23x6649, o23x6844, o23x6954, o23x6872,
   o23x8021, o23x6800, o23x6818, o23x7964, o23x7997, o23x6847, o23x6807, o23x7968, o23x7986,
   o23x6848, o23x8025, o23x6711, o23x7972, o23x6811, o23x8042, o23x7009, o23x6931, o23x6960,
   o23x6891, o23x7974, o23x7975, o23x8026, o23x8043] q23x11f1Part0036 q23x11f1Part0037
    q23x11f1Part0038 q23x11f1Part0039)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0041 : Tree := (.split [o23x7983, o23x6816, o23x7962,
    o23x6799, o23x7963, o23x7988, o23x6833, o23x6802,
   o23x6834, o23x8008, o23x6909, o23x8009, o23x7998, o23x6883, o23x6803, o23x7966, o23x7999,
   o23x6823, o23x6806, o23x6835, o23x7967, o23x8010, o23x8011, o23x6808, o23x7991, o23x8012,
   o23x6809, o23x6825, o23x8013, o23x6873, o23x6836, o23x6925, o23x8000, o23x7992, o23x8014,
   o23x6900, o23x6837, o23x8015, o23x7971, o23x6929, o23x6828, o23x6839, o23x8016, o23x6840,
   o23x7994, o23x6902, o23x8017, o23x8018, o23x7979, o23x6841, o23x7982, o23x6843, o23x7081,
   o23x8019] q23x11f1Part0025 q23x11f1Part0030 q23x11f1Part0035 q23x11f1Part0040)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0042 : Tree := (.leaf [o23x7025])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0043 : Tree := (.leaf
    [o23x6818,o23x8009,o23x8051,o23x6870,o23x7100])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0044 : Tree := (.leaf [o23x8051,o23x6870])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0045 : Tree := (.leaf [o23x6818,o23x7901,o23x7868])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0046 : Tree := (.split [o23x8003, o23x6855,
   o23x6649, o23x6821, o23x6650, o23x8005, o23x8049, o23x6909, o23x7990, o23x7117, o23x7970,
   o23x6869, o23x6841, o23x6945, o23x6843, o23x8050] q23x11f1Part0042 q23x11f1Part0043
    q23x11f1Part0044 q23x11f1Part0045)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0047 : Tree := (.leaf [o23x6649, o23x6818, o23x7990,
   o23x8051, o23x7117, o23x6841, o23x6945, o23x7081])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0048 : Tree := (.leaf [o23x8022,o23x6882,o23x7999,o23x8051])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0049 : Tree := (.leaf
    [o23x6882,o23x8053,o23x8024,o23x8051,o23x8054])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0050 : Tree := (.leaf
    [o23x6649,o23x6818,o23x6882,o23x7999,o23x7117,o23x6841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0051 : Tree := (.split [o23x8003, o23x6855, o23x8023,
    o23x6821, o23x8005, o23x7963, o23x6834, o23x6909,
   o23x8009, o23x8052, o23x6835, o23x6870, o23x6843] q23x11f1Part0047 q23x11f1Part0048
    q23x11f1Part0049 q23x11f1Part0050)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0052 : Tree := (.leaf [o23x6649,
   o23x6909, o23x6841, o23x6843])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0053 : Tree := (.leaf [o23x6853,o23x6834,o23x6909,o23x6843])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0054 : Tree := (.leaf [o23x6853,o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0055 : Tree := (.leaf
    [o23x6649,o23x6909,o23x7117,o23x6841,o23x6843])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0056 : Tree := (.split [o23x8003, o23x6855, o23x8023,
    o23x6821, o23x6650, o23x8005, o23x8055, o23x8053,
   o23x6835, o23x7990, o23x7130, o23x8051, o23x6870, o23x6945, o23x8050] q23x11f1Part0052
    q23x11f1Part0053 q23x11f1Part0054 q23x11f1Part0055)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0057 : Tree := (.leaf [o23x8003, o23x6821, o23x6650,
    o23x8005, o23x7901,
   o23x6945])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0058 : Tree := (.leaf
    [o23x6821,o23x8005,o23x6834,o23x8052,o23x7999,o23x6823,o23x7992,o23x8039])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0059 : Tree := (.leaf
    [o23x8003,o23x6821,o23x6650,o23x8005,o23x6834,o23x6870,o23x6945])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0060 : Tree := (.leaf
    [o23x6834,o23x7999,o23x6823,o23x8000,o23x7992,o23x7980,o23x6945])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0061 : Tree := (.split [o23x6649, o23x7963, o23x6818,
    o23x7965, o23x8009, o23x7966, o23x8056, o23x7967,
   o23x7990, o23x7859, o23x7969, o23x7117, o23x6869, o23x7995, o23x7976, o23x7100, o23x6841,
   o23x7996, o23x6966, o23x7081] q23x11f1Part0057 q23x11f1Part0058 q23x11f1Part0059
    q23x11f1Part0060)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0062 : Tree := (.split [o23x7983, o23x6816, o23x6817,
    o23x8004, o23x7844, o23x7845, o23x6648, o23x8028,
   o23x6862, o23x6799, o23x6822, o23x7988, o23x6800, o23x7964, o23x6833, o23x6932, o23x6802,
   o23x6863, o23x7998, o23x6883, o23x6803, o23x6805, o23x6806, o23x7030, o23x6825, o23x6810,
   o23x7031, o23x6836, o23x8001, o23x6925, o23x7993, o23x6837, o23x6988, o23x7971, o23x6929,
   o23x7972, o23x6864, o23x7973, o23x7869, o23x7021, o23x6874, o23x7032, o23x7863, o23x6812,
   o23x6931, o23x6845, o23x8045, o23x7994, o23x7974, o23x6681, o23x7975, o23x8046, o23x6867,
   o23x8047, o23x7981, o23x6842, o23x8048, o23x8019, o23x8040] q23x11f1Part0046 q23x11f1Part0051
    q23x11f1Part0056 q23x11f1Part0061)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0063 : Tree := (.leaf [o23x7906])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0064 : Tree := (.leaf
    [o23x7989,o23x6834,o23x6820,o23x7977,o23x8043])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0065 : Tree := (.leaf [o23x7989,o23x7869,o23x7021])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0066 : Tree := (.leaf [o23x6820,o23x8043])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0067 : Tree := (.split [o23x6829, o23x6710,
   o23x8006, o23x7844, o23x6954, o23x7848, o23x6831, o23x8008, o23x6768, o23x6988, o23x7972,
   o23x7913, o23x7979, o23x7980, o23x7982, o23x6978] q23x11f1Part0063 q23x11f1Part0064
    q23x11f1Part0065 q23x11f1Part0066)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0068 : Tree := (.leaf [o23x7844, o23x7989, o23x6768,
   o23x6820, o23x7972, o23x7980, o23x7982, o23x8019])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0069 : Tree := (.leaf [o23x6850,o23x8057,o23x6883,o23x6820])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0070 : Tree := (.leaf
    [o23x7844,o23x7989,o23x8057,o23x6883,o23x7972,o23x7982])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0071 : Tree := (.leaf
    [o23x8057,o23x6878,o23x6768,o23x6820,o23x6955])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0072 : Tree := (.split [o23x6829, o23x6710, o23x8006,
    o23x6846, o23x6954, o23x6802, o23x6834, o23x8008,
   o23x8009, o23x6860, o23x8010, o23x8043, o23x7979] q23x11f1Part0068 q23x11f1Part0069
    q23x11f1Part0070 q23x11f1Part0071)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0073 : Tree := (.leaf [o23x6829, o23x8006, o23x6954,
    o23x7848, o23x7021,
   o23x7980])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0074 : Tree := (.leaf
    [o23x8006,o23x6954,o23x8009,o23x7998,o23x6883,o23x6860,o23x6836,o23x6960])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0075 : Tree := (.leaf
    [o23x8009,o23x7998,o23x6883,o23x6836,o23x6925,o23x7980,o23x6945])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0076 : Tree := (.leaf
    [o23x6829,o23x8006,o23x6954,o23x7848,o23x8009,o23x8043,o23x7980])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0077 : Tree := (.split [o23x7844, o23x7989, o23x6802,
    o23x6834, o23x6863, o23x6803, o23x6768, o23x6806,
   o23x6706, o23x6696, o23x6658, o23x7972, o23x6931, o23x6814, o23x7913, o23x7977, o23x7981,
   o23x6842, o23x7982, o23x8019] q23x11f1Part0073 q23x11f1Part0074 q23x11f1Part0075
    q23x11f1Part0076)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0078 : Tree := (.leaf [o23x7844,
   o23x8008, o23x7979, o23x7982])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0079 : Tree := (.leaf [o23x8033,o23x8008,o23x8009,o23x7979])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0080 : Tree := (.leaf
    [o23x7844,o23x8008,o23x7972,o23x7979,o23x7982])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0081 : Tree := (.leaf [o23x8033,o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0082 : Tree := (.split [o23x6829, o23x6710, o23x8006,
    o23x6846, o23x6954, o23x7848, o23x6757, o23x6878,
   o23x6768, o23x8010, o23x6820, o23x8058, o23x8043, o23x7980, o23x6978] q23x11f1Part0078
    q23x11f1Part0079 q23x11f1Part0080 q23x11f1Part0081)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0083 : Tree := (.split [o23x7983, o23x6816, o23x7845,
    o23x6648, o23x6649, o23x6844, o23x7914, o23x7962,
   o23x6872, o23x7984, o23x7963, o23x8021, o23x7988, o23x6800, o23x7964, o23x7997, o23x6833,
   o23x7965, o23x7966, o23x7999, o23x6823, o23x8007, o23x7967, o23x7968, o23x7986, o23x6808,
   o23x7991, o23x8000, o23x6711, o23x7992, o23x7117, o23x8014, o23x6900, o23x7970, o23x8015,
   o23x7045, o23x7973, o23x7901, o23x7868, o23x6874, o23x7910, o23x6828, o23x6811, o23x8042,
   o23x6812, o23x6876, o23x8002, o23x7974, o23x7995, o23x7975, o23x6877, o23x8020, o23x7978,
   o23x6971, o23x7103, o23x7996, o23x6966, o23x8044, o23x7081] q23x11f1Part0067 q23x11f1Part0072
    q23x11f1Part0077 q23x11f1Part0082)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0084 : Tree := (.split [o23x6776, o23x7935, o23x6777,
    o23x7936, o23x7937, o23x7938, o23x6778,
    o23x6779, o23x6780, o23x7939, o23x7940, o23x6781, o23x6782, o23x7941, o23x7942, o23x6783,
    o23x6784, o23x7943, o23x7944, o23x6785, o23x7945, o23x6786, o23x7946, o23x6908, o23x7947,
    o23x6787, o23x7948, o23x7048, o23x7949, o23x6788, o23x7950, o23x7951, o23x6789, o23x7952,
    o23x7953, o23x7954, o23x6790, o23x6791, o23x7046, o23x7955, o23x6792, o23x7118, o23x6794,
    o23x7956, o23x7957, o23x7102, o23x6795, o23x7958, o23x7959, o23x6796, o23x7960, o23x6797,
    o23x7961, o23x6798] q23x11f1Part0020 q23x11f1Part0041 q23x11f1Part0062 q23x11f1Part0083)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0085 : Tree := (.leaf [o23x6872, o23x8028, o23x6806,
    o23x7967, o23x8037])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0086 : Tree := (.leaf [o23x6855,o23x8036,o23x8037])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0087 : Tree := (.leaf [o23x6855,o23x6856])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0088 : Tree := (.leaf [o23x8036,o23x8037])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0089 : Tree := (.split [o23x7988, o23x6833, o23x8076,
    o23x6803, o23x7966, o23x6824, o23x8077, o23x8078, o23x6788,
   o23x6839, o23x6902] q23x11f1Part0085 q23x11f1Part0086 q23x11f1Part0087 q23x11f1Part0088)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0090 : Tree := (.leaf [o23x6855, o23x8036, o23x8016,
    o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0091 : Tree := (.leaf [o23x6855,o23x8036])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0092 : Tree := (.leaf [o23x6855,o23x8053,o23x8016])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0093 : Tree := (.leaf [o23x8036,o23x6878,o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0094 : Tree := (.split [o23x7962, o23x6799, o23x7988,
    o23x6833, o23x8077, o23x8078, o23x6926, o23x8079,
   o23x8037, o23x6856] q23x11f1Part0090 q23x11f1Part0091 q23x11f1Part0092 q23x11f1Part0093)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0095 : Tree := (.leaf [o23x6833, o23x6803])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0098 : Tree := (.leaf [o23x6833,o23x8037])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0099 : Tree := (.split [o23x6855, o23x6799, o23x7988,
    o23x8077, o23x6908, o23x6839, o23x8016, o23x6922,
   o23x8079, o23x6856] q23x11f1Part0095 q23x11f1Part0096 q23x11f1Part0097 q23x11f1Part0098)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0100 : Tree := (.leaf [o23x7988, o23x7966])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0102 : Tree := (.leaf [o23x7988,o23x6856])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0104 : Tree := (.split [o23x8036, o23x7962, o23x6833,
    o23x7946, o23x8078, o23x6926, o23x8080, o23x6902,
   o23x8017, o23x8037] q23x11f1Part0100 q23x11f1Part0101 q23x11f1Part0102 q23x11f1Part0103)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0105 : Tree := (.split [o23x7983, o23x6816, o23x7936,
    o23x6897, o23x8070, o23x6780, o23x8071, o23x6898,
   o23x8072, o23x8073, o23x6900, o23x7971, o23x8074, o23x6958, o23x6952, o23x8075]
    q23x11f1Part0089 q23x11f1Part0094 q23x11f1Part0099 q23x11f1Part0104)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0110 : Tree := (.split [o23x6855, o23x8036, o23x7936,
    o23x6780, o23x6927, o23x6907,
   o23x6838, o23x8091, o23x8092, o23x8093, o23x8037] q23x11f1Part0106 q23x11f1Part0107
    q23x11f1Part0108 q23x11f1Part0109)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0115 : Tree := (.split [o23x6855, o23x8036, o23x8094,
    o23x7084, o23x8053, o23x6920, o23x7921, o23x6878,
   o23x6927, o23x8093, o23x8037] q23x11f1Part0111 q23x11f1Part0112 q23x11f1Part0113
    q23x11f1Part0114)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0116 : Tree := (.leaf [o23x6924,
   o23x6927])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0117 : Tree := (.leaf [o23x8036,o23x8095,o23x6927])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0118 : Tree := (.leaf [o23x8095,o23x6924])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0119 : Tree := (.leaf [o23x8036,o23x6878,o23x6927,o23x8092])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0120 : Tree := (.split [o23x6855, o23x6780, o23x8053,
    o23x6920, o23x6838, o23x8093, o23x6856] q23x11f1Part0116 q23x11f1Part0117 q23x11f1Part0118
    q23x11f1Part0119)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0121 : Tree := (.leaf [o23x8096,
   o23x8093])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0122 : Tree := (.leaf [o23x6855,o23x6919,o23x8093])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0123 : Tree := (.leaf [o23x6855,o23x8053,o23x6838,o23x8093])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0124 : Tree := (.leaf [o23x6919,o23x8096])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0125 : Tree := (.split [o23x8036, o23x7936, o23x7921,
    o23x6878, o23x6927, o23x8092, o23x8037] q23x11f1Part0121 q23x11f1Part0122 q23x11f1Part0123
    q23x11f1Part0124)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0126 : Tree := (.split [o23x7962, o23x6911, o23x8081,
    o23x6799, o23x7988, o23x6818, o23x7989, o23x6833,
   o23x8082, o23x6912, o23x7054, o23x8083, o23x6913, o23x8084, o23x8085, o23x6904, o23x8086,
   o23x6914, o23x7099, o23x8087, o23x8088, o23x7090, o23x6926, o23x6916, o23x8089, o23x8079,
   o23x8090, o23x6917] q23x11f1Part0110 q23x11f1Part0115 q23x11f1Part0120 q23x11f1Part0125)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0127 : Tree := (.leaf [o23x6816, o23x6821])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0128 : Tree := (.leaf [o23x6923])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0129 : Tree := (.leaf [o23x6821,o23x8092])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0130 : Tree := (.leaf [o23x6816])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0131 : Tree := (.split [o23x7983, o23x6908, o23x6924,
    o23x6959, o23x8016] q23x11f1Part0127 q23x11f1Part0128 q23x11f1Part0129 q23x11f1Part0130)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0132 : Tree := (.leaf [o23x8087,o23x6908])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0133 : Tree := (.leaf [o23x8087,o23x6908])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0134 : Tree := (.leaf [o23x6821,o23x8097])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0135 : Tree := (.leaf [o23x8087])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0136 : Tree := (.split
    [o23x6833,o23x6923,o23x6924,o23x7169,o23x8089] q23x11f1Part0132 q23x11f1Part0133
    q23x11f1Part0134 q23x11f1Part0135)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0137 : Tree := (.leaf [o23x7983])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0138 : Tree := (.leaf [o23x7163])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0139 : Tree := (.leaf [o23x7983])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0140 : Tree := (.leaf [o23x7983])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0141 : Tree := (.split [o23x6821,o23x8097,o23x6924,o23x6959]
    q23x11f1Part0137 q23x11f1Part0138 q23x11f1Part0139 q23x11f1Part0140)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0142 : Tree := (.leaf [o23x7983,o23x6908,o23x8016])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0143 : Tree := (.leaf
    [o23x6923,o23x6920,o23x8088,o23x6924,o23x6907])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0144 : Tree := (.leaf [o23x6923,o23x6908,o23x6924,o23x8016])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0145 : Tree := (.leaf
    [o23x8036,o23x8098,o23x6907,o23x8092,o23x8037])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0146 : Tree := (.split [o23x6833,o23x8087,o23x6926,o23x6959]
    q23x11f1Part0142 q23x11f1Part0143 q23x11f1Part0144 q23x11f1Part0145)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0147 : Tree := (.split [o23x6855, o23x8004, o23x6799,
    o23x7988, o23x7989, o23x6780, o23x6834, o23x8053,
   o23x6912, o23x6913, o23x6898, o23x8085, o23x6904, o23x8086, o23x6914, o23x7099, o23x8077,
   o23x6935, o23x7971, o23x6838, o23x8093, o23x8079, o23x6921, o23x6856, o23x8075]
    q23x11f1Part0131 q23x11f1Part0136 q23x11f1Part0141 q23x11f1Part0146)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0148 : Tree := (.leaf [o23x7983, o23x8006])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0149 : Tree := (.leaf [o23x8102])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0150 : Tree := (.leaf [o23x7983])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0151 : Tree := (.leaf [o23x8006,o23x6838])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0152 : Tree := (.split [o23x6816, o23x7946, o23x8096,
    o23x6902, o23x8101] q23x11f1Part0148 q23x11f1Part0149 q23x11f1Part0150 q23x11f1Part0151)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0153 : Tree := (.leaf [o23x7099,o23x7946])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0154 : Tree := (.leaf [o23x7099,o23x7946])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0155 : Tree := (.leaf [o23x7099])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0156 : Tree := (.leaf [o23x8006,o23x7946])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0157 : Tree := (.split
    [o23x7988,o23x8102,o23x8096,o23x6916,o23x8103] q23x11f1Part0153 q23x11f1Part0154
    q23x11f1Part0155 q23x11f1Part0156)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0158 : Tree := (.leaf [o23x6816,o23x7946,o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0159 : Tree := (.leaf
    [o23x8102,o23x7921,o23x8096,o23x7090,o23x8091])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0160 : Tree := (.leaf
    [o23x6855,o23x7090,o23x6838,o23x8091,o23x8090])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0161 : Tree := (.leaf [o23x8102,o23x7946,o23x8096,o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0162 : Tree := (.split [o23x7988,o23x7099,o23x8079,o23x8101]
    q23x11f1Part0158 q23x11f1Part0159 q23x11f1Part0160 q23x11f1Part0161)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0163 : Tree := (.leaf [o23x6816])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0164 : Tree := (.leaf [o23x7917])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0165 : Tree := (.leaf [o23x6816])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0166 : Tree := (.leaf [o23x6816])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0167 : Tree := (.split [o23x8006,o23x7946,o23x8096,o23x8101]
    q23x11f1Part0163 q23x11f1Part0164 q23x11f1Part0165 q23x11f1Part0166)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0168 : Tree := (.split [o23x8036, o23x6844, o23x7962,
    o23x7936, o23x6818, o23x6833, o23x8009, o23x8082,
   o23x6912, o23x7054, o23x8083, o23x8071, o23x8084, o23x8086, o23x6878, o23x8087, o23x8099,
   o23x8078, o23x6900, o23x6926, o23x6927, o23x8100, o23x8092, o23x6952, o23x8037]
    q23x11f1Part0152 q23x11f1Part0157 q23x11f1Part0162 q23x11f1Part0167)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0169 : Tree := (.split [o23x6853, o23x8033, o23x8022,
    o23x6850, o23x6879, o23x6846, o23x8023, o23x8059,
   o23x8060, o23x6776, o23x7935, o23x6880, o23x6822, o23x6881, o23x7937, o23x6779, o23x7997,
   o23x8061, o23x8057, o23x6882, o23x7998, o23x6883, o23x7942, o23x7999, o23x8062, o23x6835,
   o23x8010, o23x6884, o23x8063, o23x8064, o23x6885, o23x6886, o23x6887, o23x8065, o23x6888,
   o23x8066, o23x6875, o23x6890, o23x8067, o23x8068, o23x8031, o23x6893, o23x8035, o23x8069]
    q23x11f1Part0105 q23x11f1Part0126 q23x11f1Part0147 q23x11f1Part0168)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0170 : Tree := (.leaf [o23x6648])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0172 : Tree := (.leaf [o23x6648])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0173 : Tree := (.leaf [o23x6648])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0174 : Tree := (.split [o23x7841, o23x6862, o23x6934,
    o23x8056, o23x7021, o23x6937] q23x11f1Part0170 q23x11f1Part0171 q23x11f1Part0172
    q23x11f1Part0173)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0175 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0176 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0177 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0178 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0179 : Tree := (.split
    [o23x8033,o23x6850,o23x6880,o23x6934,o23x8009] q23x11f1Part0175 q23x11f1Part0176
    q23x11f1Part0177 q23x11f1Part0178)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0180 : Tree := (.leaf [o23x8056])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0181 : Tree := (.leaf [o23x6913])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0182 : Tree := (.leaf [o23x7021,o23x6989])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0183 : Tree := (.leaf [o23x8033])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0184 : Tree := (.split
    [o23x7841,o23x6862,o23x6934,o23x8119,o23x7981,o23x6937,o23x8120] q23x11f1Part0180
    q23x11f1Part0181 q23x11f1Part0182 q23x11f1Part0183)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0185 : Tree := (.leaf [o23x7841,
   o23x6648, o23x6937])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0186 : Tree := (.leaf [o23x8033,o23x7841,o23x6850])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0187 : Tree := (.leaf [o23x8033,o23x7841,o23x6934,o23x6937])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0188 : Tree := (.leaf [o23x8022,o23x6850,o23x7021])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0189 : Tree := (.split [o23x6862, o23x7942, o23x6900,
    o23x6874, o23x6856, o23x6858, o23x8040] q23x11f1Part0185 q23x11f1Part0186 q23x11f1Part0187
    q23x11f1Part0188)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0190 : Tree := (.split [o23x8003, o23x6853, o23x6817,
   o23x7844, o23x6821, o23x7935, o23x8028, o23x6799, o23x6800, o23x8055, o23x7938, o23x8057,
   o23x8053, o23x6784, o23x8051, o23x6825, o23x7031, o23x6786, o23x8001, o23x8115, o23x7012,
   o23x8045, o23x7953, o23x8116, o23x7024, o23x6945, o23x8117, o23x6797, o23x8118]
    q23x11f1Part0174 q23x11f1Part0179 q23x11f1Part0184 q23x11f1Part0189)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0191 : Tree := (.leaf [o23x8009])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0192 : Tree := (.leaf [o23x8009])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0193 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0194 : Tree := (.leaf [o23x8009])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0195 : Tree := (.split [o23x8003, o23x6941, o23x8124]
    q23x11f1Part0191 q23x11f1Part0192 q23x11f1Part0193 q23x11f1Part0194)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0196 : Tree := (.leaf [o23x8003])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0197 : Tree := (.leaf [o23x8003,o23x6898,o23x8063])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0198 : Tree := (.leaf [o23x8003,o23x8063])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0199 : Tree := (.leaf [o23x8009])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0200 : Tree := (.split
    [o23x6879,o23x8060,o23x7935,o23x8055,o23x6835,o23x8125,o23x6886] q23x11f1Part0196
    q23x11f1Part0197 q23x11f1Part0198 q23x11f1Part0199)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0201 : Tree := (.leaf [o23x6941])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0202 : Tree := (.leaf [o23x8063])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0203 : Tree := (.leaf [o23x6941,o23x8063])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0204 : Tree := (.leaf [o23x6941])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0205 : Tree := (.split [o23x8003,o23x8126,o23x8125]
    q23x11f1Part0201 q23x11f1Part0202 q23x11f1Part0203 q23x11f1Part0204)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0206 : Tree := (.leaf [o23x6941, o23x8041])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0207 : Tree := (.leaf [o23x6879])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0208 : Tree := (.leaf [o23x8003,o23x6879,o23x6941])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0209 : Tree := (.leaf [o23x6879])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0210 : Tree := (.split [o23x6816, o23x8060, o23x7935,
    o23x6951, o23x8009, o23x6835, o23x8125, o23x6886] q23x11f1Part0206 q23x11f1Part0207
    q23x11f1Part0208 q23x11f1Part0209)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0211 : Tree := (.split [o23x6853, o23x8033, o23x8022,
    o23x6850, o23x6821, o23x6776, o23x8081, o23x6799,
   o23x6880, o23x7989, o23x6939, o23x6831, o23x6780, o23x8061, o23x6802, o23x6934, o23x8053,
   o23x6912, o23x7999, o23x8121, o23x8024, o23x8001, o23x8122, o23x8077, o23x8123, o23x6924,
   o23x8079, o23x8035, o23x8069] q23x11f1Part0195 q23x11f1Part0200 q23x11f1Part0205
    q23x11f1Part0210)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0212 : Tree := (.leaf [o23x7935, o23x6946, o23x6989,
    o23x7981, o23x8117])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0213 : Tree := (.leaf [o23x6850,o23x7935])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0214 : Tree := (.leaf [o23x6924,o23x6946,o23x7035,o23x6692])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0215 : Tree := (.leaf [o23x6850,o23x7935])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0216 : Tree := (.split [o23x7841, o23x6800, o23x8051,
    o23x6994, o23x7012, o23x7953,
   o23x7102] q23x11f1Part0212 q23x11f1Part0213 q23x11f1Part0214 q23x11f1Part0215)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0217 : Tree := (.leaf [o23x8033, o23x8131])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0218 : Tree := (.leaf [o23x8033,o23x8126,o23x8063])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0219 : Tree := (.leaf [o23x6800,o23x8126,o23x8131])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0220 : Tree := (.leaf [o23x8033])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0221 : Tree := (.split [o23x8022, o23x6850, o23x8122,
    o23x8130, o23x7012, o23x7072, o23x7035, o23x6677] q23x11f1Part0217 q23x11f1Part0218
    q23x11f1Part0219 q23x11f1Part0220)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0222 : Tree := (.leaf [o23x6692])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0223 : Tree := (.leaf [o23x6692])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0224 : Tree := (.leaf [o23x6692])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0226 : Tree := (.split
    [o23x7841,o23x6850,o23x6817,o23x6800,o23x8051,o23x8132,o23x7012] q23x11f1Part0222
    q23x11f1Part0223 q23x11f1Part0224 q23x11f1Part0225)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0227 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0228 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0229 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0230 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0231 : Tree := (.split [o23x8033,o23x6850,o23x7935,o23x6784]
    q23x11f1Part0227 q23x11f1Part0228 q23x11f1Part0229 q23x11f1Part0230)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0232 : Tree := (.split [o23x8003, o23x6853, o23x6938,
    o23x8127, o23x8028, o23x8081, o23x6799, o23x6880,
   o23x8055, o23x7938, o23x6941, o23x8124, o23x6934, o23x8053, o23x6912, o23x6913, o23x8024,
   o23x6992, o23x7031, o23x8001, o23x8115, o23x7160, o23x8045, o23x8119, o23x8128, o23x8129,
   o23x6937, o23x8120] q23x11f1Part0216 q23x11f1Part0221 q23x11f1Part0226 q23x11f1Part0231)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0233 : Tree := (.leaf [o23x8003])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0234 : Tree := (.leaf [o23x6853,o23x6846,o23x6951,o23x8035])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0235 : Tree := (.leaf [o23x8003,o23x6853])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0236 : Tree := (.leaf [o23x6846,o23x6888,o23x8017])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0237 : Tree := (.split [o23x7844, o23x6821, o23x6777,
    o23x6833, o23x6941, o23x6781, o23x8053,
   o23x7942, o23x7945, o23x8012, o23x8000, o23x6900, o23x8015, o23x6902, o23x8041]
    q23x11f1Part0233 q23x11f1Part0234 q23x11f1Part0235 q23x11f1Part0236)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0238 : Tree := (.leaf [o23x6801, o23x6833, o23x6941,
    o23x8124, o23x8014, o23x8041])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0239 : Tree := (.leaf [o23x6879,o23x8060,o23x8079])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0240 : Tree := (.leaf [o23x6941,o23x8124,o23x8079,o23x8041])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0241 : Tree := (.leaf [o23x6879,o23x8060,o23x6833,o23x6952])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0242 : Tree := (.split [o23x6853, o23x6846, o23x6951,
    o23x6904, o23x8121, o23x6886, o23x6900, o23x8035] q23x11f1Part0238 q23x11f1Part0239
    q23x11f1Part0240 q23x11f1Part0241)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0244 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0246 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0247 : Tree := (.split
    [o23x8003,o23x6853,o23x8055,o23x6941,o23x8124] q23x11f1Part0243 q23x11f1Part0244
    q23x11f1Part0245 q23x11f1Part0246)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0248 : Tree := (.leaf [o23x7844, o23x7967])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0249 : Tree := (.leaf [o23x7967,o23x6952])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0250 : Tree := (.leaf [o23x7844,o23x8041])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0251 : Tree := (.leaf [o23x6872,o23x7967])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0252 : Tree := (.split [o23x6853, o23x6846, o23x6951,
    o23x6801, o23x6833, o23x8076, o23x8000, o23x6886,
   o23x8014, o23x6900, o23x6902, o23x8035] q23x11f1Part0248 q23x11f1Part0249 q23x11f1Part0250
    q23x11f1Part0251)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0253 : Tree := (.split [o23x8033, o23x6816, o23x8022,
    o23x6850, o23x7935, o23x8028, o23x6799, o23x7936,
   o23x7938, o23x7997, o23x8009, o23x6803, o23x6784, o23x6823, o23x6835, o23x8024, o23x8010,
   o23x6785, o23x6848, o23x7991, o23x7947, o23x7072, o23x6893, o23x6940, o23x8069, o23x6856,
   o23x8133] q23x11f1Part0237 q23x11f1Part0242 q23x11f1Part0247 q23x11f1Part0252)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0254 : Tree := (.split [o23x7983, o23x6855, o23x6849,
    o23x8004, o23x8023, o23x8005, o23x6822, o23x7988,
   o23x8104, o23x6779, o23x6834, o23x8008, o23x6882, o23x7998, o23x8052, o23x6883, o23x7941,
   o23x8011, o23x6809, o23x8013, o23x8105, o23x8064, o23x6908, o23x7085, o23x8054, o23x6887,
   o23x6837, o23x7971, o23x8106, o23x6929, o23x8030, o23x8107, o23x8108, o23x6959, o23x6839,
   o23x8016, o23x6931, o23x6840, o23x6891, o23x8109, o23x8092, o23x8110, o23x8031, o23x6922,
   o23x8101, o23x6903, o23x8111, o23x6895, o23x6870, o23x8075, o23x8112, o23x8113, o23x6964,
   o23x8114, o23x8047, o23x6842, o23x6795, o23x7959] q23x11f1Part0190 q23x11f1Part0211
    q23x11f1Part0232 q23x11f1Part0253)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0255 : Tree := (.leaf [o23x7845])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0257 : Tree := (.leaf [o23x7845])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0258 : Tree := (.leaf [o23x7845])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0259 : Tree := (.split [o23x6965, o23x7984, o23x8144,
    o23x6706, o23x7901, o23x8145] q23x11f1Part0255 q23x11f1Part0256 q23x11f1Part0257
    q23x11f1Part0258)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0260 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0261 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0262 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0263 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0264 : Tree := (.split
    [o23x6853,o23x8022,o23x8060,o23x6834,o23x8144] q23x11f1Part0260 q23x11f1Part0261
    q23x11f1Part0262 q23x11f1Part0263)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0265 : Tree := (.leaf [o23x6965,
   o23x7845, o23x8145])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0266 : Tree := (.leaf [o23x6853,o23x6965,o23x8022])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0267 : Tree := (.leaf [o23x8022,o23x6850,o23x7901])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0268 : Tree := (.leaf [o23x6853,o23x6965,o23x8144,o23x8145])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0269 : Tree := (.split [o23x7984, o23x6784, o23x7973,
    o23x8037, o23x6966, o23x8146, o23x8044] q23x11f1Part0265 q23x11f1Part0266 q23x11f1Part0267
    q23x11f1Part0268)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0270 : Tree := (.leaf [o23x6706])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0271 : Tree := (.leaf [o23x8084])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0272 : Tree := (.leaf [o23x6853])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0273 : Tree := (.leaf [o23x7901,o23x7912])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0274 : Tree := (.split
    [o23x6965,o23x7984,o23x8144,o23x6744,o23x8145,o23x6966,o23x8147] q23x11f1Part0270
    q23x11f1Part0271 q23x11f1Part0272 q23x11f1Part0273)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0275 : Tree := (.split [o23x6829, o23x8033, o23x8006,
   o23x6649, o23x7914, o23x7962, o23x6872, o23x6776, o23x6778, o23x6757, o23x7964, o23x6882,
   o23x7942, o23x6878, o23x7945, o23x7986, o23x7991, o23x6820, o23x6711, o23x8140, o23x8141,
   o23x7118, o23x6877, o23x6969, o23x6950, o23x7980, o23x8142, o23x8143, o23x7960]
    q23x11f1Part0259 q23x11f1Part0264 q23x11f1Part0269 q23x11f1Part0274)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0276 : Tree := (.leaf [o23x6834])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0277 : Tree := (.leaf [o23x6834])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0278 : Tree := (.leaf [o23x6834])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0279 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0280 : Tree := (.split [o23x6829, o23x6749, o23x8149]
    q23x11f1Part0276 q23x11f1Part0277 q23x11f1Part0278 q23x11f1Part0279)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0281 : Tree := (.leaf [o23x6829])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0282 : Tree := (.leaf [o23x6829,o23x8071,o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0283 : Tree := (.leaf [o23x6834])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0284 : Tree := (.leaf [o23x6829,o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0285 : Tree := (.split
    [o23x8059,o23x6776,o23x6880,o23x6757,o23x8010,o23x6773,o23x8063] q23x11f1Part0281
    q23x11f1Part0282 q23x11f1Part0283 q23x11f1Part0284)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0286 : Tree := (.leaf [o23x8149, o23x6861])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0287 : Tree := (.leaf [o23x8059])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0288 : Tree := (.leaf [o23x8059])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0289 : Tree := (.leaf [o23x6829,o23x8059,o23x8149])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0290 : Tree := (.split [o23x7983, o23x6776, o23x6880,
    o23x8150, o23x6834, o23x8010, o23x6773, o23x8063] q23x11f1Part0286 q23x11f1Part0287
    q23x11f1Part0288 q23x11f1Part0289)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0291 : Tree := (.leaf [o23x8149])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0292 : Tree := (.leaf [o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0293 : Tree := (.leaf [o23x8149])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0294 : Tree := (.leaf [o23x8149,o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0295 : Tree := (.split [o23x6829,o23x6760,o23x6773]
    q23x11f1Part0291 q23x11f1Part0292 q23x11f1Part0293 q23x11f1Part0294)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0296 : Tree := (.split [o23x6853, o23x8033, o23x8022,
    o23x6850, o23x8006, o23x7962, o23x6911, o23x8060,
   o23x7935, o23x7963, o23x6881, o23x7936, o23x8049, o23x8148, o23x6818, o23x8144, o23x6883,
   o23x8086, o23x6878, o23x6906, o23x6847, o23x8078, o23x6711, o23x7085, o23x8096, o23x8106,
   o23x6926, o23x6875, o23x6890] q23x11f1Part0280 q23x11f1Part0285 q23x11f1Part0290
    q23x11f1Part0295)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0297 : Tree := (.leaf [o23x6829])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0298 : Tree := (.leaf [o23x8033,o23x8023,o23x8150,o23x6890])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0299 : Tree := (.leaf [o23x8023,o23x6839,o23x8031])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0300 : Tree := (.leaf [o23x6829,o23x8033])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0301 : Tree := (.split [o23x8006, o23x6649, o23x7988,
    o23x7939, o23x6802, o23x7940, o23x8149,
   o23x6784, o23x6878, o23x6809, o23x6925, o23x6837, o23x7971, o23x6861, o23x8016]
    q23x11f1Part0297 q23x11f1Part0298 q23x11f1Part0299 q23x11f1Part0300)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0302 : Tree := (.leaf [o23x7988, o23x8029, o23x6749,
    o23x8149, o23x6837, o23x6861])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0303 : Tree := (.leaf [o23x8059,o23x6880,o23x6926])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0304 : Tree := (.leaf [o23x8059,o23x6880,o23x7988,o23x8075])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0305 : Tree := (.leaf [o23x6749,o23x8149,o23x6926,o23x6861])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0306 : Tree := (.split [o23x8033, o23x8023, o23x8150,
    o23x8083, o23x6906, o23x8063, o23x7971, o23x6890] q23x11f1Part0302 q23x11f1Part0303
    q23x11f1Part0304 q23x11f1Part0305)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0307 : Tree := (.leaf [o23x6649, o23x6806])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0308 : Tree := (.leaf [o23x6806,o23x8075])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0309 : Tree := (.leaf [o23x8028,o23x6806])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0310 : Tree := (.leaf [o23x6649,o23x6861])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0311 : Tree := (.split [o23x8033, o23x8023, o23x7988,
    o23x8029, o23x8150, o23x6824, o23x8063, o23x8064,
   o23x6837, o23x7971, o23x6890, o23x6839] q23x11f1Part0307 q23x11f1Part0308 q23x11f1Part0309
    q23x11f1Part0310)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0312 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0313 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0314 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0315 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0316 : Tree := (.split
    [o23x6829,o23x8033,o23x6757,o23x6749,o23x8149] q23x11f1Part0312 q23x11f1Part0313
    q23x11f1Part0314 q23x11f1Part0315)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0317 : Tree := (.split [o23x6853, o23x7983, o23x8022,
    o23x6850, o23x7962, o23x6872, o23x6776, o23x6822,
   o23x6778, o23x6780, o23x6834, o23x7998, o23x7942, o23x7966, o23x7944, o23x6835, o23x6847,
   o23x8010, o23x8025, o23x6825, o23x6787, o23x6875, o23x8074, o23x8067, o23x8034, o23x8037,
   o23x6896] q23x11f1Part0301 q23x11f1Part0306 q23x11f1Part0311 q23x11f1Part0316)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0318 : Tree := (.leaf [o23x6776, o23x8155, o23x7912,
    o23x6950, o23x6966])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0319 : Tree := (.leaf [o23x8022,o23x6776])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0320 : Tree := (.leaf [o23x8022,o23x6776])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0321 : Tree := (.leaf [o23x8155,o23x8096,o23x8156,o23x7886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0322 : Tree := (.split [o23x6965, o23x7964, o23x6820,
    o23x7867, o23x8140, o23x7118,
   o23x7958] q23x11f1Part0318 q23x11f1Part0319 q23x11f1Part0320 q23x11f1Part0321)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0323 : Tree := (.leaf [o23x6853, o23x6775])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0324 : Tree := (.leaf [o23x6853,o23x6760,o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0325 : Tree := (.leaf [o23x6853])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0326 : Tree := (.leaf [o23x7964,o23x6775,o23x6760])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0327 : Tree := (.split [o23x8022, o23x6850, o23x7085,
    o23x8140, o23x8157, o23x8034, o23x8156, o23x8158] q23x11f1Part0323 q23x11f1Part0324
    q23x11f1Part0325 q23x11f1Part0326)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0328 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0329 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0330 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0331 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0332 : Tree := (.split [o23x6853,o23x8022,o23x6776,o23x7942]
    q23x11f1Part0328 q23x11f1Part0329 q23x11f1Part0330 q23x11f1Part0331)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0333 : Tree := (.leaf [o23x7886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0334 : Tree := (.leaf [o23x7886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0335 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0336 : Tree := (.leaf [o23x7886])
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0337 : Tree := (.split
    [o23x6965,o23x8022,o23x7914,o23x7964,o23x6758,o23x6820,o23x8140] q23x11f1Part0333
    q23x11f1Part0334 q23x11f1Part0335 q23x11f1Part0336)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0338 : Tree := (.split [o23x6829, o23x8033, o23x6703,
    o23x8151, o23x7962, o23x6911, o23x8060, o23x6872,
   o23x6778, o23x6757, o23x8144, o23x6749, o23x8149, o23x8084, o23x8086, o23x6878, o23x6847,
   o23x7986, o23x8152, o23x6711, o23x8153, o23x8141, o23x8154, o23x6744, o23x6877, o23x8145,
   o23x6976, o23x8147] q23x11f1Part0322 q23x11f1Part0327 q23x11f1Part0332 q23x11f1Part0337)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0339 : Tree := (.split [o23x8027, o23x6816, o23x8036,
    o23x6846, o23x6844, o23x6954, o23x7937, o23x6827,
   o23x7997, o23x6833, o23x8057, o23x6909, o23x8009, o23x6783, o23x7999, o23x6860, o23x6823,
   o23x6808, o23x8012, o23x6873, o23x6955, o23x8122, o23x7946, o23x8000, o23x6910, o23x8014,
   o23x6900, o23x8123, o23x8065, o23x8015, o23x6956, o23x8080, o23x6888, o23x6957, o23x6838,
   o23x8134, o23x6958, o23x8135, o23x6959, o23x8136, o23x6961, o23x7037, o23x7995, o23x6902,
   o23x8017, o23x8101, o23x8026, o23x8018, o23x8137, o23x6952, o23x8043, o23x7957, o23x7103,
   o23x7996, o23x8138, o23x8139, o23x6962, o23x6798] q23x11f1Part0275 q23x11f1Part0296
    q23x11f1Part0317 q23x11f1Part0338)
/-- Generated certificate helper. -/
noncomputable def q23x11f1Part0340 : Tree := (.split [] q23x11f1Part0084
    q23x11f1Part0169 q23x11f1Part0254 q23x11f1Part0339)

/-- Generated certificate tree. -/
noncomputable def q23x11f1 : Tree := q23x11f1Part0340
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
