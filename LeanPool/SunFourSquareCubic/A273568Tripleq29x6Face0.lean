/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x6f0` for the tripleq29x6face0 case. -/
noncomputable def q29x6f0_part_0000 : Tree := (.leaf [o29x5163])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0001 : Tree := (.leaf [o29x5163,o29x5078])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0002 : Tree := (.leaf [o29x5163])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0003 : Tree := (.leaf [o29x5078,o29x6951])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0004 : Tree := (.split [o29x6946,
    o29x6947, o29x5099, o29x6948, o29x5136, o29x6949, o29x5052, o29x5210, o29x6950]
    q29x6f0_part_0000 q29x6f0_part_0001 q29x6f0_part_0002 q29x6f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0005 : Tree := (.leaf [o29x6946, o29x6947])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0006 : Tree := (.leaf [o29x6955])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0007 : Tree := (.leaf [o29x6956,o29x6950,o29x6957])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0008 : Tree := (.leaf [o29x6947,o29x6958,o29x5060])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0009 : Tree := (.split [o29x5099, o29x6948, o29x5136,
    o29x5052, o29x5210, o29x5054, o29x5077, o29x6952,
   o29x5082, o29x5083, o29x6953, o29x5085, o29x5066, o29x6954, o29x5086, o29x5067] q29x6f0_part_0005
    q29x6f0_part_0006 q29x6f0_part_0007 q29x6f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0010 : Tree := (.leaf [o29x6946, o29x6964, o29x6947,
    o29x5726])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0011 : Tree := (.leaf [o29x6946,o29x6964,o29x6948])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0012 : Tree := (.leaf [o29x6946,o29x6964])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0013 : Tree := (.leaf [o29x6946,o29x6947,o29x6948,o29x5078])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0014 : Tree := (.split [o29x5099, o29x6956, o29x5052,
    o29x5210, o29x6086, o29x6959, o29x5163, o29x6960,
   o29x6961, o29x5077, o29x6962, o29x6950, o29x5063, o29x6963, o29x5200, o29x5066, o29x5971,
   o29x6954] q29x6f0_part_0010 q29x6f0_part_0011 q29x6f0_part_0012 q29x6f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0015 : Tree := (.leaf [o29x6966, o29x6967, o29x6963,
    o29x6968])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0016 : Tree := (.leaf [o29x5099,o29x5052,o29x6966])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0017 : Tree := (.leaf [o29x5099,o29x5052,o29x6963])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0018 : Tree := (.leaf [o29x6966,o29x6968,o29x6969])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0019 : Tree := (.split [o29x6946, o29x6947, o29x6948,
    o29x5136, o29x6949, o29x5078, o29x6965, o29x6951] q29x6f0_part_0015 q29x6f0_part_0016
    q29x6f0_part_0017 q29x6f0_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0020 : Tree := (.split [o29x5006, o29x5236, o29x5007,
    o29x6914, o29x6915,
    o29x5010, o29x5011, o29x6916, o29x6917, o29x6918, o29x6919, o29x5014, o29x5137, o29x5017,
    o29x5018, o29x6920, o29x6921, o29x5020, o29x6922, o29x6923, o29x6924, o29x5024, o29x5104,
    o29x6925, o29x5108, o29x6926, o29x6927, o29x5031, o29x5032, o29x6928, o29x6929, o29x6930,
    o29x5937, o29x6931, o29x6076, o29x5038, o29x5953, o29x6932, o29x5438, o29x6933, o29x6934,
    o29x6935, o29x6936, o29x5045, o29x6937, o29x6938, o29x6939, o29x6940, o29x6941, o29x6942,
    o29x5048, o29x5049, o29x5050, o29x6943, o29x5143, o29x6944, o29x6945] q29x6f0_part_0004
    q29x6f0_part_0009 q29x6f0_part_0014 q29x6f0_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0021 : Tree := (.leaf [o29x5809, o29x6920,
   o29x5024, o29x5032, o29x6930, o29x6931, o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0022 : Tree := (.leaf [o29x6992, o29x6993, o29x6994,
    o29x6995, o29x5150, o29x5024, o29x5152, o29x6996,
   o29x5199, o29x6997])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0023 : Tree := (.leaf [o29x6992, o29x6956, o29x6993,
    o29x5093, o29x6920, o29x5150, o29x6996, o29x5199,
   o29x6997, o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0024 : Tree := (.leaf
    [o29x6994,o29x6995,o29x6998,o29x5024,o29x6955,o29x5032,o29x5152])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0025 : Tree := (.split [o29x5006, o29x5136, o29x5137,
    o29x6987, o29x6921, o29x5020, o29x6922,
   o29x5138, o29x6925, o29x6988, o29x5163, o29x6117, o29x6952, o29x6989, o29x5141, o29x6990,
   o29x6991, o29x6939, o29x6940, o29x6941, o29x5143, o29x6945] q29x6f0_part_0021 q29x6f0_part_0022
    q29x6f0_part_0023 q29x6f0_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0026 : Tree := (.leaf [o29x5136, o29x6993, o29x6995,
    o29x6922, o29x5138, o29x6117, o29x6952, o29x7006, o29x6945])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0027 : Tree := (.leaf
    [o29x7007,o29x6993,o29x5238,o29x7008,o29x6044])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0028 : Tree := (.leaf [o29x7007,o29x7009,o29x6993,o29x5138])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0029 : Tree := (.leaf
    [o29x7010,o29x5136,o29x6993,o29x7008,o29x5181])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0030 : Tree := (.split [o29x5006, o29x6992, o29x6999,
    o29x5161, o29x6994, o29x5162, o29x5093, o29x7000,
   o29x7001, o29x5163, o29x5152, o29x7002, o29x7003, o29x6996, o29x7004, o29x7005] q29x6f0_part_0026
    q29x6f0_part_0027 q29x6f0_part_0028 q29x6f0_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0031 : Tree := (.leaf [o29x6956, o29x5162, o29x7012,
    o29x6925, o29x6989, o29x6945])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0032 : Tree := (.leaf
    [o29x7013,o29x5161,o29x6918,o29x6994,o29x5162,o29x7012,o29x7014])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0033 : Tree := (.leaf [o29x7013, o29x5161, o29x6918,
    o29x7012, o29x5017, o29x7014, o29x6989, o29x7015,
   o29x5205, o29x6945])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0034 : Tree := (.leaf
    [o29x5161,o29x6956,o29x5162,o29x6925,o29x6117,o29x6952,o29x5143,o29x6945])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0035 : Tree := (.split [o29x5006, o29x6992, o29x7009,
    o29x6993, o29x5137, o29x5093, o29x5178, o29x6921,
   o29x7000, o29x5150, o29x6922, o29x5138, o29x5163, o29x5152, o29x6961, o29x5141, o29x6996,
   o29x6990, o29x6991, o29x7011, o29x5199, o29x6997, o29x6940, o29x5066, o29x6941] q29x6f0_part_0031
    q29x6f0_part_0032 q29x6f0_part_0033 q29x6f0_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0036 : Tree := (.leaf [o29x5006, o29x7010, o29x6921,
    o29x6111, o29x5953,
   o29x5141])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0037 : Tree := (.leaf
    [o29x7010,o29x6999,o29x6111,o29x7019,o29x5428,o29x7001,o29x5192])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0038 : Tree := (.leaf [o29x5006,o29x6999,o29x6921,o29x5141])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0039 : Tree := (.leaf
    [o29x7010,o29x6999,o29x6921,o29x6111,o29x6955,o29x7019,o29x5194])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0040 : Tree := (.split [o29x6992, o29x5136, o29x6915,
    o29x5161, o29x6994, o29x6995, o29x6922, o29x7008,
   o29x5138, o29x5024, o29x6925, o29x5152, o29x5089, o29x7016, o29x7002, o29x5139, o29x7003,
   o29x6117, o29x6996, o29x5188, o29x6997, o29x6939, o29x5424, o29x6941, o29x5220, o29x6951,
   o29x7017, o29x7018, o29x5860] q29x6f0_part_0036 q29x6f0_part_0037 q29x6f0_part_0038
    q29x6f0_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0041 : Tree := (.split [o29x5236, o29x5099, o29x6948,
    o29x5007, o29x5011, o29x6916, o29x6917, o29x5052,
   o29x5098, o29x5018, o29x6970, o29x6971, o29x6972, o29x6923, o29x6924, o29x6973, o29x6974,
   o29x5104, o29x5108, o29x6975, o29x6976, o29x5110, o29x6927, o29x5031, o29x5111, o29x5077,
   o29x5082, o29x5038, o29x6932, o29x6977, o29x6978, o29x5114, o29x5271, o29x5812, o29x5085,
   o29x5044, o29x6979, o29x6980, o29x6936, o29x5078, o29x5125, o29x6981, o29x5127, o29x6982,
   o29x5382, o29x6983, o29x6954, o29x6984, o29x5086, o29x6985, o29x5134, o29x6986, o29x5992,
   o29x6944] q29x6f0_part_0025 q29x6f0_part_0030 q29x6f0_part_0035 q29x6f0_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0042 : Tree := (.leaf [o29x5236, o29x6920, o29x5024,
    o29x5937, o29x5048])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0043 : Tree := (.leaf [o29x5236,o29x5150,o29x7011])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0044 : Tree := (.leaf
    [o29x7026,o29x5150,o29x7011,o29x7027,o29x5048])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0045 : Tree := (.leaf
    [o29x5236,o29x6920,o29x5024,o29x5937,o29x5048])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0046 : Tree := (.split [o29x6964, o29x6914, o29x7022,
    o29x5014, o29x6086, o29x5032, o29x6930,
   o29x6962, o29x7023, o29x7024, o29x5199, o29x6937, o29x5200, o29x7025, o29x6942, o29x6983,
   o29x5971, o29x6984, o29x6945] q29x6f0_part_0042 q29x6f0_part_0043 q29x6f0_part_0044
    q29x6f0_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0047 : Tree := (.leaf [o29x6914, o29x5108, o29x7025,
    o29x6942])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0048 : Tree := (.leaf [o29x6992,o29x7015,o29x7025])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0049 : Tree := (.leaf [o29x6914,o29x7015,o29x7025])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0050 : Tree := (.leaf [o29x6974,o29x5108,o29x6942,o29x6986])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0051 : Tree := (.split [o29x6964, o29x5236, o29x7022,
    o29x6993, o29x5150, o29x5110, o29x5082, o29x5339,
   o29x6996, o29x7011, o29x5199, o29x6945] q29x6f0_part_0047 q29x6f0_part_0048 q29x6f0_part_0049
    q29x6f0_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0052 : Tree := (.leaf [o29x6930, o29x6962, o29x7015,
    o29x6942, o29x7027, o29x6984])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0053 : Tree := (.leaf [o29x7015,o29x6984])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0054 : Tree := (.leaf
    [o29x7029,o29x6962,o29x7015,o29x7027,o29x5048])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0055 : Tree := (.leaf
    [o29x5236,o29x6930,o29x6937,o29x6942,o29x6983])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0056 : Tree := (.split [o29x6964, o29x6914, o29x7022,
    o29x7026, o29x5204, o29x6993, o29x5014, o29x5150,
   o29x5339, o29x7023, o29x6996, o29x7011, o29x5199, o29x5200, o29x7025, o29x7028, o29x6945]
    q29x6f0_part_0052 q29x6f0_part_0053 q29x6f0_part_0054 q29x6f0_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0057 : Tree := (.leaf [o29x6964, o29x6920, o29x5024,
    o29x6086])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0058 : Tree := (.leaf
    [o29x5136,o29x6993,o29x6920,o29x5150,o29x6996,o29x7011,o29x5199,o29x6939,o29x6986])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0059 : Tree := (.leaf
    [o29x6964,o29x7022,o29x5150,o29x6996,o29x7011,o29x5199,o29x7025,o29x5971])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0060 : Tree := (.leaf
    [o29x5136,o29x6920,o29x5024,o29x6952,o29x6931,o29x5438,o29x6939,o29x6986])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0061 : Tree := (.split [o29x5236, o29x6914, o29x5010,
    o29x6919, o29x5108, o29x5110, o29x5032, o29x5082,
   o29x6930, o29x6953, o29x6933, o29x6934, o29x6942, o29x6983, o29x5086, o29x6945] q29x6f0_part_0057
    q29x6f0_part_0058 q29x6f0_part_0059 q29x6f0_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0062 : Tree := (.split [o29x5006, o29x5099, o29x6948,
    o29x5007, o29x6915, o29x5011, o29x6916, o29x6917,
   o29x6918, o29x6956, o29x5137, o29x5052, o29x5093, o29x7012, o29x5017, o29x5018, o29x6921,
   o29x5020, o29x6922, o29x5277, o29x5138, o29x6924, o29x5104, o29x6925, o29x6988, o29x6975,
   o29x5163, o29x6976, o29x6927, o29x5031, o29x6961, o29x5081, o29x5139, o29x5077, o29x6076,
   o29x7020, o29x5038, o29x6989, o29x6932, o29x5141, o29x6978, o29x6990, o29x5812, o29x5063,
   o29x6936, o29x6957, o29x6940, o29x5066, o29x6941, o29x7021, o29x6954, o29x5050, o29x5067,
   o29x6944] q29x6f0_part_0046 q29x6f0_part_0051 q29x6f0_part_0056 q29x6f0_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0063 : Tree := (.leaf [o29x6946, o29x5018, o29x5104])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0064 : Tree := (.leaf
    [o29x7035,o29x5018,o29x7036,o29x5104,o29x5038,o29x5233,o29x5086])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0065 : Tree := (.leaf
    [o29x5014,o29x5018,o29x5104,o29x5038,o29x6938,o29x5086])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0066 : Tree := (.leaf
    [o29x7035,o29x6949,o29x5018,o29x5225,o29x7003])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0067 : Tree := (.split [o29x7010, o29x5072, o29x6917,
    o29x6966,
   o29x6920, o29x5054, o29x6973, o29x5981, o29x6958, o29x5032, o29x6929, o29x6931, o29x6076,
   o29x5953, o29x5438, o29x6968, o29x6969, o29x6965, o29x6085, o29x5143, o29x6944] q29x6f0_part_0063
    q29x6f0_part_0064 q29x6f0_part_0065 q29x6f0_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0068 : Tree := (.leaf [o29x7039, o29x5104, o29x5032,
    o29x5429, o29x6931, o29x5953, o29x5141, o29x6965,
   o29x5143])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0069 : Tree := (.leaf
    [o29x5099,o29x6999,o29x5161,o29x6994,o29x7019,o29x5104])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0070 : Tree := (.leaf
    [o29x5099,o29x6994,o29x5104,o29x5032,o29x6929,o29x5077,o29x5953,o29x5141,o29x7040])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0071 : Tree := (.leaf
    [o29x6999,o29x6994,o29x7036,o29x7019,o29x5032,o29x5429,o29x7041])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0072 : Tree := (.split [o29x7010, o29x6917, o29x6995,
    o29x6966, o29x5018, o29x7037, o29x7008, o29x6973,
   o29x5981, o29x6958, o29x5152, o29x7003, o29x5181, o29x6968, o29x6969, o29x7038, o29x6944]
    q29x6f0_part_0068 q29x6f0_part_0069 q29x6f0_part_0070 q29x6f0_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0073 : Tree := (.leaf [o29x6947, o29x6966, o29x6920,
    o29x5054, o29x6958, o29x5060])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0074 : Tree := (.leaf
    [o29x7010,o29x6994,o29x6920,o29x6958,o29x5152,o29x5077,o29x6986])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0075 : Tree := (.leaf [o29x6920,o29x5077,o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0076 : Tree := (.leaf
    [o29x7010,o29x6966,o29x6920,o29x7037,o29x6958])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0077 : Tree := (.split [o29x5099, o29x5809, o29x5052,
    o29x5018, o29x6973, o29x5104, o29x5032, o29x6929,
   o29x6931, o29x6076, o29x5038, o29x5953, o29x5141, o29x5438, o29x5233, o29x6940, o29x5086,
   o29x5143, o29x6944] q29x6f0_part_0073 q29x6f0_part_0074 q29x6f0_part_0075 q29x6f0_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0078 : Tree := (.leaf [o29x5072, o29x6917, o29x6920,
    o29x5054, o29x6973, o29x5953,
   o29x7042, o29x7041, o29x6944])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0079 : Tree := (.leaf
    [o29x7007,o29x6917,o29x7019,o29x6973,o29x7043,o29x5152])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0080 : Tree := (.leaf
    [o29x5072,o29x6917,o29x5018,o29x6920,o29x6973,o29x5152,o29x5953,o29x6944])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0081 : Tree := (.leaf [o29x7007,o29x7044,o29x5072,o29x7043])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0082 : Tree := (.split [o29x7010, o29x7035, o29x6995,
    o29x6966, o29x7039, o29x7036, o29x5225, o29x7008,
   o29x5981, o29x6958, o29x5032, o29x5429, o29x7003, o29x5181, o29x5418, o29x5438, o29x6968,
   o29x6969, o29x6965] q29x6f0_part_0078 q29x6f0_part_0079 q29x6f0_part_0080 q29x6f0_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0083 : Tree := (.split [o29x5006, o29x5236, o29x6948,
    o29x5007, o29x5136, o29x6915, o29x7030, o29x5073,
   o29x6919, o29x5137, o29x5098, o29x5016, o29x6998, o29x6921, o29x6970, o29x5210, o29x6922,
   o29x6923, o29x5138, o29x5024, o29x6955, o29x7031, o29x6974, o29x6925, o29x5428, o29x5108,
   o29x6975, o29x7032, o29x6976, o29x5110, o29x6927, o29x5031, o29x5089, o29x6928, o29x5139,
   o29x6117, o29x6952, o29x5082, o29x5937, o29x6932, o29x5083, o29x7033, o29x5812, o29x5142,
   o29x5085, o29x6934, o29x6936, o29x5078, o29x6981, o29x6939, o29x7034, o29x6941, o29x5220,
   o29x5049, o29x6951, o29x7018, o29x5860] q29x6f0_part_0067 q29x6f0_part_0072 q29x6f0_part_0077
    q29x6f0_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0084 : Tree := (.split [o29x4941, o29x4942, o29x6885,
    o29x4945, o29x4947, o29x4948, o29x4949,
    o29x6886, o29x4951, o29x5407, o29x4954, o29x6887, o29x4956, o29x4957, o29x6888, o29x4959,
    o29x6889, o29x4960, o29x4961, o29x6890, o29x4962, o29x6891, o29x4964, o29x4966, o29x6892,
    o29x6893, o29x6894, o29x4968, o29x5432, o29x4971, o29x5356, o29x5417, o29x6895, o29x4974,
    o29x6896, o29x6897, o29x4976, o29x4980, o29x4981, o29x4982, o29x4983, o29x6898, o29x4985,
    o29x4987, o29x6899, o29x5254, o29x6900, o29x6901, o29x6902, o29x6144, o29x4991, o29x6903,
    o29x6904, o29x6905, o29x6906, o29x6907, o29x4997, o29x4998, o29x6908, o29x6909, o29x6910,
    o29x6911, o29x6912, o29x6913] q29x6f0_part_0020 q29x6f0_part_0041 q29x6f0_part_0062
    q29x6f0_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0085 : Tree := (.leaf [o29x5162, o29x5282, o29x7064,
    o29x5114,
   o29x5283, o29x5044, o29x6983, o29x7065])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0086 : Tree := (.leaf
    [o29x7010,o29x5284,o29x7066,o29x5282,o29x7037,o29x7065])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0087 : Tree := (.leaf
    [o29x7066,o29x5282,o29x7064,o29x6044,o29x7005])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0088 : Tree := (.leaf
    [o29x7010,o29x5284,o29x5282,o29x7037,o29x7064,o29x5044,o29x7065])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0089 : Tree := (.split [o29x6917, o29x6993, o29x4948,
    o29x6995, o29x7059, o29x6970, o29x7060, o29x7061,
   o29x5473, o29x7062, o29x6951, o29x7063] q29x6f0_part_0085 q29x6f0_part_0086 q29x6f0_part_0087
    q29x6f0_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0090 : Tree := (.leaf [o29x7010, o29x6917,
   o29x7062])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0091 : Tree := (.leaf [o29x7010,o29x7067,o29x7068])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0092 : Tree := (.leaf [o29x6917,o29x7067,o29x5304,o29x5378])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0093 : Tree := (.leaf [o29x7010,o29x7067,o29x7068])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0094 : Tree := (.split [o29x5295, o29x5297, o29x5284,
    o29x7066, o29x5282, o29x7061] q29x6f0_part_0090 q29x6f0_part_0091 q29x6f0_part_0092
    q29x6f0_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0095 : Tree := (.leaf [o29x4948, o29x6970, o29x6044,
    o29x5473, o29x5469])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0096 : Tree := (.leaf [o29x5297,o29x5311])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0097 : Tree := (.leaf [o29x5297,o29x5311,o29x5469])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0098 : Tree := (.leaf [o29x5297,o29x4948,o29x6970,o29x5469])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0099 : Tree := (.split [o29x5284, o29x6917, o29x7066,
    o29x6993, o29x5282, o29x7069, o29x4959, o29x7061,
   o29x5378, o29x7070] q29x6f0_part_0095 q29x6f0_part_0096 q29x6f0_part_0097 q29x6f0_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0100 : Tree := (.leaf [o29x5446, o29x6111, o29x5473,
    o29x5044])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0101 : Tree := (.leaf [o29x5295,o29x5606,o29x7067])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0102 : Tree := (.leaf [o29x5297,o29x6993,o29x7061])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0103 : Tree := (.leaf [o29x5295,o29x5606])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0104 : Tree := (.split [o29x7010, o29x5284, o29x6917,
    o29x5282, o29x7037, o29x6970, o29x7060, o29x7071,
   o29x7072, o29x7068, o29x7065] q29x6f0_part_0100 q29x6f0_part_0101 q29x6f0_part_0102
    q29x6f0_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0105 : Tree := (.split [o29x5006, o29x5099, o29x6948,
    o29x5007, o29x6916, o29x6918, o29x6919, o29x5052, o29x5093,
   o29x5018, o29x6971, o29x7000, o29x4956, o29x6923, o29x7019, o29x6890, o29x5151, o29x6927,
   o29x5269, o29x5082, o29x7057, o29x5271, o29x5272, o29x7058, o29x5125, o29x5382, o29x6910]
    q29x6f0_part_0089 q29x6f0_part_0094 q29x6f0_part_0099 q29x6f0_part_0104)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0106 : Tree := (.leaf [o29x5099, o29x5053, o29x4956,
    o29x7068])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0107 : Tree := (.leaf
    [o29x5329,o29x5099,o29x7088,o29x5330,o29x7089,o29x7068])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0108 : Tree := (.leaf [o29x5099,o29x5330,o29x5378])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0109 : Tree := (.leaf
    [o29x5329,o29x5099,o29x7088,o29x5330,o29x4956,o29x7068])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0110 : Tree := (.split [o29x5006, o29x7010, o29x5007,
    o29x6916, o29x5282] q29x6f0_part_0106 q29x6f0_part_0107 q29x6f0_part_0108 q29x6f0_part_0109)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0111 : Tree := (.leaf [o29x6916])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0112 : Tree := (.leaf [o29x7092,o29x7093])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0113 : Tree := (.leaf [o29x7092,o29x6143,o29x7093,o29x5378])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0114 : Tree := (.leaf [o29x6916,o29x7068,o29x7093])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0115 : Tree := (.split [o29x7010, o29x5329, o29x7088,
    o29x5330, o29x5608, o29x5311, o29x7090, o29x7089,
   o29x7091] q29x6f0_part_0111 q29x6f0_part_0112 q29x6f0_part_0113 q29x6f0_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0116 : Tree := (.leaf [o29x5006, o29x6916, o29x7094])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0117 : Tree := (.leaf [o29x7010,o29x7088,o29x7094,o29x7092])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0118 : Tree := (.leaf
    [o29x5006,o29x6918,o29x7095,o29x7094,o29x5608])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0119 : Tree := (.leaf [o29x7010,o29x7088,o29x6916])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0120 : Tree := (.split [o29x5099, o29x5330, o29x5282,
    o29x5053, o29x7019, o29x5311, o29x7090, o29x6143,
   o29x7089, o29x5378] q29x6f0_part_0116 q29x6f0_part_0117 q29x6f0_part_0118 q29x6f0_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0121 : Tree := (.leaf [o29x5007, o29x5108])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0122 : Tree := (.leaf [o29x5608,o29x7091])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0123 : Tree := (.leaf [o29x5007,o29x7091])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0124 : Tree := (.leaf [o29x5007,o29x5108])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0125 : Tree := (.split [o29x7010, o29x5329, o29x7088,
    o29x6916, o29x5330, o29x5414, o29x7090, o29x7089,
   o29x7068] q29x6f0_part_0121 q29x6f0_part_0122 q29x6f0_part_0123 q29x6f0_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0126 : Tree := (.split [o29x5295, o29x7073, o29x7074,
    o29x5297, o29x5606, o29x5284, o29x7075, o29x5093,
   o29x7076, o29x5178, o29x5321, o29x7077, o29x5343, o29x7078, o29x7060, o29x5151, o29x7079,
   o29x7080, o29x7081, o29x5325, o29x7067, o29x5326, o29x7082, o29x7057, o29x7083, o29x7084,
   o29x7085, o29x7033, o29x5304, o29x5272, o29x5327, o29x7086, o29x5090, o29x5188, o29x6174,
   o29x6175, o29x7087] q29x6f0_part_0110 q29x6f0_part_0115 q29x6f0_part_0120 q29x6f0_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0127 : Tree := (.leaf [o29x7026, o29x7013, o29x7099,
    o29x5272])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0128 : Tree := (.leaf [o29x5295,o29x5304])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0129 : Tree := (.leaf
    [o29x7026,o29x7013,o29x7094,o29x5343,o29x7099])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0130 : Tree := (.leaf [o29x7019,o29x5343,o29x5272])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0131 : Tree := (.split [o29x6948,
   o29x5204, o29x6916, o29x6917, o29x6919, o29x4956, o29x4959, o29x6927, o29x5269] q29x6f0_part_0127
    q29x6f0_part_0128 q29x6f0_part_0129 q29x6f0_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0132 : Tree := (.leaf [o29x6916, o29x7093])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0133 : Tree := (.leaf
    [o29x7095,o29x7067,o29x5327,o29x7089,o29x7093])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0134 : Tree := (.leaf [o29x5073,o29x7093])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0135 : Tree := (.leaf [o29x6916,o29x7019,o29x7067])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0136 : Tree := (.split [o29x5295, o29x5204, o29x7094,
    o29x5321, o29x7060, o29x7079, o29x5304, o29x5272] q29x6f0_part_0132 q29x6f0_part_0133
    q29x6f0_part_0134 q29x6f0_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0137 : Tree := (.leaf [o29x6948, o29x7026, o29x6888,
   o29x7103, o29x5269])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0138 : Tree := (.leaf [o29x5295,o29x5321,o29x5304])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0139 : Tree := (.leaf [o29x5295,o29x6948,o29x7104,o29x5304])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0140 : Tree := (.leaf
    [o29x5295,o29x6948,o29x5269,o29x5304,o29x5272])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0141 : Tree := (.split [o29x5204, o29x7013, o29x5073,
    o29x6917, o29x7094, o29x6041, o29x5343, o29x4959,
   o29x7100, o29x7099, o29x7101, o29x7102, o29x5344] q29x6f0_part_0137 q29x6f0_part_0138
    q29x6f0_part_0139 q29x6f0_part_0140)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0142 : Tree := (.leaf [o29x6948, o29x6917, o29x7067,
    o29x5125])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0143 : Tree := (.leaf [o29x7094,o29x7067])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0144 : Tree := (.leaf [o29x7094])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0145 : Tree := (.leaf [o29x7010,o29x7094,o29x7067])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0146 : Tree := (.split [o29x5295, o29x6916, o29x6919,
    o29x7019, o29x7060, o29x5269, o29x5304, o29x5272,
   o29x6898] q29x6f0_part_0142 q29x6f0_part_0143 q29x6f0_part_0144 q29x6f0_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0147 : Tree := (.split [o29x5006, o29x5099, o29x5007,
    o29x7074, o29x5297, o29x5284, o29x6918, o29x7066,
   o29x6993, o29x5093, o29x5282, o29x7076, o29x5053, o29x5018, o29x6971, o29x7000, o29x6890,
   o29x5151, o29x5311, o29x5173, o29x5338, o29x7061, o29x7057, o29x7096, o29x7097, o29x5090,
   o29x5914, o29x5087, o29x5378, o29x7098, o29x7070, o29x5132, o29x6161] q29x6f0_part_0131
    q29x6f0_part_0136 q29x6f0_part_0141 q29x6f0_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0148 : Tree := (.leaf [o29x5099, o29x6948, o29x6923,
    o29x5877])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0149 : Tree := (.leaf [o29x5006,o29x5329,o29x5809,o29x7086])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0150 : Tree := (.leaf [o29x5006,o29x5329,o29x5099])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0151 : Tree := (.leaf [o29x5329,o29x5809,o29x6885,o29x7086])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0152 : Tree := (.split [o29x7109, o29x5093, o29x6927,
    o29x5981, o29x7072, o29x7110, o29x7067,
   o29x7111, o29x7112, o29x7113, o29x6981] q29x6f0_part_0148 q29x6f0_part_0149 q29x6f0_part_0150
    q29x6f0_part_0151)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0153 : Tree := (.leaf [o29x5006, o29x5809,
   o29x6927])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0154 : Tree := (.leaf [o29x7073])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0155 : Tree := (.leaf [o29x7073,o29x6927,o29x5326])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0156 : Tree := (.leaf [o29x7073,o29x5809,o29x6927])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0157 : Tree := (.split [o29x5329, o29x7088, o29x5093,
    o29x5981, o29x7080, o29x7067, o29x7111, o29x7083,
   o29x5773, o29x7086, o29x6104, o29x6175, o29x5644, o29x5877] q29x6f0_part_0153 q29x6f0_part_0154
    q29x6f0_part_0155 q29x6f0_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0158 : Tree := (.leaf [o29x5329, o29x5099,
   o29x7072])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0159 : Tree := (.leaf [o29x5329,o29x7088,o29x5178,o29x6004])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0160 : Tree := (.leaf [o29x5329,o29x5099,o29x5053,o29x5178])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0161 : Tree := (.leaf [o29x5329,o29x7088,o29x5981])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0162 : Tree := (.split [o29x5006, o29x5093, o29x5282,
    o29x6927, o29x7067, o29x7086] q29x6f0_part_0158 q29x6f0_part_0159 q29x6f0_part_0160
    q29x6f0_part_0161)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0163 : Tree := (.leaf [o29x5093])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0164 : Tree := (.leaf [o29x6175,o29x5877])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0165 : Tree := (.leaf [o29x6175,o29x5877])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0167 : Tree := (.split [o29x5329, o29x5809, o29x7088,
    o29x6927, o29x7114, o29x6023, o29x7110, o29x7067,
   o29x7111, o29x7083, o29x5327, o29x7086, o29x7115] q29x6f0_part_0163 q29x6f0_part_0164
    q29x6f0_part_0165 q29x6f0_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0168 : Tree := (.split [o29x5295, o29x7010, o29x5007,
    o29x7074, o29x5297, o29x5606, o29x5284, o29x6916,
   o29x6919, o29x7076, o29x4956, o29x5343, o29x5108, o29x5307, o29x7078, o29x7060, o29x5151,
   o29x5173, o29x5269, o29x5414, o29x7105, o29x7082, o29x7057, o29x7090, o29x7106, o29x5304,
   o29x5272, o29x5064, o29x6063, o29x5188, o29x7107, o29x6174, o29x5125, o29x7068, o29x7108,
   o29x5424] q29x6f0_part_0152 q29x6f0_part_0157 q29x6f0_part_0162 q29x6f0_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0169 : Tree := (.split [o29x7007, o29x6992, o29x5236,
    o29x5161, o29x5170, o29x5011, o29x6994, o29x5171,
   o29x4949, o29x7045, o29x5238, o29x7046, o29x7014, o29x7047, o29x7048, o29x7001, o29x5172,
   o29x7043, o29x5242, o29x4960, o29x4962, o29x5110, o29x7016, o29x6006, o29x5441, o29x5175,
   o29x5249, o29x5250, o29x7049, o29x5192, o29x7050, o29x5252, o29x4985, o29x5377, o29x7051,
   o29x5256, o29x6997, o29x7052, o29x5258, o29x6903, o29x6005, o29x7053, o29x6049, o29x5468,
   o29x6139, o29x7054, o29x5260, o29x5409, o29x5262, o29x5177, o29x7055, o29x7056] q29x6f0_part_0105
    q29x6f0_part_0126 q29x6f0_part_0147 q29x6f0_part_0168)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0171 : Tree := (.leaf [o29x7127,o29x7128])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0172 : Tree := (.leaf [o29x7127,o29x7128])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0173 : Tree := (.leaf [o29x7014])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0174 : Tree := (.split [o29x7029, o29x6914, o29x5010,
    o29x5797, o29x4956, o29x7125, o29x4968, o29x7126,
   o29x6989, o29x6907, o29x5200, o29x7027, o29x5048] q29x6f0_part_0170 q29x6f0_part_0171
    q29x6f0_part_0172 q29x6f0_part_0173)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0175 : Tree := (.leaf [o29x7029, o29x5010,
   o29x6922])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0176 : Tree := (.leaf [o29x6992,o29x7029,o29x7129,o29x7130])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0177 : Tree := (.leaf [o29x7029,o29x5010,o29x7130,o29x7131])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0178 : Tree := (.leaf [o29x6992,o29x7029,o29x5138])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0179 : Tree := (.split [o29x7007, o29x7066, o29x7014,
    o29x4956, o29x5410, o29x5048] q29x6f0_part_0175 q29x6f0_part_0176 q29x6f0_part_0177
    q29x6f0_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0180 : Tree := (.leaf [o29x5345, o29x6914,
   o29x4956])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0181 : Tree := (.leaf [o29x5345,o29x4956,o29x7135])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0182 : Tree := (.leaf [o29x5345])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0183 : Tree := (.leaf [o29x7007,o29x6914,o29x4956])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0184 : Tree := (.split [o29x7029, o29x5010, o29x7014,
    o29x6922, o29x5370, o29x7127, o29x6989, o29x7132,
   o29x7128, o29x6907, o29x5200, o29x7133, o29x5048, o29x7134] q29x6f0_part_0180 q29x6f0_part_0181
    q29x6f0_part_0182 q29x6f0_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0185 : Tree := (.leaf [o29x7029, o29x5007, o29x6914,
    o29x5048])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0186 : Tree := (.leaf [o29x7007,o29x6992,o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0187 : Tree := (.leaf [o29x7007,o29x7029,o29x6914,o29x5048])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0188 : Tree := (.leaf [o29x6992,o29x5236,o29x5110,o29x7128])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0189 : Tree := (.split [o29x4951, o29x7014, o29x6922,
    o29x4956, o29x5138, o29x4968, o29x5082, o29x7126,
   o29x5410, o29x6907, o29x5050] q29x6f0_part_0185 q29x6f0_part_0186 q29x6f0_part_0187
    q29x6f0_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0190 : Tree := (.split [o29x6964, o29x4942, o29x6885,
    o29x7022, o29x7026, o29x5204, o29x7013, o29x5011, o29x4945,
   o29x5305, o29x6924, o29x6888, o29x7103, o29x7123, o29x6975, o29x4961, o29x5163, o29x6890,
   o29x6927, o29x6893, o29x5139, o29x5356, o29x7124, o29x6932, o29x5141, o29x6896, o29x5874,
   o29x5199, o29x5066, o29x4997, o29x7025, o29x5382, o29x7005, o29x7006, o29x6944, o29x5802]
    q29x6f0_part_0174 q29x6f0_part_0179 q29x6f0_part_0184 q29x6f0_part_0189)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0191 : Tree := (.leaf [o29x4942, o29x6041, o29x5410])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0192 : Tree := (.leaf [o29x6041])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0193 : Tree := (.leaf [o29x6041,o29x5410])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0194 : Tree := (.leaf [o29x5236,o29x5161,o29x6932,o29x5410])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0195 : Tree := (.split [o29x6964,
   o29x5011, o29x4945, o29x4956, o29x6888, o29x4964, o29x7025, o29x5382, o29x7005] q29x6f0_part_0191
    q29x6f0_part_0192 q29x6f0_part_0193 q29x6f0_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0196 : Tree := (.leaf [o29x6964, o29x5236, o29x6888,
   o29x7025, o29x7005])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0197 : Tree := (.leaf [o29x6964,o29x5236,o29x7025,o29x5344])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0198 : Tree := (.leaf [o29x6964,o29x7141,o29x7025])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0199 : Tree := (.leaf
    [o29x5236,o29x5297,o29x6888,o29x5343,o29x5269])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0200 : Tree := (.split [o29x7074, o29x5284, o29x5161,
    o29x7030, o29x7094, o29x6041, o29x7103, o29x7043,
   o29x5372, o29x5338, o29x7104, o29x7140, o29x7070] q29x6f0_part_0196 q29x6f0_part_0197
    q29x6f0_part_0198 q29x6f0_part_0199)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0201 : Tree := (.leaf [o29x5011, o29x4964, o29x5410])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0202 : Tree := (.leaf [o29x7030,o29x5388])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0203 : Tree := (.leaf
    [o29x5601,o29x5967,o29x5388,o29x5410,o29x7027])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0204 : Tree := (.leaf [o29x5011,o29x5388])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0205 : Tree := (.split [o29x6964, o29x7074, o29x7141,
    o29x6041, o29x5368, o29x5163, o29x7025, o29x7005] q29x6f0_part_0201 q29x6f0_part_0202
    q29x6f0_part_0203 q29x6f0_part_0204)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0206 : Tree := (.leaf [o29x7103, o29x4964, o29x7005])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0207 : Tree := (.leaf
    [o29x5297,o29x5284,o29x7094,o29x7103,o29x7070])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0208 : Tree := (.leaf [o29x6964,o29x7025])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0209 : Tree := (.leaf [o29x5297,o29x5284,o29x7005,o29x7070])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0210 : Tree := (.split [o29x5236, o29x7074, o29x5161,
    o29x5011, o29x4945, o29x4956, o29x6888, o29x7043,
   o29x6927] q29x6f0_part_0206 q29x6f0_part_0207 q29x6f0_part_0208 q29x6f0_part_0209)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0211 : Tree := (.split [o29x7007, o29x6992, o29x6885,
    o29x7026, o29x5204, o29x7013, o29x5170, o29x7129,
   o29x5305, o29x7066, o29x6994, o29x5052, o29x4949, o29x5282, o29x5238, o29x7014, o29x7069,
   o29x6924, o29x6890, o29x5151, o29x7136, o29x5249, o29x7137, o29x7138, o29x7096, o29x7099,
   o29x7050, o29x5377, o29x5199, o29x7101, o29x7139, o29x5409, o29x6161] q29x6f0_part_0195
    q29x6f0_part_0200 q29x6f0_part_0205 q29x6f0_part_0210)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0212 : Tree := (.leaf [o29x6885, o29x6975])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0213 : Tree := (.leaf [o29x6885,o29x5387])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0214 : Tree := (.leaf [o29x7144,o29x5387])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0215 : Tree := (.leaf [o29x6885,o29x6975])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0216 : Tree := (.split [o29x7029, o29x4942, o29x5010,
    o29x5011, o29x7143, o29x6893,
   o29x5967, o29x5141, o29x5066] q29x6f0_part_0212 q29x6f0_part_0213 q29x6f0_part_0214
    q29x6f0_part_0215)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0217 : Tree := (.leaf [o29x4942, o29x5010, o29x5011])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0218 : Tree := (.leaf
    [o29x7007,o29x5170,o29x5601,o29x6041,o29x7144])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0219 : Tree := (.leaf [o29x4942,o29x5010,o29x6041,o29x5897])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0220 : Tree := (.leaf [o29x7007,o29x5011,o29x6041])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0221 : Tree := (.split [o29x6992, o29x7129, o29x7066,
    o29x7143, o29x7069, o29x4964, o29x7136, o29x5967,
   o29x5066, o29x7145] q29x6f0_part_0217 q29x6f0_part_0218 q29x6f0_part_0219 q29x6f0_part_0220)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0222 : Tree := (.leaf [o29x5011, o29x5388, o29x5141])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0223 : Tree := (.leaf [o29x7136,o29x5388,o29x5897,o29x7145])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0224 : Tree := (.leaf [o29x5388,o29x5897])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0225 : Tree := (.leaf [o29x5011])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0226 : Tree := (.split [o29x7029, o29x4942, o29x5010,
    o29x7143, o29x7144, o29x7069, o29x5387, o29x5967,
   o29x5066] q29x6f0_part_0222 q29x6f0_part_0223 q29x6f0_part_0224 q29x6f0_part_0225)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0227 : Tree := (.leaf [o29x6992, o29x7029, o29x5010,
   o29x7143, o29x6927, o29x5141])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0228 : Tree := (.leaf [o29x6992,o29x7129,o29x7136])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0229 : Tree := (.leaf
    [o29x6992,o29x7029,o29x5010,o29x7129,o29x5967,o29x5141])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0230 : Tree := (.leaf [o29x6992,o29x7129,o29x6927,o29x5141])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0231 : Tree := (.split [o29x7007, o29x4942, o29x6885,
    o29x5011, o29x7066] q29x6f0_part_0227 q29x6f0_part_0228 q29x6f0_part_0229 q29x6f0_part_0230)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0232 : Tree := (.split [o29x6964, o29x5345, o29x7022,
    o29x7026, o29x5204, o29x7013, o29x5305, o29x7130,
   o29x7141, o29x5830, o29x7014, o29x5368, o29x7103, o29x4961, o29x5163, o29x6890, o29x4963,
   o29x5370, o29x5362, o29x7127, o29x5146, o29x7124, o29x7135, o29x5874, o29x5199, o29x7142,
   o29x5410, o29x5168, o29x5200, o29x4998, o29x7025, o29x7005, o29x7027, o29x5048, o29x7139,
   o29x5396, o29x6944] q29x6f0_part_0216 q29x6f0_part_0221 q29x6f0_part_0226 q29x6f0_part_0231)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0233 : Tree := (.leaf [o29x6964, o29x7022])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0234 : Tree := (.leaf [o29x7026,o29x5238,o29x5377])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0235 : Tree := (.leaf [o29x6964,o29x7022,o29x5410])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0236 : Tree := (.leaf [o29x7012,o29x6976,o29x5044,o29x6983])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0237 : Tree := (.split [o29x4942, o29x7013, o29x5161,
    o29x7066, o29x4947, o29x4948, o29x4957,
   o29x5138, o29x5163, o29x5141, o29x5812] q29x6f0_part_0233 q29x6f0_part_0234 q29x6f0_part_0235
    q29x6f0_part_0236)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0238 : Tree := (.leaf [o29x7026, o29x4948, o29x6970,
    o29x6979])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0239 : Tree := (.leaf [o29x7026,o29x7069,o29x6979])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0240 : Tree := (.leaf [o29x7026,o29x7069])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0241 : Tree := (.leaf
    [o29x4948,o29x6970,o29x6979,o29x7058,o29x7004])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0242 : Tree := (.split [o29x7013, o29x5161, o29x7066,
    o29x5282, o29x5238, o29x7043, o29x5311, o29x7136,
   o29x7099, o29x5377] q29x6f0_part_0238 q29x6f0_part_0239 q29x6f0_part_0240 q29x6f0_part_0241)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0243 : Tree := (.leaf [o29x4942, o29x5141,
   o29x5410])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0244 : Tree := (.leaf [o29x5161,o29x7136,o29x5410,o29x7025])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0245 : Tree := (.leaf [o29x4942,o29x5141,o29x5410])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0246 : Tree := (.leaf [o29x4942,o29x5161,o29x5175])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0247 : Tree := (.split [o29x6964, o29x7026, o29x7013,
    o29x7066, o29x5282, o29x5377] q29x6f0_part_0243 q29x6f0_part_0244 q29x6f0_part_0245
    q29x6f0_part_0246)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0248 : Tree := (.leaf [o29x4942, o29x7013, o29x7066,
    o29x4947,
   o29x5162, o29x5812, o29x6983])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0249 : Tree := (.leaf
    [o29x7066,o29x5162,o29x5282,o29x5272,o29x7058])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0250 : Tree := (.leaf
    [o29x4942,o29x7013,o29x7066,o29x4947,o29x5282,o29x5812])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0251 : Tree := (.leaf
    [o29x7066,o29x5162,o29x7064,o29x5812,o29x5272,o29x5044,o29x6983,o29x7063])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0252 : Tree := (.split [o29x5161, o29x4948, o29x5238,
    o29x6970, o29x5407, o29x6972, o29x5163, o29x5175,
   o29x5283, o29x4980, o29x5377, o29x7004] q29x6f0_part_0248 q29x6f0_part_0249 q29x6f0_part_0250
    q29x6f0_part_0251)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0253 : Tree := (.split [o29x7007, o29x6992, o29x5236,
    o29x6885, o29x5170, o29x5011, o29x4945, o29x6994,
   o29x5052, o29x4949, o29x7014, o29x7000, o29x4956, o29x6888, o29x6890, o29x5151, o29x5110,
   o29x6927, o29x4964, o29x5082, o29x6044, o29x5422, o29x6898, o29x5199, o29x6981, o29x7005,
   o29x6909] q29x6f0_part_0237 q29x6f0_part_0242 q29x6f0_part_0247 q29x6f0_part_0252)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0254 : Tree := (.split [o29x5006, o29x5099, o29x6948,
    o29x6916, o29x6917, o29x6918, o29x6993, o29x5171,
   o29x5093, o29x5018, o29x7046, o29x6971, o29x5150, o29x5277, o29x5201, o29x5104, o29x6988,
   o29x4959, o29x6889, o29x7116, o29x7117, o29x5347, o29x5077, o29x5348, o29x5339, o29x7023,
   o29x5416, o29x7020, o29x7061, o29x5176, o29x5038, o29x7015, o29x7118, o29x6996, o29x6978,
   o29x4976, o29x7119, o29x7097, o29x7120, o29x7121, o29x4985, o29x5254, o29x7011, o29x6957,
   o29x6940, o29x7062, o29x7098, o29x5351, o29x7122, o29x7054, o29x6954, o29x5132] q29x6f0_part_0190
    q29x6f0_part_0211 q29x6f0_part_0232 q29x6f0_part_0253)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0255 : Tree := (.leaf [o29x5006, o29x7044, o29x5072,
    o29x4959])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0256 : Tree := (.leaf
    [o29x7044,o29x5161,o29x6994,o29x6015,o29x6973,o29x5152,o29x5188,o29x7158])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0257 : Tree := (.leaf
    [o29x5006,o29x5161,o29x6973,o29x4959,o29x5152,o29x4964])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0258 : Tree := (.leaf
    [o29x7044,o29x5161,o29x6015,o29x7159,o29x5152,o29x5194,o29x5188,o29x7158,o29x7160])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0259 : Tree := (.split [o29x4942, o29x5628,
   o29x7039, o29x5016, o29x5210, o29x5407, o29x5225, o29x6922, o29x5024, o29x7156, o29x7031,
   o29x5031, o29x4966, o29x6892, o29x5937, o29x6902, o29x7157, o29x5220, o29x5947] q29x6f0_part_0255
    q29x6f0_part_0256 q29x6f0_part_0257 q29x6f0_part_0258)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0260 : Tree := (.leaf [o29x4942, o29x6015, o29x4947,
    o29x5210, o29x5024])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0261 : Tree := (.leaf [o29x6015,o29x7016,o29x7090])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0262 : Tree := (.leaf
    [o29x4942,o29x6015,o29x5018,o29x5024,o29x6973,o29x7016,o29x5791])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0263 : Tree := (.leaf
    [o29x5686,o29x6015,o29x5210,o29x5024,o29x7159,o29x7166])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0264 : Tree := (.split [o29x6992, o29x6914, o29x6994,
    o29x7000, o29x7156, o29x7001, o29x5152, o29x5732,
   o29x5441, o29x7161, o29x7162, o29x5188, o29x7158, o29x6997, o29x7068, o29x7163, o29x7164,
   o29x7157, o29x7165] q29x6f0_part_0260 q29x6f0_part_0261 q29x6f0_part_0262 q29x6f0_part_0263)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0265 : Tree := (.leaf [o29x4941, o29x5016, o29x5018,
    o29x7156, o29x7031, o29x4964, o29x5194])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0266 : Tree := (.leaf
    [o29x6992,o29x5018,o29x7156,o29x7001,o29x7016,o29x5732,o29x5120,o29x7158,o29x7068])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0267 : Tree := (.leaf
    [o29x6992,o29x4941,o29x6917,o29x5018,o29x7001,o29x4964])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0268 : Tree := (.leaf
    [o29x5225,o29x7156,o29x7031,o29x7001,o29x5937,o29x7162,o29x7158,o29x7068,o29x7163])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0269 : Tree := (.split [o29x4942, o29x5161, o29x6994,
    o29x4947, o29x5210, o29x5407, o29x6922, o29x5024,
   o29x6973, o29x5031, o29x5152, o29x4966, o29x6892, o29x5449, o29x6115, o29x5188, o29x5220,
   o29x5947] q29x6f0_part_0265 q29x6f0_part_0266 q29x6f0_part_0267 q29x6f0_part_0268)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0270 : Tree := (.leaf [o29x5628, o29x5617, o29x6994,
   o29x7039, o29x4966])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0271 : Tree := (.leaf
    [o29x6994,o29x7168,o29x7001,o29x5476,o29x7161,o29x6997])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0272 : Tree := (.leaf
    [o29x5628,o29x6994,o29x5016,o29x7001,o29x7161,o29x6997,o29x7165])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0273 : Tree := (.leaf [o29x5479,o29x6994,o29x7001])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0274 : Tree := (.split [o29x7044, o29x4942, o29x5161,
    o29x6015, o29x5210, o29x6922, o29x5024, o29x7156,
   o29x7159, o29x5152, o29x5732, o29x5441, o29x5937, o29x7167, o29x7162, o29x5188, o29x7158,
   o29x7163, o29x7164, o29x7157, o29x5220, o29x5947] q29x6f0_part_0270 q29x6f0_part_0271
    q29x6f0_part_0272 q29x6f0_part_0273)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0275 : Tree := (.split [o29x7007, o29x5236, o29x6948,
    o29x6885, o29x5136, o29x6915,
   o29x7030, o29x5073, o29x4945, o29x6107, o29x4948, o29x5232, o29x6966, o29x7150, o29x7036,
   o29x6887, o29x6111, o29x7008, o29x4956, o29x6923, o29x6955, o29x6974, o29x6925, o29x5428,
   o29x5108, o29x6975, o29x5268, o29x5110, o29x5981, o29x6958, o29x7072, o29x5429, o29x5089,
   o29x5430, o29x7105, o29x5768, o29x5082, o29x7151, o29x5435, o29x4980, o29x6968, o29x6934,
   o29x4987, o29x7152, o29x5125, o29x6965, o29x7153, o29x5855, o29x6981, o29x7154, o29x5049,
   o29x7065, o29x6984, o29x7155, o29x5396, o29x6912, o29x6985] q29x6f0_part_0259 q29x6f0_part_0264
    q29x6f0_part_0269 q29x6f0_part_0274)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0276 : Tree := (.leaf [o29x6915, o29x6015, o29x6958,
    o29x5768, o29x5791, o29x7163, o29x5855, o29x7157])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0277 : Tree := (.leaf
    [o29x5295,o29x5606,o29x7045,o29x7057,o29x5250,o29x7176,o29x5304,o29x6139])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0278 : Tree := (.leaf
    [o29x6915,o29x6015,o29x7045,o29x5238,o29x5768,o29x7057,o29x5250,o29x5791,o29x6139])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0279 : Tree := (.leaf [o29x5295,o29x6015,o29x7177,o29x6958])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0280 : Tree := (.split [o29x6948, o29x5809, o29x7088,
    o29x4945, o29x6923, o29x7156, o29x6975,
   o29x7161, o29x5085, o29x5851, o29x5044, o29x5758, o29x6981, o29x6054, o29x5049, o29x5443]
    q29x6f0_part_0276 q29x6f0_part_0277 q29x6f0_part_0278 q29x6f0_part_0279)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0281 : Tree := (.leaf [o29x6948, o29x5432, o29x5851,
    o29x5044, o29x6054])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0282 : Tree := (.leaf
    [o29x5329,o29x5327,o29x7086,o29x5256,o29x5991])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0283 : Tree := (.leaf [o29x5085,o29x5256])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0284 : Tree := (.leaf
    [o29x5085,o29x5851,o29x5327,o29x5256,o29x5991,o29x6054])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0285 : Tree := (.split [o29x5295, o29x5809, o29x7074,
    o29x5297, o29x5606, o29x7045, o29x5238, o29x7168,
   o29x7057, o29x5250, o29x7083, o29x7176, o29x5753, o29x5304, o29x5758, o29x7178, o29x6139]
    q29x6f0_part_0281 q29x6f0_part_0282 q29x6f0_part_0283 q29x6f0_part_0284)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0286 : Tree := (.leaf [o29x6121, o29x6975, o29x5851,
    o29x5791])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0287 : Tree := (.leaf [o29x5809,o29x5304,o29x5256])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0288 : Tree := (.leaf [o29x5099,o29x5304,o29x5256])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0289 : Tree := (.leaf [o29x5809,o29x6975,o29x5304,o29x5851])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0290 : Tree := (.split [o29x5295, o29x6948, o29x5606,
    o29x7045, o29x5238, o29x6923, o29x7057, o29x5250,
   o29x5758, o29x7052, o29x6981, o29x6139] q29x6f0_part_0286 q29x6f0_part_0287 q29x6f0_part_0288
    q29x6f0_part_0289)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0291 : Tree := (.leaf [o29x6948, o29x6015, o29x6958,
    o29x7086, o29x6965])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0292 : Tree := (.leaf
    [o29x5297,o29x7045,o29x5250,o29x5327,o29x7086])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0293 : Tree := (.leaf [o29x6948,o29x7045,o29x5250])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0294 : Tree := (.leaf
    [o29x6948,o29x6015,o29x6958,o29x7086,o29x6965])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0295 : Tree := (.split [o29x5295, o29x5809, o29x5606,
    o29x7168, o29x7156, o29x7177, o29x5432, o29x7057,
   o29x7083, o29x7176, o29x5085, o29x5753, o29x5304, o29x5851, o29x5044, o29x5758, o29x5991,
   o29x7178, o29x6054] q29x6f0_part_0291 q29x6f0_part_0292 q29x6f0_part_0293 q29x6f0_part_0294)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0296 : Tree := (.split [o29x7007, o29x6992, o29x5236,
    o29x6885, o29x5136, o29x5161, o29x5170, o29x5011,
   o29x6916, o29x7169, o29x5446, o29x6994, o29x5232, o29x7170, o29x6074, o29x7150, o29x7014,
   o29x7000, o29x6111, o29x7008, o29x4956, o29x5428, o29x7001, o29x5242, o29x5108, o29x7060,
   o29x7171, o29x5981, o29x7072, o29x5173, o29x7172, o29x6196, o29x7105, o29x7016, o29x6006,
   o29x5441, o29x7090, o29x7151, o29x7173, o29x7112, o29x5192, o29x7174, o29x5188, o29x5125,
   o29x5988, o29x6997, o29x7068, o29x7164, o29x6005, o29x5468, o29x5460, o29x7065, o29x7175,
   o29x6912] q29x6f0_part_0280 q29x6f0_part_0285 q29x6f0_part_0290 q29x6f0_part_0295)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0297 : Tree := (.leaf [o29x4941, o29x4942, o29x5232,
   o29x6976, o29x4964, o29x7041])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0298 : Tree := (.leaf [o29x7007,o29x4941,o29x5232,o29x5473])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0299 : Tree := (.leaf
    [o29x4941,o29x4942,o29x5104,o29x6925,o29x6976,o29x4964,o29x6954])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0300 : Tree := (.leaf
    [o29x7007,o29x4942,o29x5232,o29x6976,o29x7158,o29x7068])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0301 : Tree := (.split [o29x5099, o29x5136, o29x6915,
    o29x6917, o29x5018, o29x5407, o29x6955,
   o29x6973, o29x5428, o29x5981, o29x5031, o29x6958, o29x7072, o29x5111, o29x7105, o29x4966,
   o29x5077, o29x5768, o29x5038, o29x7151, o29x6896, o29x4980, o29x6968, o29x4987, o29x7152,
   o29x5793, o29x6969, o29x7153, o29x6139, o29x6944] q29x6f0_part_0297 q29x6f0_part_0298
    q29x6f0_part_0299 q29x6f0_part_0300)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0302 : Tree := (.leaf [o29x6917,
   o29x6074, o29x7064, o29x5428, o29x7162, o29x5758, o29x7153, o29x5855])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0303 : Tree := (.leaf [o29x5284, o29x5170, o29x6917,
    o29x7169, o29x5446, o29x5093, o29x5758, o29x5988,
   o29x5256, o29x7180])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0304 : Tree := (.leaf
    [o29x5284,o29x5170,o29x6917,o29x5446,o29x5093,o29x5018,o29x7064])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0305 : Tree := (.leaf
    [o29x5446,o29x6074,o29x7064,o29x5428,o29x5758,o29x5988])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0306 : Tree := (.split [o29x7007, o29x5099, o29x7130,
    o29x5232, o29x5052, o29x7045, o29x5287, o29x5238,
   o29x7014, o29x6973, o29x7060, o29x5981, o29x7072, o29x6196, o29x5441, o29x7057, o29x5038,
   o29x5250, o29x7090, o29x7151, o29x7068, o29x6139, o29x5442, o29x5460] q29x6f0_part_0302
    q29x6f0_part_0303 q29x6f0_part_0304 q29x6f0_part_0305)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0307 : Tree := (.leaf [o29x4942, o29x6915, o29x5238,
    o29x5031, o29x6892])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0308 : Tree := (.leaf [o29x5006,o29x5287,o29x5238,o29x7072])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0309 : Tree := (.leaf
    [o29x5006,o29x6993,o29x5238,o29x5031,o29x7058])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0310 : Tree := (.leaf
    [o29x6915,o29x5238,o29x5407,o29x5981,o29x7072,o29x6063,o29x5758,o29x7153,o29x5855])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0311 : Tree := (.split [o29x7007, o29x4941, o29x5099,
    o29x6917, o29x5052, o29x5018, o29x7064, o29x7014,
   o29x6973, o29x5104, o29x7060, o29x5111, o29x4966, o29x5473, o29x5272, o29x6139] q29x6f0_part_0307
    q29x6f0_part_0308 q29x6f0_part_0309 q29x6f0_part_0310)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0312 : Tree := (.leaf [o29x6107, o29x5018, o29x5407,
   o29x7156, o29x6973, o29x6958, o29x5089])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0313 : Tree := (.leaf [o29x5099, o29x6015, o29x7045,
    o29x6074, o29x5238, o29x7014, o29x7057, o29x5038,
   o29x7090, o29x6139])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0314 : Tree := (.leaf [o29x5099, o29x7045, o29x5018,
    o29x5238, o29x5407, o29x6973, o29x6958, o29x7057,
   o29x5038, o29x6139])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0315 : Tree := (.leaf
    [o29x6914,o29x6015,o29x7156,o29x6958,o29x7090,o29x7163,o29x6054])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0316 : Tree := (.split [o29x7007, o29x6915, o29x5447,
    o29x5232, o29x7170, o29x7150, o29x5428, o29x5242,
   o29x7060, o29x5981, o29x7072, o29x5441, o29x5768, o29x7151, o29x7162, o29x5758, o29x5988,
   o29x7068, o29x7153, o29x5855, o29x5442, o29x5460] q29x6f0_part_0312 q29x6f0_part_0313
    q29x6f0_part_0314 q29x6f0_part_0315)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0317 : Tree := (.split [o29x6992, o29x5236, o29x6948,
    o29x6885, o29x5161, o29x5011, o29x6916, o29x6994,
   o29x4948, o29x4949, o29x7059, o29x7000, o29x6887, o29x6111, o29x7008, o29x4956, o29x6923,
   o29x6121, o29x7001, o29x5108, o29x6975, o29x5110, o29x5173, o29x5152, o29x7016, o29x7002,
   o29x5082, o29x6932, o29x5465, o29x6977, o29x5192, o29x7161, o29x5085, o29x6898, o29x5044,
   o29x5791, o29x6980, o29x5188, o29x5078, o29x6901, o29x5125, o29x6997, o29x6981, o29x5127,
   o29x5468, o29x6983, o29x5469, o29x6909, o29x7065, o29x6984, o29x7179, o29x6912, o29x6985,
   o29x5992] q29x6f0_part_0301 q29x6f0_part_0306 q29x6f0_part_0311 q29x6f0_part_0316)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0318 : Tree := (.leaf [o29x5210, o29x5220, o29x5947])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0319 : Tree := (.leaf [o29x6992,o29x7000,o29x5754])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0320 : Tree := (.leaf [o29x6992,o29x5210,o29x7000])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0321 : Tree := (.leaf [o29x5210,o29x5220,o29x7182,o29x5754])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0322 : Tree := (.split [o29x5479, o29x5236, o29x5686,
    o29x6915,
   o29x5617, o29x5937, o29x4980, o29x6985] q29x6f0_part_0318 q29x6f0_part_0319 q29x6f0_part_0320
    q29x6f0_part_0321)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0323 : Tree := (.leaf [o29x5479, o29x5236, o29x5686,
    o29x6985])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0324 : Tree := (.leaf [o29x5479,o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0325 : Tree := (.leaf [o29x5479,o29x5295,o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0326 : Tree := (.leaf [o29x5479,o29x5295,o29x5686,o29x7183])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0327 : Tree := (.split [o29x6992, o29x6966, o29x6074,
    o29x7000, o29x7177, o29x5870, o29x7060, o29x5475,
   o29x6196, o29x7016, o29x7090, o29x7083, o29x7176, o29x5620, o29x5192, o29x5991, o29x5754,
   o29x7175, o29x5719] q29x6f0_part_0323 q29x6f0_part_0324 q29x6f0_part_0325 q29x6f0_part_0326)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0328 : Tree := (.leaf [o29x5686, o29x5024, o29x7166])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0329 : Tree := (.leaf [o29x6074,o29x6006,o29x5719])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0330 : Tree := (.leaf [o29x5089])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0331 : Tree := (.leaf [o29x5479,o29x5686])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0332 : Tree := (.split [o29x6992, o29x5236, o29x6915,
    o29x6966, o29x7000, o29x7159, o29x7016, o29x7090,
   o29x5192, o29x7161, o29x7174, o29x5855, o29x6981, o29x7154, o29x5443, o29x6984] q29x6f0_part_0328
    q29x6f0_part_0329 q29x6f0_part_0330 q29x6f0_part_0331)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0333 : Tree := (.leaf [o29x4980, o29x6985])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0334 : Tree := (.leaf [o29x7060])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0335 : Tree := (.leaf [o29x7060,o29x6985])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0336 : Tree := (.leaf [o29x7060])
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0337 : Tree := (.split [o29x5479, o29x6992, o29x5236,
    o29x5686, o29x6915, o29x5617, o29x6966, o29x7000,
   o29x5754] q29x6f0_part_0333 q29x6f0_part_0334 q29x6f0_part_0335 q29x6f0_part_0336)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0338 : Tree := (.split [o29x7007, o29x6948, o29x5809,
    o29x6885, o29x5136, o29x7088, o29x5161, o29x5170,
   o29x5011, o29x6916, o29x4945, o29x7169, o29x6994, o29x6015, o29x5232, o29x7170, o29x7168,
   o29x7150, o29x7008, o29x4956, o29x7156, o29x5428, o29x7001, o29x6975, o29x6022, o29x5110,
   o29x5981, o29x6958, o29x5173, o29x5430, o29x5732, o29x5432, o29x5476, o29x5441, o29x5768,
   o29x7181, o29x7151, o29x7112, o29x4981, o29x5851, o29x7086, o29x6934, o29x7162, o29x5188,
   o29x5758, o29x5125, o29x7158, o29x6997, o29x6965, o29x7163, o29x7164, o29x6054, o29x7157,
   o29x5049, o29x5444, o29x6912, o29x6080] q29x6f0_part_0322 q29x6f0_part_0327 q29x6f0_part_0332
    q29x6f0_part_0337)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0339 : Tree := (.split [o29x7010, o29x6999, o29x5007,
    o29x6919, o29x7109, o29x6995, o29x5098, o29x6886,
   o29x7037, o29x6970, o29x6971, o29x4954, o29x7019, o29x5172, o29x7043, o29x7116, o29x7078,
   o29x5151, o29x7117, o29x5413, o29x7071, o29x6927, o29x5269, o29x5414, o29x5415, o29x7110,
   o29x7003, o29x5181, o29x7146, o29x5416, o29x7147, o29x5417, o29x5418, o29x7111, o29x7106,
   o29x7085, o29x5039, o29x7148, o29x5271, o29x5422, o29x4982, o29x4983, o29x6936, o29x5423,
   o29x7149, o29x7108, o29x6904, o29x6937, o29x5189, o29x5424, o29x6906, o29x6012, o29x5382,
   o29x6908, o29x7054, o29x6951, o29x6943, o29x6911, o29x7055, o29x5426, o29x7056, o29x5134,
   o29x5190, o29x7018] q29x6f0_part_0275 q29x6f0_part_0296 q29x6f0_part_0317 q29x6f0_part_0338)
/-- Generated certificate helper. -/
noncomputable def q29x6f0_part_0340 : Tree := (.split [] q29x6f0_part_0084 q29x6f0_part_0169
    q29x6f0_part_0254 q29x6f0_part_0339)

/-- Generated certificate tree. -/
noncomputable def q29x6f0 : Tree := q29x6f0_part_0340
theorem okq29x6f0 : (covered 29 dirs29 (3, 0, 1) (1, 0, 0) (0, 1, 1) q29x6f0 |||
  (sunMask% [
      "24z18/8z144/172208z14/c4410c000000020801004001z13/c1000000000270034z14/18z199/",
      "2z202/48z13/2z83/80200008z114/1002z10/8z90/408z10/4z94/280008z148/80028008z56/",
      "a04420460000022z17/8z47/42z43/41z145/844z47/11z18/2z144/1d7fffez10/30000e00000",
      "1010000000808z10/61600082005400e401b806021030040016000100022z56/40000000008z36",
      "/1000040000000002086z39/4962z12/91z10/30000000006200010008z133/804004z15/8008z",
      "41/1z63/42z49/8z87/4002z11/2z361/812008z19/20102200b044z29/180200000110008z13/",
      "4z36/1z11/2z54/801z125/40005010006z18/8000002z23/12z20/20200021000008z18/az79/",
      "9000000001z21/18222z29/2000110002z20/188z10/82z70/1z62/2020000016z34/8z13/3z21",
      "/7106008004z291/82z35/4z23/50404z45/4100000000c08z17/1008z62/8az37/1400000001z",
      "204/3002z26/2002z71/4z390/8028z27/14z28/8z20/124404z20/10010008z11/2z11/808000",
      "00000420002z140/44z77/4z135/2000a000a001z15/4008z15/2z11/800000001048000002z17",
      "/1z21/40414z16/82z38/28z17/1080004z38/104z67/4z19/5z57/2004z28/8z76/50001z150/",
      "404000000a004z14/30000008z27/1400840080000044z16/1z49/4z180/104000040800008z34",
      "/4z38/1z20/2140028028005z26/800500000000028z30/8z10/4z13/42800500f000az23/2800",
      "0080000500001z42/8z125/22z77/2z25/228000005z13/9z33/2z52/44000008800001z24/4z3",
      "2/8z73/8z19/2z31/8z45/2z22/8z21/2z37/2140028028005z26/800500000000028z23/4z17/",
      "4z67/1402z10/8z63/52z57/4z29/8008z70/1z315/220004z117/104008z29/6a441z21/81040",
      "0400000000120080000011242000090003050000000203010000002000004z54/4002z24/41z37",
      "/15z13/8z63/e20c419008z153/18z38/8z112/14z14/4z40/400001000001z376/6004z94/2z2",
      "47/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
