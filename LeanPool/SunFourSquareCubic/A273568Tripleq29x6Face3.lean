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


/-- Subdivision tree `q29x6f3` for the tripleq29x6face3 case. -/
noncomputable def q29x6f3_part_0000 : Tree := (.leaf [o29x5236, o29x6971])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0001 : Tree := (.leaf [o29x6971,o29x6073])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0002 : Tree := (.leaf [o29x7360,o29x5557])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0003 : Tree := (.leaf [o29x5236,o29x7360])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0004 : Tree := (.split [o29x5479,
    o29x6992, o29x5686, o29x7183, o29x7000, o29x5151, o29x7359, o29x5422, o29x4983, o29x5745]
    q29x6f3_part_0000 q29x6f3_part_0001 q29x6f3_part_0002 q29x6f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0005 : Tree := (.leaf [o29x5686])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0008 : Tree := (.leaf [o29x5686])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0009 : Tree := (.split
    [o29x5479,o29x5295,o29x6992,o29x7129,o29x7183,o29x6073] q29x6f3_part_0005 q29x6f3_part_0006
    q29x6f3_part_0007 q29x6f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0010 : Tree := (.leaf [o29x5557])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0011 : Tree := (.leaf [o29x6073])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0012 : Tree := (.leaf [o29x5557,o29x5996])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0013 : Tree := (.leaf [o29x5329])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0014 : Tree := (.split
    [o29x5479,o29x5295,o29x6992,o29x5686,o29x7183] q29x6f3_part_0010 q29x6f3_part_0011
    q29x6f3_part_0012 q29x6f3_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0015 : Tree := (.leaf [o29x5329, o29x7129, o29x5151,
    o29x5866])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0016 : Tree := (.leaf [o29x6992,o29x7000,o29x7060])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0017 : Tree := (.leaf [o29x5329,o29x7129,o29x7000,o29x5866])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0018 : Tree := (.leaf [o29x5329,o29x7129,o29x5866])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0019 : Tree := (.split [o29x5479, o29x5686, o29x7361,
    o29x7183, o29x6966, o29x5557, o29x7362, o29x7359,
   o29x5422] q29x6f3_part_0015 q29x6f3_part_0016 q29x6f3_part_0017 q29x6f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0020 : Tree := (.split [o29x7007, o29x7010,
    o29x6885, o29x5011, o29x6916, o29x5617, o29x4945, o29x6919, o29x5232, o29x6995, o29x4951,
    o29x7037, o29x7150, o29x6970, o29x7077, o29x7008, o29x5054, o29x7019, o29x5428, o29x7001,
    o29x5172, o29x7043, o29x7353, o29x5870, o29x6022, o29x5993, o29x7354, o29x6958, o29x5173,
    o29x5430, o29x5732, o29x5432, o29x7147, o29x7111, o29x7151, o29x7112, o29x5620, o29x5851,
    o29x7086, o29x6934, o29x7355, o29x5188, o29x7356, o29x5758, o29x7108, o29x6965, o29x4991,
    o29x7357, o29x5382, o29x5049, o29x7358, o29x5444, o29x5754, o29x6912] q29x6f3_part_0004
    q29x6f3_part_0009 q29x6f3_part_0014 q29x6f3_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0021 : Tree := (.leaf [o29x6015,
   o29x5993, o29x6958, o29x5432, o29x7057, o29x5192, o29x6965])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0022 : Tree := (.leaf
    [o29x5236,o29x7045,o29x5432,o29x7057,o29x5192,o29x5085])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0023 : Tree := (.leaf [o29x7365,o29x5996,o29x5192,o29x6965])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0024 : Tree := (.leaf
    [o29x7365,o29x5617,o29x6966,o29x5432,o29x5996])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0025 : Tree := (.split [o29x5007, o29x6074,
   o29x5428, o29x5151, o29x5620, o29x4982, o29x5851, o29x7086, o29x4991] q29x6f3_part_0021
    q29x6f3_part_0022 q29x6f3_part_0023 q29x6f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0026 : Tree := (.leaf [o29x5238, o29x5851])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0027 : Tree := (.leaf [o29x5238,o29x6139])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0028 : Tree := (.leaf [o29x5238])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0029 : Tree := (.leaf [o29x7365])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0030 : Tree := (.split [o29x5236, o29x5329, o29x5007,
    o29x5284, o29x7045, o29x5428, o29x7057, o29x7086,
   o29x5256] q29x6f3_part_0026 q29x6f3_part_0027 q29x6f3_part_0028 q29x6f3_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0031 : Tree := (.leaf [o29x4951,
   o29x5151, o29x7355])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0032 : Tree := (.leaf [o29x5236,o29x5007,o29x6175])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0033 : Tree := (.leaf [o29x5559,o29x7355,o29x5256])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0034 : Tree := (.leaf [o29x5559,o29x7355])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0035 : Tree := (.split [o29x5329, o29x7365, o29x7045,
    o29x7366, o29x5996, o29x7086, o29x6158] q29x6f3_part_0031 q29x6f3_part_0032 q29x6f3_part_0033
    q29x6f3_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0036 : Tree := (.leaf [o29x5479, o29x7183])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0037 : Tree := (.leaf [o29x5329,o29x4951,o29x6158])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0038 : Tree := (.leaf [o29x5329,o29x4951,o29x6158])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0039 : Tree := (.leaf [o29x5479,o29x7183])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0040 : Tree := (.split [o29x7365, o29x5617, o29x5151,
    o29x5559, o29x5996, o29x7086, o29x7355, o29x5758,
   o29x6965] q29x6f3_part_0036 q29x6f3_part_0037 q29x6f3_part_0038 q29x6f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0041 : Tree := (.split [o29x5295, o29x7007, o29x5296,
    o29x7010, o29x6885, o29x7074, o29x5606, o29x5011,
   o29x6916, o29x4945, o29x6919, o29x5232, o29x7008, o29x5054, o29x7043, o29x7177, o29x7060,
   o29x5173, o29x6073, o29x5732, o29x7082, o29x7111, o29x7151, o29x7363, o29x5271, o29x7112,
   o29x5304, o29x5327, o29x5188, o29x7108, o29x7178, o29x7364] q29x6f3_part_0025 q29x6f3_part_0030
    q29x6f3_part_0035 q29x6f3_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0042 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0043 : Tree := (.leaf [o29x6919,o29x6158])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0044 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0045 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0046 : Tree := (.split [o29x7007, o29x5011, o29x6073,
    o29x7111, o29x7363, o29x6965] q29x6f3_part_0042 q29x6f3_part_0043 q29x6f3_part_0044
    q29x6f3_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0047 : Tree := (.leaf [o29x6919, o29x7043])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0048 : Tree := (.leaf [o29x6919,o29x5638,o29x7369])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0049 : Tree := (.leaf [o29x7075,o29x6020,o29x5638,o29x6965])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0050 : Tree := (.leaf [o29x6020,o29x5638,o29x6965])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0051 : Tree := (.split [o29x7007, o29x5011, o29x6073,
    o29x5249, o29x7111, o29x7363, o29x6158, o29x5614] q29x6f3_part_0047 q29x6f3_part_0048
    q29x6f3_part_0049 q29x6f3_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0052 : Tree := (.leaf [o29x7007, o29x5249,
   o29x5698])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0053 : Tree := (.leaf [o29x7007,o29x5249,o29x7374,o29x7375])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0054 : Tree := (.leaf
    [o29x7376,o29x7377,o29x5330,o29x7080,o29x7378,o29x5613])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0055 : Tree := (.leaf [o29x5479,o29x7080])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0056 : Tree := (.split [o29x5284, o29x6020, o29x6073,
    o29x5638, o29x5998, o29x7370, o29x5734, o29x7363,
   o29x7128, o29x6965, o29x5614, o29x7371, o29x7372, o29x7373] q29x6f3_part_0052 q29x6f3_part_0053
    q29x6f3_part_0054 q29x6f3_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0057 : Tree := (.leaf [o29x5479,o29x7007,o29x5686])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0058 : Tree := (.split [o29x5295, o29x5296, o29x7010,
    o29x5329, o29x7365, o29x6885, o29x7074, o29x5606,
   o29x5617, o29x5054, o29x5870, o29x7367, o29x5993, o29x5173, o29x5559, o29x5732, o29x5323,
   o29x5996, o29x7057, o29x7151, o29x7086, o29x7355, o29x7107, o29x7368, o29x5643, o29x7051,
   o29x7364] q29x6f3_part_0046 q29x6f3_part_0051 q29x6f3_part_0056 q29x6f3_part_0057)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0059 : Tree := (.leaf [o29x6919,
   o29x7043, o29x5108, o29x5382])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0060 : Tree := (.leaf
    [o29x6919,o29x7129,o29x7001,o29x7043,o29x5422])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0061 : Tree := (.leaf [o29x7387,o29x6972,o29x7043,o29x7329])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0062 : Tree := (.leaf [o29x7387,o29x5108,o29x7330,o29x7329])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0063 : Tree := (.split [o29x7010, o29x5628, o29x5011,
    o29x4945, o29x5549,
   o29x6888, o29x7384, o29x7385, o29x5049, o29x7358, o29x7386, o29x5866] q29x6f3_part_0059
    q29x6f3_part_0060 q29x6f3_part_0061 q29x6f3_part_0062)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0064 : Tree := (.leaf [o29x6992, o29x7000, o29x7384,
    o29x5866])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0065 : Tree := (.leaf [o29x5295,o29x5296])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0066 : Tree := (.leaf [o29x5295,o29x5296])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0067 : Tree := (.leaf [o29x7387,o29x7001,o29x7384,o29x5866])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0068 : Tree := (.split [o29x7010, o29x5011, o29x4945,
    o29x7129, o29x6972, o29x7043, o29x7385, o29x5714,
   o29x5049, o29x7358] q29x6f3_part_0064 q29x6f3_part_0065 q29x6f3_part_0066 q29x6f3_part_0067)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0069 : Tree := (.leaf [o29x5600, o29x5011, o29x6972,
   o29x7384, o29x7385])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0070 : Tree := (.leaf [o29x5295,o29x5296])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0071 : Tree := (.leaf [o29x5295,o29x5296,o29x7384])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0072 : Tree := (.leaf
    [o29x5600,o29x5750,o29x7384,o29x7385,o29x7389])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0073 : Tree := (.split [o29x5628, o29x4945, o29x7387,
    o29x5549, o29x6888, o29x5652, o29x6020, o29x5638,
   o29x5514, o29x7388, o29x5049, o29x7329, o29x5866] q29x6f3_part_0069 q29x6f3_part_0070
    q29x6f3_part_0071 q29x6f3_part_0072)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0074 : Tree := (.leaf [o29x5108,
   o29x5283, o29x7386])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0075 : Tree := (.leaf [o29x5011,o29x5652,o29x7386])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0076 : Tree := (.leaf [o29x5750,o29x5652,o29x5283])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0077 : Tree := (.leaf
    [o29x5589,o29x5750,o29x5108,o29x5652,o29x5283])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0078 : Tree := (.split [o29x5628, o29x5600, o29x4945,
    o29x7387, o29x5549, o29x6888, o29x6020, o29x5638,
   o29x7384, o29x7385, o29x5514, o29x7388, o29x5049, o29x7329, o29x5866] q29x6f3_part_0074
    q29x6f3_part_0075 q29x6f3_part_0076 q29x6f3_part_0077)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0079 : Tree := (.split [o29x5479, o29x7007, o29x5686,
    o29x5329, o29x6885, o29x5606, o29x5629, o29x5617,
   o29x5232, o29x7183, o29x6995, o29x5286, o29x7360, o29x7077, o29x7379, o29x5054, o29x5428,
   o29x5172, o29x7353, o29x5870, o29x5557, o29x5993, o29x5430, o29x5559, o29x6952, o29x7380,
   o29x7362, o29x7359, o29x5698, o29x7111, o29x7381, o29x7086, o29x5703, o29x7356, o29x7382,
   o29x5444, o29x7166, o29x7383] q29x6f3_part_0063 q29x6f3_part_0068 q29x6f3_part_0073
    q29x6f3_part_0078)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0080 : Tree := (.split [o29x5809, o29x5136, o29x7088,
    o29x5161, o29x5170, o29x7169, o29x5688,
    o29x5616, o29x7170, o29x7345, o29x7168, o29x5977, o29x7156, o29x5978, o29x5242, o29x7032,
    o29x5475, o29x5981, o29x5089, o29x6023, o29x7346, o29x6196, o29x5775, o29x7002, o29x5289,
    o29x5454, o29x5480, o29x4968, o29x5338, o29x5441, o29x5983, o29x5984, o29x7181, o29x7090,
    o29x7083, o29x5457, o29x7347, o29x7176, o29x7167, o29x5373, o29x5741, o29x5230, o29x5753,
    o29x5987, o29x7348, o29x6063, o29x7162, o29x6097, o29x6899, o29x6901, o29x7349, o29x5125,
    o29x5988, o29x7004, o29x5990, o29x5991, o29x7164, o29x7087, o29x5189, o29x6951, o29x7350,
    o29x7351, o29x7352, o29x5719, o29x7017, o29x6986, o29x5992] q29x6f3_part_0020 q29x6f3_part_0041
    q29x6f3_part_0058 q29x6f3_part_0079)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0081 : Tree := (.leaf [o29x5007, o29x5428])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0082 : Tree := (.leaf [o29x5007])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0083 : Tree := (.leaf [o29x5007,o29x5089])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0084 : Tree := (.leaf [o29x5007,o29x5428,o29x5089])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0085 : Tree := (.split [o29x5809, o29x6916, o29x7168,
   o29x4956, o29x5775, o29x7111, o29x5991, o29x6139] q29x6f3_part_0081 q29x6f3_part_0082
    q29x6f3_part_0083 q29x6f3_part_0084)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0086 : Tree := (.leaf [o29x5007,o29x5809,o29x7168])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0087 : Tree := (.leaf [o29x5108])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0088 : Tree := (.leaf [o29x7168,o29x5089,o29x7093])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0089 : Tree := (.leaf [o29x5809,o29x7168,o29x5089])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0090 : Tree := (.split [o29x7073,o29x6916,o29x7089]
    q29x6f3_part_0086 q29x6f3_part_0087 q29x6f3_part_0088 q29x6f3_part_0089)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0091 : Tree := (.leaf [o29x5809,o29x6916])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0092 : Tree := (.leaf [o29x6008])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0093 : Tree := (.leaf [o29x6008])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0094 : Tree := (.leaf [o29x6008])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0095 : Tree := (.split
    [o29x7073,o29x7168,o29x5089,o29x7089,o29x7093] q29x6f3_part_0091 q29x6f3_part_0092
    q29x6f3_part_0093 q29x6f3_part_0094)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0096 : Tree := (.leaf [o29x7366])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0097 : Tree := (.leaf [o29x7093,o29x7392,o29x6139])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0098 : Tree := (.leaf [o29x5330,o29x7366])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0099 : Tree := (.leaf [o29x7366])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0100 : Tree := (.split [o29x5809, o29x6916, o29x7168,
    o29x4956, o29x5089, o29x5775, o29x7111, o29x5991,
   o29x7391] q29x6f3_part_0096 q29x6f3_part_0097 q29x6f3_part_0098 q29x6f3_part_0099)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0101 : Tree := (.split [o29x7007, o29x5236, o29x5011,
    o29x7075, o29x7345,
   o29x5286, o29x5238, o29x7019, o29x7048, o29x7001, o29x5172, o29x7114, o29x5173, o29x5414,
   o29x6073, o29x5441, o29x5250, o29x7090, o29x7176, o29x5304, o29x7348, o29x7349, o29x7135,
   o29x6174, o29x5125, o29x5256, o29x7068, o29x6175] q29x6f3_part_0085 q29x6f3_part_0090
    q29x6f3_part_0095 q29x6f3_part_0100)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0102 : Tree := (.leaf [o29x6916,
   o29x5178, o29x7077])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0103 : Tree := (.leaf
    [o29x6916,o29x5608,o29x5178,o29x7077,o29x7093,o29x7091])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0104 : Tree := (.leaf
    [o29x5608,o29x5178,o29x6008,o29x7093,o29x7394])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0105 : Tree := (.leaf [o29x5608,o29x7077,o29x6008,o29x7093])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0106 : Tree := (.split [o29x5236, o29x5414, o29x5441,
    o29x7068] q29x6f3_part_0102 q29x6f3_part_0103 q29x6f3_part_0104 q29x6f3_part_0105)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0107 : Tree := (.leaf [o29x7092, o29x7068])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0108 : Tree := (.leaf [o29x7092])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0109 : Tree := (.leaf [o29x7092])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0110 : Tree := (.leaf [o29x7092,o29x7068])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0111 : Tree := (.split [o29x5236, o29x5608, o29x5178,
    o29x5311, o29x6008, o29x5441, o29x7093, o29x7394] q29x6f3_part_0107 q29x6f3_part_0108
    q29x6f3_part_0109 q29x6f3_part_0110)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0112 : Tree := (.leaf [o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0113 : Tree := (.leaf [o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0115 : Tree := (.leaf [o29x7168])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0116 : Tree := (.split [o29x7395, o29x5608, o29x5178,
    o29x5311, o29x6008, o29x7092, o29x5385, o29x5889,
   o29x7093, o29x5527, o29x7394] q29x6f3_part_0112 q29x6f3_part_0113 q29x6f3_part_0114
    q29x6f3_part_0115)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0117 : Tree := (.leaf [o29x5089])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0118 : Tree := (.leaf [o29x5178,o29x7092])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0119 : Tree := (.leaf [o29x5178,o29x7092])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0120 : Tree := (.leaf [o29x5089])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0121 : Tree := (.split [o29x5236, o29x7395, o29x7168,
    o29x6008, o29x5414, o29x5385, o29x7093, o29x7394] q29x6f3_part_0117 q29x6f3_part_0118
    q29x6f3_part_0119 q29x6f3_part_0120)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0122 : Tree := (.split [o29x7007, o29x7073, o29x7030,
    o29x6994, o29x7075, o29x5093, o29x5286, o29x5238,
   o29x7019, o29x7048, o29x5151, o29x6073, o29x7393, o29x7137, o29x5326, o29x5250, o29x7090,
   o29x7085, o29x5304, o29x7348, o29x5090, o29x7135, o29x6174, o29x7089, o29x7011, o29x6175,
   o29x7149, o29x5087] q29x6f3_part_0106 q29x6f3_part_0111 q29x6f3_part_0116 q29x6f3_part_0121)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0123 : Tree := (.leaf [o29x7007, o29x5236, o29x5093,
    o29x5326])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0124 : Tree := (.leaf
    [o29x7007,o29x5093,o29x5178,o29x5151,o29x7137,o29x5326])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0125 : Tree := (.leaf
    [o29x7376,o29x7401,o29x7185,o29x5282,o29x5178,o29x5151,o29x7402,o29x5326,o29x5039])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0126 : Tree := (.leaf
    [o29x7376,o29x7401,o29x7185,o29x5162,o29x7402,o29x6899])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0127 : Tree := (.split [o29x7030, o29x7019, o29x7114,
    o29x5480, o29x7370, o29x7090,
   o29x5457, o29x6007, o29x7348, o29x7149] q29x6f3_part_0123 q29x6f3_part_0124 q29x6f3_part_0125
    q29x6f3_part_0126)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0128 : Tree := (.leaf [o29x7007, o29x7090])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0129 : Tree := (.leaf [o29x7281,o29x6896])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0130 : Tree := (.leaf [o29x7402])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0131 : Tree := (.leaf [o29x7402,o29x7090,o29x6896])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0132 : Tree := (.split [o29x7376, o29x7401, o29x6999,
    o29x7030, o29x5178, o29x5151, o29x5326, o29x5039,
   o29x6143] q29x6f3_part_0128 q29x6f3_part_0129 q29x6f3_part_0130 q29x6f3_part_0131)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0133 : Tree := (.leaf [o29x6015, o29x5326])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0134 : Tree := (.leaf [o29x5326])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0136 : Tree := (.leaf [o29x5600,o29x6015])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0137 : Tree := (.split [o29x7376, o29x7401, o29x7185,
    o29x5282, o29x5178, o29x5151, o29x7402, o29x5639,
   o29x7403, o29x5612, o29x6143, o29x7404, o29x5711] q29x6f3_part_0133 q29x6f3_part_0134
    q29x6f3_part_0135 q29x6f3_part_0136)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0138 : Tree := (.leaf [o29x5639, o29x5457, o29x7348])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0139 : Tree := (.leaf [o29x5178,o29x5151,o29x5612,o29x6896])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0140 : Tree := (.leaf [o29x5178,o29x5151,o29x5639,o29x5612])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0141 : Tree := (.leaf [o29x5639,o29x5612,o29x6896])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0142 : Tree := (.split [o29x7376, o29x7401, o29x5600,
    o29x7185, o29x6015, o29x7114, o29x7402, o29x7403,
   o29x6007, o29x6143] q29x6f3_part_0138 q29x6f3_part_0139 q29x6f3_part_0140 q29x6f3_part_0141)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0143 : Tree := (.split [o29x7073, o29x5330, o29x7395,
    o29x6994, o29x7075, o29x5608, o29x5238, o29x7168,
   o29x7396, o29x5321, o29x6008, o29x7397, o29x7080, o29x5638, o29x5375, o29x5998, o29x5332,
   o29x5077, o29x7393, o29x6044, o29x7092, o29x4974, o29x5304, o29x5252, o29x7398, o29x5385,
   o29x7399, o29x7135, o29x6174, o29x7089, o29x7011, o29x7093, o29x6175, o29x5527, o29x7394,
   o29x7391, o29x7400] q29x6f3_part_0127 q29x6f3_part_0132 q29x6f3_part_0137 q29x6f3_part_0142)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0144 : Tree := (.leaf [o29x7365, o29x5250, o29x7111,
    o29x5256])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0145 : Tree := (.leaf
    [o29x5236,o29x5330,o29x5238,o29x6008,o29x5250,o29x6174,o29x5256])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0146 : Tree := (.leaf
    [o29x7365,o29x5330,o29x7395,o29x7397,o29x7402,o29x7370,o29x7374,o29x5256])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0147 : Tree := (.leaf
    [o29x7365,o29x5330,o29x7402,o29x7370,o29x7374])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0148 : Tree := (.split [o29x7007,
   o29x5809, o29x5011, o29x5162, o29x7019, o29x7001, o29x7367, o29x5173, o29x5089, o29x5775,
   o29x5441, o29x5639, o29x7181, o29x7407, o29x7408, o29x5373, o29x7349, o29x5125, o29x7369]
    q29x6f3_part_0144 q29x6f3_part_0145 q29x6f3_part_0146 q29x6f3_part_0147)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0149 : Tree := (.leaf [o29x5236, o29x5173, o29x7349])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0150 : Tree := (.leaf [o29x5236,o29x5093,o29x7394])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0151 : Tree := (.leaf
    [o29x7376,o29x7401,o29x7185,o29x7402,o29x5639,o29x5527,o29x7394])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0152 : Tree := (.leaf [o29x5236,o29x7402,o29x7349])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0153 : Tree := (.split [o29x7007, o29x7073, o29x7030,
    o29x7395, o29x5162, o29x5238, o29x7019, o29x6008,
   o29x7397, o29x5089, o29x7370, o29x7393, o29x7090, o29x7408, o29x7348, o29x6174, o29x5256]
    q29x6f3_part_0149 q29x6f3_part_0150 q29x6f3_part_0151 q29x6f3_part_0152)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0154 : Tree := (.leaf [o29x7365, o29x5252, o29x7348,
    o29x6899])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0155 : Tree := (.leaf
    [o29x5600,o29x7185,o29x7410,o29x7286,o29x6143,o29x7348])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0156 : Tree := (.leaf [o29x7365,o29x5600,o29x6035,o29x7286])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0157 : Tree := (.leaf
    [o29x7365,o29x5600,o29x6035,o29x7286,o29x7348])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0158 : Tree := (.split [o29x7376, o29x7401, o29x7073,
    o29x7395, o29x7075, o29x5162, o29x5238, o29x7367,
   o29x7397, o29x5089, o29x7402, o29x5375, o29x5639, o29x7407, o29x4974, o29x5527, o29x7394,
   o29x7400, o29x7409] q29x6f3_part_0154 q29x6f3_part_0155 q29x6f3_part_0156 q29x6f3_part_0157)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0159 : Tree := (.leaf [o29x7007, o29x5809, o29x5011,
    o29x5441, o29x7181, o29x5373])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0160 : Tree := (.leaf
    [o29x7376,o29x7401,o29x5809,o29x6885,o29x7395,o29x5375,o29x7181,o29x4974])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0161 : Tree := (.leaf
    [o29x7376,o29x7401,o29x7395,o29x5559,o29x5375,o29x4974,o29x7411])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0162 : Tree := (.leaf
    [o29x7376,o29x7401,o29x5809,o29x6885,o29x7395,o29x5559,o29x7181])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0163 : Tree := (.split [o29x7365, o29x5136, o29x5330,
    o29x7367, o29x7397, o29x7402, o29x5775, o29x7002,
   o29x4968, o29x7370, o29x7407, o29x7374, o29x6060, o29x6899, o29x5613, o29x7349, o29x5125,
   o29x7371, o29x7372] q29x6f3_part_0159 q29x6f3_part_0160 q29x6f3_part_0161 q29x6f3_part_0162)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0164 : Tree := (.split [o29x5161, o29x5688, o29x7345,
    o29x7168, o29x5372, o29x5475, o29x7405, o29x7114,
   o29x6073, o29x5638, o29x5998, o29x5480, o29x5249, o29x7375, o29x6977, o29x5457, o29x7176,
   o29x5304, o29x5385, o29x7107, o29x7399, o29x7368, o29x5643, o29x6901, o29x7135, o29x7089,
   o29x7093, o29x6175, o29x5991, o29x7391, o29x6026, o29x7406, o29x7373] q29x6f3_part_0148
    q29x6f3_part_0153 q29x6f3_part_0158 q29x6f3_part_0163)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0165 : Tree := (.split [o29x5295, o29x5296, o29x7010,
    o29x5329, o29x7074, o29x5297, o29x5606, o29x5284,
   o29x5333, o29x5170, o29x5232, o29x7045, o29x5547, o29x7076, o29x5307, o29x5429, o29x7079,
   o29x7346, o29x5415, o29x7081, o29x5289, o29x5323, o29x7067, o29x5408, o29x5996, o29x7082,
   o29x6004, o29x7057, o29x7083, o29x7363, o29x5773, o29x7128, o29x7390, o29x5327, o29x7086,
   o29x5987, o29x6104, o29x5188, o29x7051, o29x5400, o29x7108, o29x7087, o29x5258, o29x6158,
   o29x6005, o29x5614, o29x6029] q29x6f3_part_0101 q29x6f3_part_0122 q29x6f3_part_0143
    q29x6f3_part_0164)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0166 : Tree := (.leaf [o29x5809, o29x5457,
   o29x7128])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0167 : Tree := (.leaf [o29x5375,o29x7286,o29x7128])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0168 : Tree := (.leaf
    [o29x7211,o29x5496,o29x7215,o29x7286,o29x7128,o29x7423])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0169 : Tree := (.leaf
    [o29x6107,o29x7211,o29x5496,o29x7286,o29x7128,o29x5631])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0170 : Tree := (.split [o29x5295, o29x5136, o29x5606,
   o29x7377, o29x7422, o29x7081, o29x5304, o29x7178, o29x7364] q29x6f3_part_0166 q29x6f3_part_0167
    q29x6f3_part_0168 q29x6f3_part_0169)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0171 : Tree := (.leaf [o29x5295, o29x7377, o29x5162])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0172 : Tree := (.leaf [o29x7185,o29x6044,o29x4974])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0173 : Tree := (.leaf
    [o29x7377,o29x7185,o29x7422,o29x7215,o29x7216,o29x6044])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0174 : Tree := (.leaf [o29x5295,o29x7377,o29x7422,o29x7215])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0175 : Tree := (.split [o29x7073, o29x7211, o29x7000,
    o29x7410, o29x7081, o29x7286, o29x7128, o29x7400] q29x6f3_part_0171 q29x6f3_part_0172
    q29x6f3_part_0173 q29x6f3_part_0174)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0176 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0177 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0178 : Tree := (.split [o29x5329, o29x7365, o29x7074,
    o29x5297, o29x5161,
   o29x5617, o29x5446, o29x7395, o29x5688, o29x5608, o29x7076, o29x7421, o29x7360, o29x5557,
   o29x7346, o29x5638, o29x7378, o29x5507, o29x6035, o29x7057, o29x5418, o29x7138, o29x5987,
   o29x5385, o29x7107, o29x7371, o29x5262, o29x5720] q29x6f3_part_0170 q29x6f3_part_0175
    q29x6f3_part_0176 q29x6f3_part_0177)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0179 : Tree := (.leaf [o29x5295, o29x5077, o29x4974])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0180 : Tree := (.leaf
    [o29x5295,o29x5601,o29x5151,o29x5077,o29x7216])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0181 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0182 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0183 : Tree := (.split [o29x5297, o29x7037, o29x7000,
    o29x5311, o29x7057,
   o29x5720] q29x6f3_part_0179 q29x6f3_part_0180 q29x6f3_part_0181 q29x6f3_part_0182)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0184 : Tree := (.leaf [o29x5178,o29x5077])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0185 : Tree := (.leaf [o29x5178,o29x5077])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0186 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0187 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0188 : Tree := (.split
    [o29x5295,o29x5601,o29x5151,o29x5311,o29x7216] q29x6f3_part_0184 q29x6f3_part_0185
    q29x6f3_part_0186 q29x6f3_part_0187)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0189 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0190 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0191 : Tree := (.split [o29x5329, o29x7073, o29x7185,
    o29x7211, o29x7129, o29x5446, o29x7395, o29x7212,
   o29x6015, o29x7075, o29x7424, o29x5608, o29x7045, o29x5547, o29x7076, o29x5238, o29x7396,
   o29x6040, o29x7421, o29x7360, o29x7171, o29x5152, o29x7410, o29x7079, o29x6196, o29x7081,
   o29x5375, o29x5323, o29x7286, o29x6143, o29x5327, o29x5385, o29x6005, o29x7394, o29x7391,
   o29x7400, o29x5754, o29x7425] q29x6f3_part_0183 q29x6f3_part_0188 q29x6f3_part_0189
    q29x6f3_part_0190)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0192 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0193 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0194 : Tree := (.split [o29x7376, o29x7401, o29x5646,
    o29x5266, o29x5600, o29x5284, o29x5333, o29x5330,
   o29x5616, o29x7412, o29x5287, o29x7413, o29x7168, o29x5635, o29x6022, o29x6008, o29x7397,
   o29x7402, o29x6023, o29x7080, o29x5454, o29x5998, o29x5332, o29x7414, o29x5639, o29x7403,
   o29x5612, o29x5620, o29x7415, o29x7398, o29x7115, o29x7416, o29x7417, o29x6025, o29x5292,
   o29x7418, o29x5614, o29x6026, o29x7419, o29x6027, o29x7404, o29x5711, o29x7373, o29x6029,
   o29x7420, o29x6033, o29x5472] q29x6f3_part_0178 q29x6f3_part_0191 q29x6f3_part_0192
    q29x6f3_part_0193)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0195 : Tree := (.leaf [o29x7007, o29x4945, o29x7169,
    o29x6888, o29x7277])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0196 : Tree := (.leaf
    [o29x7007,o29x4945,o29x7169,o29x6888,o29x7277])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0197 : Tree := (.leaf
    [o29x7169,o29x7277,o29x7191,o29x7378,o29x5289])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0198 : Tree := (.leaf [o29x6946,o29x7007,o29x7277,o29x7191])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0199 : Tree := (.split [o29x7342, o29x6885, o29x5170,
    o29x7314, o29x5428, o29x5108,
   o29x5441, o29x5514, o29x5064, o29x5364, o29x5643, o29x5049, o29x7352, o29x7383, o29x5992]
    q29x6f3_part_0195 q29x6f3_part_0196 q29x6f3_part_0197 q29x6f3_part_0198)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0200 : Tree := (.leaf [o29x7007, o29x6885, o29x6888,
    o29x5049])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0201 : Tree := (.leaf
    [o29x7007,o29x5296,o29x6885,o29x7378,o29x7107])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0202 : Tree := (.leaf [o29x7184,o29x5296])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0203 : Tree := (.leaf
    [o29x6885,o29x7277,o29x7378,o29x5457,o29x5049,o29x7444])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0204 : Tree := (.split [o29x5297, o29x5170, o29x5428,
    o29x7114, o29x7002, o29x5289, o29x5441, o29x5300,
   o29x5280, o29x5514, o29x7389, o29x5364, o29x5643, o29x7352, o29x7383, o29x5992] q29x6f3_part_0200
    q29x6f3_part_0201 q29x6f3_part_0202 q29x6f3_part_0203)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0205 : Tree := (.leaf [o29x5364])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0206 : Tree := (.leaf [o29x5296])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0207 : Tree := (.leaf [o29x5364,o29x5613])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0208 : Tree := (.leaf [o29x6946])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0209 : Tree := (.split [o29x7184, o29x5297, o29x5447,
    o29x7191, o29x5300, o29x5514, o29x7389, o29x5643] q29x6f3_part_0205 q29x6f3_part_0206
    q29x6f3_part_0207 q29x6f3_part_0208)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0210 : Tree := (.leaf [o29x5170, o29x5108, o29x5283,
    o29x5514, o29x5064, o29x7383, o29x5755])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0211 : Tree := (.leaf [o29x5170,o29x5108,o29x5514,o29x7383])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0212 : Tree := (.leaf [o29x7184])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0213 : Tree := (.leaf [o29x7184])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0214 : Tree := (.split [o29x6946, o29x7314, o29x7277,
    o29x7191, o29x5364, o29x7445, o29x7352, o29x5992,
   o29x7444] q29x6f3_part_0210 q29x6f3_part_0211 q29x6f3_part_0212 q29x6f3_part_0213)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0215 : Tree := (.split [o29x5479, o29x5686, o29x5809,
    o29x5628,
   o29x5600, o29x5136, o29x7088, o29x5161, o29x5589, o29x5688, o29x7361, o29x7183, o29x7170,
   o29x5286, o29x7077, o29x5551, o29x7379, o29x7321, o29x5054, o29x5662, o29x5242, o29x5750,
   o29x5557, o29x5952, o29x5089, o29x6023, o29x5430, o29x7346, o29x7414, o29x7384, o29x7437,
   o29x7438, o29x5963, o29x5741, o29x5272, o29x7086, o29x5743, o29x7356, o29x7152, o29x7439,
   o29x7440, o29x7329, o29x7441, o29x7442, o29x7382, o29x6951, o29x5866, o29x6943, o29x5444,
   o29x5719, o29x7443] q29x6f3_part_0199 q29x6f3_part_0204 q29x6f3_part_0209 q29x6f3_part_0214)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0216 : Tree := (.leaf [o29x5628, o29x6885, o29x5441,
    o29x5457, o29x7356])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0217 : Tree := (.leaf [o29x7376,o29x5457,o29x7356])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0218 : Tree := (.leaf [o29x7376,o29x5628,o29x5613])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0219 : Tree := (.leaf
    [o29x5628,o29x7361,o29x5551,o29x5441,o29x7356])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0220 : Tree := (.split [o29x5479, o29x5295, o29x5686,
   o29x5286, o29x7321, o29x7449] q29x6f3_part_0216 q29x6f3_part_0217 q29x6f3_part_0218
    q29x6f3_part_0219)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0221 : Tree := (.leaf [o29x5479, o29x5686, o29x5457])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0222 : Tree := (.leaf [o29x5457,o29x7128,o29x7364,o29x5614])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0223 : Tree := (.leaf [o29x5686,o29x7395,o29x5496,o29x5614])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0224 : Tree := (.leaf [o29x5479,o29x5686])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0225 : Tree := (.split [o29x5295, o29x7376, o29x7401,
    o29x7074, o29x7377, o29x5330, o29x5608, o29x7397,
   o29x5289, o29x5998, o29x5613] q29x6f3_part_0221 q29x6f3_part_0222 q29x6f3_part_0223
    q29x6f3_part_0224)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0226 : Tree := (.leaf [o29x6072, o29x7200])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0227 : Tree := (.leaf [o29x7200,o29x5614])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0228 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0229 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0230 : Tree := (.split [o29x7184, o29x7376, o29x7401,
    o29x5686, o29x7074, o29x7377, o29x5330, o29x5589,
   o29x7424, o29x7187, o29x5556, o29x5496, o29x5506] q29x6f3_part_0226 q29x6f3_part_0227
    q29x6f3_part_0228 q29x6f3_part_0229)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0231 : Tree := (.leaf [o29x5479, o29x7361, o29x7356])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0232 : Tree := (.leaf [o29x7376,o29x6999])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0233 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0234 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0235 : Tree := (.split [o29x7184, o29x5686, o29x6072,
    o29x5628, o29x7377, o29x5589, o29x7424, o29x5286,
   o29x7187, o29x5551, o29x7321, o29x5054, o29x5556, o29x7191, o29x5506, o29x5572, o29x5613,
   o29x7158, o29x7450, o29x7451] q29x6f3_part_0231 q29x6f3_part_0232 q29x6f3_part_0233
    q29x6f3_part_0234)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0236 : Tree := (.split [o29x5296, o29x5136, o29x5297,
    o29x5161, o29x6107, o29x6185, o29x5447, o29x5688,
   o29x7446, o29x7413, o29x7168, o29x7421, o29x7360, o29x7077, o29x7379, o29x5343, o29x5978,
   o29x5242, o29x5750, o29x5870, o29x5979, o29x5557, o29x5993, o29x7447, o29x6008, o29x7114,
   o29x5089, o29x7079, o29x6023, o29x7346, o29x7080, o29x7378, o29x5734, o29x5639, o29x6035,
   o29x7083, o29x5300, o29x5234, o29x5514, o29x7347, o29x7176, o29x7389, o29x5741, o29x5230,
   o29x7086, o29x5987, o29x6172, o29x5643, o29x7439, o29x7089, o29x6027, o29x7373, o29x5442,
   o29x7448, o29x7420, o29x5719, o29x7017, o29x7444] q29x6f3_part_0220 q29x6f3_part_0225
    q29x6f3_part_0230 q29x6f3_part_0235)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0237 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0238 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0239 : Tree := (.split [o29x5329, o29x7365, o29x5606,
    o29x5629, o29x5617, o29x6055, o29x5616, o29x7387,
   o29x6995, o29x7345, o29x7426, o29x5287, o29x5492, o29x5549, o29x5749, o29x5652, o29x7367,
   o29x6056, o29x7405, o29x7072, o29x6057, o29x6020, o29x5559, o29x5775, o29x7105, o29x5638,
   o29x5323, o29x7370, o29x7427, o29x7385, o29x5698, o29x7428, o29x7057, o29x5762, o29x7429,
   o29x6060, o29x5327, o29x6968, o29x6063, o29x7388, o29x7204, o29x6969, o29x7430, o29x7431,
   o29x7068, o29x7432, o29x7433, o29x6965, o29x7205, o29x7371, o29x7165, o29x5631, o29x7372,
   o29x7434, o29x7350, o29x7435, o29x7436] q29x6f3_part_0215 q29x6f3_part_0236 q29x6f3_part_0237
    q29x6f3_part_0238)
/-- Generated certificate helper. -/
noncomputable def q29x6f3_part_0240 : Tree := (.split [] q29x6f3_part_0080 q29x6f3_part_0165
    q29x6f3_part_0194 q29x6f3_part_0239)

/-- Generated certificate tree. -/
noncomputable def q29x6f3 : Tree := q29x6f3_part_0240
theorem okq29x6f3 : (covered 29 dirs29 (3, 0, 1) (0, -1, 0) (1, 0, 1) q29x6f3 |||
  (sunMask% [
      "4z446/1020000001z48/4z87/102z78/4z85/140000000280008z141/200000082802888z22/8z",
      "10/1z36/2z30/140001800000002z16/4z70/82000020a020220084404z13/8080080000000404",
      "4z11/4004z17/404z10/100000004z115/40004z65/41z16/28z10/20008z19/84ez70/2z14/12",
      "z21/4z43/1cz40/24z552/1002008z21/a000001084z29/2z16/8z19/c0050000101z47/1a0020",
      "000140154415000000200100000000800000000102801000a0410006z30/1z29/8z31/2008012z",
      "12/24z56/180200004010008z27/3000008z19/400002000004z76/10000202z76/8z44/2z105/",
      "8z54/101z200/201z13/24z157/2z33/8z216/a240800000000448100002408000000001020000",
      "02000001z278/580400000000020000000804002z1116/2004az25/8z15/az40/1000001z43/2z",
      "350/68000000051001100000008z134/4z83/4z31/8z111/4040000808z15/101z57/2z68/2z20",
      "/1z195/4002z110/2400400000000080080000000002z77/408z27/8z49/1z107/2001z19/8000",
      "100041z122/102080000104z73/20800008z220/14z12/8z205/208z36/2z27/6z28/4z139/2z1",
      "657/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
