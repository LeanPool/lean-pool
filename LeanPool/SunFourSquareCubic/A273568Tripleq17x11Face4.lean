/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x11 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x11f4` for the tripleq17x11face4 case. -/
noncomputable def q17x11f4_part_0000 : Tree := (.leaf [o17x6056])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0001 : Tree := (.leaf [o17x5126])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0002 : Tree := (.leaf [o17x6056])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0003 : Tree := (.leaf [o17x6056,o17x6140])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0004 : Tree := (.split [o17x5225, o17x6038, o17x5110,
    o17x5087, o17x5118, o17x6063, o17x6026] q17x11f4_part_0000 q17x11f4_part_0001 q17x11f4_part_0002
    q17x11f4_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0006 : Tree := (.leaf [o17x6060])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0007 : Tree := (.leaf [o17x6055])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0008 : Tree := (.leaf [o17x6060])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0009 : Tree := (.split
    [o17x6038,o17x5110,o17x5087,o17x5118,o17x6063,o17x6094,o17x5126,o17x6026] q17x11f4_part_0005
    q17x11f4_part_0006 q17x11f4_part_0007 q17x11f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0011 : Tree := (.leaf [o17x6048])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0014 : Tree := (.split
    [o17x6086,o17x5356,o17x5225,o17x5358,o17x6056,o17x5110,o17x6140] q17x11f4_part_0010
    q17x11f4_part_0011 q17x11f4_part_0012 q17x11f4_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0015 : Tree := (.leaf [o17x6038, o17x6048,
   o17x6055])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0016 : Tree := (.leaf [o17x6067,o17x6093,o17x6371])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0017 : Tree := (.leaf [o17x5356,o17x6055,o17x6371])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0018 : Tree := (.leaf [o17x6048,o17x6093,o17x6055])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0019 : Tree := (.split [o17x6086, o17x6129, o17x6314,
    o17x5110, o17x6063, o17x6140] q17x11f4_part_0015 q17x11f4_part_0016 q17x11f4_part_0017
    q17x11f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0020 : Tree := (.split [o17x6032, o17x6008, o17x5082,
    o17x5102, o17x5103,
    o17x6035, o17x5104, o17x6062, o17x5106, o17x5084, o17x6053, o17x5085, o17x5108, o17x6083,
    o17x6041, o17x5088, o17x5145, o17x5161, o17x5112, o17x6015, o17x5450, o17x5089, o17x6047,
    o17x6054, o17x6049, o17x5092, o17x6092, o17x5137, o17x5093, o17x5122, o17x5449]
    q17x11f4_part_0004 q17x11f4_part_0009 q17x11f4_part_0014 q17x11f4_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0022 : Tree := (.leaf [o17x5146])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0024 : Tree := (.leaf [o17x5146])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0025 : Tree := (.split [o17x6032, o17x6008, o17x5165,
    o17x5106, o17x5087, o17x6049,
   o17x5092, o17x6060, o17x6092, o17x6371, o17x5137, o17x5093] q17x11f4_part_0021 q17x11f4_part_0022
    q17x11f4_part_0023 q17x11f4_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0026 : Tree := (.leaf [o17x6008,
   o17x6069, o17x5087, o17x5137])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0027 : Tree := (.leaf [o17x6008,o17x5209,o17x5205])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0028 : Tree := (.leaf
    [o17x6032,o17x5087,o17x6049,o17x6092,o17x5137])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0029 : Tree := (.leaf [o17x5209,o17x6374,o17x5137,o17x5205])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0030 : Tree := (.split [o17x5165, o17x5128, o17x5160,
    o17x5146, o17x5170, o17x6373, o17x5093] q17x11f4_part_0026 q17x11f4_part_0027 q17x11f4_part_0028
    q17x11f4_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0031 : Tree := (.leaf [o17x5092, o17x6060, o17x6371])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0032 : Tree := (.leaf [o17x5146,o17x5092,o17x6371])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0034 : Tree := (.leaf [o17x5209,o17x5146])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0035 : Tree := (.split [o17x6032, o17x6008, o17x5165,
    o17x5106, o17x6049, o17x6092, o17x5137, o17x5093,
   o17x5455, o17x5449] q17x11f4_part_0031 q17x11f4_part_0032 q17x11f4_part_0033 q17x11f4_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0036 : Tree := (.leaf [o17x5092,
   o17x5093])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0037 : Tree := (.leaf [o17x5193,o17x6375])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0038 : Tree := (.leaf [o17x6375])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0039 : Tree := (.leaf [o17x5193,o17x6375])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0040 : Tree := (.split [o17x6032, o17x5209, o17x5165,
    o17x5128, o17x5146, o17x6049, o17x5137] q17x11f4_part_0036 q17x11f4_part_0037 q17x11f4_part_0038
    q17x11f4_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0041 : Tree := (.split [o17x6086, o17x5082, o17x5166,
    o17x6035, o17x5104, o17x6144, o17x6129, o17x6053,
   o17x5085, o17x5108, o17x6039, o17x6250, o17x6314, o17x5141, o17x6041, o17x6067, o17x6044,
   o17x5112, o17x6075, o17x5089, o17x6063, o17x5181, o17x6093, o17x5120, o17x6021, o17x5122,
   o17x5452, o17x6372] q17x11f4_part_0025 q17x11f4_part_0030 q17x11f4_part_0035 q17x11f4_part_0040)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0044 : Tree := (.leaf [o17x5397,o17x5226])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0046 : Tree := (.split [o17x5104, o17x5356, o17x5225,
   o17x6083] q17x11f4_part_0042 q17x11f4_part_0043 q17x11f4_part_0044 q17x11f4_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0047 : Tree := (.leaf [o17x5225])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0049 : Tree := (.leaf [o17x5225])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0051 : Tree := (.split
    [o17x5104,o17x6144,o17x5356,o17x6272,o17x5093] q17x11f4_part_0047 q17x11f4_part_0048
    q17x11f4_part_0049 q17x11f4_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0052 : Tree := (.leaf [o17x5397])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0054 : Tree := (.leaf [o17x5397])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0055 : Tree := (.leaf [o17x5397])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0056 : Tree := (.split
    [o17x5104,o17x5356,o17x5225,o17x5226,o17x6083] q17x11f4_part_0052 q17x11f4_part_0053
    q17x11f4_part_0054 q17x11f4_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0057 : Tree := (.leaf [o17x5225,o17x5226])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0058 : Tree := (.leaf [o17x5104])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0059 : Tree := (.leaf [o17x6143,o17x5226])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0060 : Tree := (.leaf [o17x6143,o17x6128])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0061 : Tree := (.split
    [o17x6144,o17x5356,o17x6246,o17x6241,o17x6375] q17x11f4_part_0057 q17x11f4_part_0058
    q17x11f4_part_0059 q17x11f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0062 : Tree := (.split [o17x6086, o17x6032, o17x6008,
    o17x5082, o17x6062, o17x6146, o17x6129, o17x6009,
   o17x6178, o17x6053, o17x5401, o17x6056, o17x6314, o17x6133, o17x6041, o17x5110, o17x5145,
   o17x5112, o17x6303, o17x6047, o17x6054, o17x5328, o17x5361, o17x6055, o17x6304, o17x5137,
   o17x5230, o17x5122, o17x6140, o17x6372, o17x5138] q17x11f4_part_0046 q17x11f4_part_0051
    q17x11f4_part_0056 q17x11f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0063 : Tree := (.leaf [o17x6093, o17x5093, o17x5449])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0064 : Tree := (.leaf [o17x5209,o17x6093])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0065 : Tree := (.leaf [o17x5356,o17x6056,o17x6055])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0066 : Tree := (.leaf [o17x5209,o17x6093])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0067 : Tree := (.split [o17x6008, o17x5082, o17x5104,
    o17x6062, o17x5085, o17x6303, o17x5126,
   o17x5122, o17x5452, o17x6372] q17x11f4_part_0063 q17x11f4_part_0064 q17x11f4_part_0065
    q17x11f4_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0068 : Tree := (.leaf [o17x6008, o17x6039])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0069 : Tree := (.leaf [o17x5193])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0070 : Tree := (.leaf [o17x6008,o17x6062])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0071 : Tree := (.leaf [o17x5193])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0072 : Tree := (.split [o17x5209, o17x5082, o17x6035,
    o17x5104, o17x5146, o17x6303, o17x5451, o17x6093,
   o17x5126, o17x5205] q17x11f4_part_0068 q17x11f4_part_0069 q17x11f4_part_0070 q17x11f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0073 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0074 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0075 : Tree := (.split [o17x6086, o17x6032, o17x5166,
    o17x6144, o17x6146, o17x6129, o17x6178, o17x6053,
   o17x6250, o17x6314, o17x5141, o17x6133, o17x6041, o17x6070, o17x5112, o17x6063, o17x6054,
   o17x5181, o17x6049, o17x5317, o17x6021, o17x6376, o17x6375, o17x5137, o17x5455, o17x6140,
   o17x5138] q17x11f4_part_0067 q17x11f4_part_0072 q17x11f4_part_0073 q17x11f4_part_0074)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0076 : Tree := (.split [o17x5355, o17x6033, o17x6034,
    o17x5105, o17x5131, o17x6263, o17x5346,
    o17x5134, o17x6037, o17x6010, o17x6256, o17x6249, o17x5135, o17x5237, o17x5136, o17x6043,
    o17x6045, o17x5373, o17x6089, o17x5187, o17x6137, o17x5207, o17x5140, o17x5119, o17x6018,
    o17x6019, o17x6050, o17x6366, o17x6305, o17x6367, o17x6171, o17x6368, o17x6307, o17x5221,
    o17x6369, o17x5163, o17x6370] q17x11f4_part_0020 q17x11f4_part_0041 q17x11f4_part_0062
    q17x11f4_part_0075)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0077 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0078 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0079 : Tree := (.leaf [o17x5137])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0080 : Tree := (.leaf [o17x6321])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0081 : Tree := (.split [o17x5355, o17x5082, o17x5104,
    o17x5085, o17x5089] q17x11f4_part_0077 q17x11f4_part_0078 q17x11f4_part_0079 q17x11f4_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0082 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0083 : Tree := (.leaf
    [o17x5355,o17x5082,o17x5104,o17x5197,o17x5196,o17x6375,o17x5137])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0085 : Tree := (.leaf [o17x6316])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0086 : Tree := (.leaf [o17x6178])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0087 : Tree := (.leaf [o17x6178])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0088 : Tree := (.split
    [o17x5355,o17x5104,o17x5197,o17x6321,o17x6246,o17x6102,o17x5196,o17x6375] q17x11f4_part_0084
    q17x11f4_part_0085 q17x11f4_part_0086 q17x11f4_part_0087)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0089 : Tree := (.split [o17x6035, o17x5346, o17x6146,
   o17x6037, o17x6129, o17x6071, o17x5128, o17x6010, o17x5108, o17x6250, o17x6314, o17x5141,
   o17x6067, o17x5146, o17x6381, o17x6374, o17x5170, o17x6016, o17x5207, o17x6310, o17x6094,
   o17x5149] q17x11f4_part_0081 q17x11f4_part_0082 q17x11f4_part_0083 q17x11f4_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0090 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0091 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0092 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0093 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0094 : Tree := (.leaf [o17x5355,o17x6146,o17x6178,o17x6346])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0095 : Tree := (.leaf [o17x5355,o17x6111,o17x5466])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0096 : Tree := (.split
    [o17x6180,o17x6128,o17x6129,o17x5352,o17x5420,o17x6310] q17x11f4_part_0092 q17x11f4_part_0093
    q17x11f4_part_0094 q17x11f4_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0097 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0098 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0099 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0100 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0101 : Tree := (.split
    [o17x5236,o17x6180,o17x6129,o17x5085,o17x5420] q17x11f4_part_0097 q17x11f4_part_0098
    q17x11f4_part_0099 q17x11f4_part_0100)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0102 : Tree := (.split [o17x6035, o17x5197, o17x6319,
    o17x6071, o17x6321, o17x6246, o17x5211, o17x6102,
   o17x5195, o17x5141, o17x6345, o17x6067, o17x5404, o17x6316, o17x6317, o17x6016, o17x5207,
   o17x6382, o17x5353, o17x6383, o17x5171, o17x6384, o17x6385, o17x5350, o17x6334, o17x6386]
    q17x11f4_part_0090 q17x11f4_part_0091 q17x11f4_part_0096 q17x11f4_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0103 : Tree := (.leaf [o17x5082, o17x5104])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0104 : Tree := (.leaf [o17x6035,o17x5104])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0105 : Tree := (.leaf [o17x5082,o17x6137])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0106 : Tree := (.leaf [o17x6387,o17x5196])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0107 : Tree := (.split [o17x6180, o17x6053, o17x5108,
    o17x5140] q17x11f4_part_0103 q17x11f4_part_0104 q17x11f4_part_0105 q17x11f4_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0108 : Tree := (.leaf [o17x5140])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0109 : Tree := (.leaf [o17x5352,o17x6346,o17x6385])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0110 : Tree := (.leaf [o17x6111])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0111 : Tree := (.leaf [o17x6111])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0112 : Tree := (.split
    [o17x6321,o17x6102,o17x5456,o17x6387,o17x5196] q17x11f4_part_0108 q17x11f4_part_0109
    q17x11f4_part_0110 q17x11f4_part_0111)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0113 : Tree := (.leaf [o17x5236,o17x6053])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0114 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0115 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0116 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0117 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0118 : Tree := (.split
    [o17x5351,o17x6111,o17x5456,o17x6387,o17x6195] q17x11f4_part_0114 q17x11f4_part_0115
    q17x11f4_part_0116 q17x11f4_part_0117)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0119 : Tree := (.split [o17x5355, o17x5105, o17x6128,
    o17x5346, o17x6146, o17x5197, o17x6129, o17x6010,
   o17x6178, o17x5195, o17x5135, o17x6314, o17x5141, o17x6374, o17x5207, o17x6383, o17x6375,
   o17x5137] q17x11f4_part_0107 q17x11f4_part_0112 q17x11f4_part_0113 q17x11f4_part_0118)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0124 : Tree := (.split [o17x6067, o17x6385]
    q17x11f4_part_0120 q17x11f4_part_0121 q17x11f4_part_0122 q17x11f4_part_0123)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0125 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0126 : Tree := (.leaf [o17x6320])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0128 : Tree := (.leaf [o17x6159])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0129 : Tree := (.split [o17x5236,o17x5316,o17x6067]
    q17x11f4_part_0125 q17x11f4_part_0126 q17x11f4_part_0127 q17x11f4_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0130 : Tree := (.leaf [o17x6385])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0131 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0132 : Tree := (.leaf [o17x5236,o17x5246,o17x5346])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0133 : Tree := (.leaf [o17x5236,o17x5246,o17x5346])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0134 : Tree := (.split [o17x6067] q17x11f4_part_0130
    q17x11f4_part_0131 q17x11f4_part_0132 q17x11f4_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0135 : Tree := (.leaf [o17x5236,o17x6168,o17x5246,o17x5346])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0136 : Tree := (.split [o17x5355, o17x6180, o17x6128,
    o17x5197, o17x6319, o17x6129, o17x6111, o17x6321,
   o17x5352, o17x6178, o17x5211, o17x6102, o17x5195, o17x5456, o17x5466, o17x5420, o17x6316,
   o17x5207, o17x6387, o17x6382, o17x6383, o17x6375, o17x6120] q17x11f4_part_0124 q17x11f4_part_0129
    q17x11f4_part_0134 q17x11f4_part_0135)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0137 : Tree := (.split [o17x6086, o17x5209, o17x5193,
    o17x5166, o17x5165, o17x6144, o17x5131, o17x6263,
   o17x6364, o17x5194, o17x5107, o17x5227, o17x6012, o17x6377, o17x5125, o17x6163, o17x5186,
   o17x6070, o17x6378, o17x6089, o17x5421, o17x5187, o17x5181, o17x6379, o17x6376, o17x5183,
   o17x5157, o17x5205, o17x6380, o17x5452, o17x5176] q17x11f4_part_0089 q17x11f4_part_0102
    q17x11f4_part_0119 q17x11f4_part_0136)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0138 : Tree := (.leaf [o17x6009, o17x5207, o17x6282])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0139 : Tree := (.leaf [o17x6143,o17x5207])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0140 : Tree := (.leaf [o17x6138])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0141 : Tree := (.leaf [o17x6143,o17x5207])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0142 : Tree := (.split [o17x5356,
   o17x5376, o17x5397, o17x5357, o17x5110, o17x5229, o17x6055, o17x5289, o17x5095]
    q17x11f4_part_0138 q17x11f4_part_0139 q17x11f4_part_0140 q17x11f4_part_0141)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0143 : Tree := (.leaf [o17x5356, o17x5376])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0144 : Tree := (.leaf [o17x5236,o17x5166])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0145 : Tree := (.leaf [o17x5356,o17x5376,o17x5347])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0146 : Tree := (.leaf [o17x5236,o17x5166])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0147 : Tree := (.split [o17x6143, o17x6037, o17x5401,
    o17x5110, o17x5187, o17x5207, o17x6138, o17x6055,
   o17x5183, o17x6375, o17x6368] q17x11f4_part_0143 q17x11f4_part_0144 q17x11f4_part_0145
    q17x11f4_part_0146)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0148 : Tree := (.leaf [o17x5356, o17x5357, o17x5487])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0149 : Tree := (.leaf [o17x6143,o17x5356,o17x5110])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0150 : Tree := (.leaf [o17x6143,o17x5254,o17x5356])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0151 : Tree := (.leaf [o17x6143,o17x6191,o17x6139])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0152 : Tree := (.split [o17x5369, o17x5376, o17x6037,
    o17x6135, o17x6138, o17x5229, o17x6055, o17x5289,
   o17x5095] q17x11f4_part_0148 q17x11f4_part_0149 q17x11f4_part_0150 q17x11f4_part_0151)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0153 : Tree := (.leaf [o17x6055])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0154 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0155 : Tree := (.leaf [o17x5229,o17x6055])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0156 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0157 : Tree := (.split [o17x6143, o17x5376, o17x6037,
    o17x5347, o17x6191, o17x6135, o17x6138, o17x5289,
   o17x5095] q17x11f4_part_0153 q17x11f4_part_0154 q17x11f4_part_0155 q17x11f4_part_0156)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0158 : Tree := (.split [o17x6086, o17x5355, o17x6032,
    o17x6008, o17x5082, o17x5131, o17x6263,
   o17x5346, o17x6146, o17x5134, o17x5224, o17x6129, o17x5226, o17x6056, o17x6314, o17x6303,
   o17x6310, o17x6018, o17x6019, o17x6021, o17x5137, o17x6283, o17x5138] q17x11f4_part_0142
    q17x11f4_part_0147 q17x11f4_part_0152 q17x11f4_part_0157)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0159 : Tree := (.leaf [o17x5082, o17x6010, o17x6063,
    o17x5187])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0160 : Tree := (.leaf [o17x6180,o17x6364,o17x5456])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0161 : Tree := (.leaf [o17x6135])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0162 : Tree := (.leaf [o17x6180,o17x5316])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0163 : Tree := (.leaf [o17x6180,o17x6135])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0164 : Tree := (.leaf [o17x6180,o17x5316])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0165 : Tree := (.split [o17x5224,o17x6113]
    q17x11f4_part_0161 q17x11f4_part_0162 q17x11f4_part_0163 q17x11f4_part_0164)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0166 : Tree := (.leaf [o17x6180,o17x5316,o17x6364])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0167 : Tree := (.split [o17x5236, o17x6086, o17x5355,
    o17x6032, o17x5166, o17x6263, o17x5346, o17x6146,
   o17x6037, o17x6129, o17x5135, o17x6314] q17x11f4_part_0159 q17x11f4_part_0160 q17x11f4_part_0165
    q17x11f4_part_0166)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0168 : Tree := (.leaf [o17x5355, o17x5254, o17x6263,
    o17x6055])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0169 : Tree := (.leaf [o17x5355,o17x6263,o17x6191,o17x6055])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0170 : Tree := (.leaf [o17x5355,o17x5254])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0171 : Tree := (.leaf [o17x5254,o17x6263])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0172 : Tree := (.split [o17x6032, o17x5082, o17x5346,
    o17x5376, o17x5229,
   o17x6139, o17x5289, o17x5138] q17x11f4_part_0168 q17x11f4_part_0169 q17x11f4_part_0170
    q17x11f4_part_0171)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0173 : Tree := (.leaf [o17x5355,o17x5376])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0174 : Tree := (.leaf [o17x6152,o17x5376,o17x5289])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0175 : Tree := (.leaf [o17x6152,o17x5376,o17x5215])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0176 : Tree := (.leaf [o17x6152,o17x5376,o17x5215])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0177 : Tree := (.split [o17x5236,o17x6032,o17x6263,o17x5346]
    q17x11f4_part_0173 q17x11f4_part_0174 q17x11f4_part_0175 q17x11f4_part_0176)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0178 : Tree := (.leaf [o17x6032,o17x5231])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0179 : Tree := (.leaf [o17x5346,o17x6152])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0180 : Tree := (.leaf [o17x5231,o17x5244])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0181 : Tree := (.leaf [o17x5234,o17x5346,o17x6152])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0182 : Tree := (.split
    [o17x5082,o17x5254,o17x5215,o17x5229,o17x6139] q17x11f4_part_0178 q17x11f4_part_0179
    q17x11f4_part_0180 q17x11f4_part_0181)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0183 : Tree := (.leaf [o17x6139])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0184 : Tree := (.leaf [o17x6263])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0185 : Tree := (.leaf [o17x6139])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0186 : Tree := (.leaf [o17x6147,o17x5235,o17x6139])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0187 : Tree := (.split
    [o17x5236,o17x5346,o17x6152,o17x5215,o17x5216] q17x11f4_part_0183 q17x11f4_part_0184
    q17x11f4_part_0185 q17x11f4_part_0186)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0188 : Tree := (.split [o17x6086, o17x6143, o17x6008,
    o17x5131, o17x5214, o17x6128, o17x6146, o17x5134,
   o17x6037, o17x5347, o17x5224, o17x6129, o17x6111, o17x6113, o17x5135, o17x6314, o17x6058,
   o17x6083, o17x6132, o17x5139, o17x5420, o17x6115, o17x5117, o17x6135, o17x5421, o17x6018,
   o17x6138, o17x6021, o17x5230] q17x11f4_part_0172 q17x11f4_part_0177 q17x11f4_part_0182
    q17x11f4_part_0187)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0189 : Tree := (.leaf [o17x6086, o17x6263, o17x5316,
    o17x6146])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0190 : Tree := (.leaf
    [o17x6086,o17x6168,o17x5355,o17x5316,o17x6146])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0192 : Tree := (.leaf [o17x5187])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0193 : Tree := (.leaf [o17x6147,o17x5235])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0194 : Tree := (.leaf [o17x5231,o17x6147])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0195 : Tree := (.split [o17x6086,o17x5316,o17x6146]
    q17x11f4_part_0191 q17x11f4_part_0192 q17x11f4_part_0193 q17x11f4_part_0194)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0196 : Tree := (.leaf [o17x6086])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0197 : Tree := (.leaf [o17x6086])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0198 : Tree := (.leaf [o17x6131])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0200 : Tree := (.split [o17x6168, o17x5231, o17x5246,
    o17x6109, o17x5234, o17x5268, o17x5244, o17x5350] q17x11f4_part_0196 q17x11f4_part_0197
    q17x11f4_part_0198 q17x11f4_part_0199)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0201 : Tree := (.split [o17x5236, o17x5166, o17x6180,
    o17x5105, o17x6110, o17x6128, o17x5346, o17x6152,
   o17x6037, o17x5347, o17x5224, o17x6129, o17x5348, o17x6153, o17x6113, o17x5271, o17x5349,
   o17x6389, o17x5113, o17x6247, o17x5202, o17x6179, o17x6120, o17x6390, o17x5189]
    q17x11f4_part_0189 q17x11f4_part_0190 q17x11f4_part_0195 q17x11f4_part_0200)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0202 : Tree := (.split [o17x6144, o17x6062, o17x5158,
    o17x5225, o17x6178, o17x6053, o17x6246, o17x5257,
   o17x5108, o17x5227, o17x5109, o17x6133, o17x5125, o17x6041, o17x5186, o17x5111, o17x6388,
   o17x6072, o17x5115, o17x5404, o17x6275, o17x6047, o17x6317, o17x6054, o17x6137, o17x5370,
   o17x5317, o17x6201, o17x5132, o17x6241, o17x6140, o17x6308, o17x5220, o17x5384, o17x5124,
   o17x5465] q17x11f4_part_0158 q17x11f4_part_0167 q17x11f4_part_0188 q17x11f4_part_0201)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0203 : Tree := (.leaf [o17x6086, o17x5165, o17x6263,
   o17x6152, o17x6053])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0204 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0205 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0206 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0207 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0208 : Tree := (.split [o17x6086,o17x5165,o17x6263,o17x6152]
    q17x11f4_part_0204 q17x11f4_part_0205 q17x11f4_part_0206 q17x11f4_part_0207)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0209 : Tree := (.leaf [o17x6086,o17x6168,o17x6152])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0210 : Tree := (.leaf
    [o17x6168,o17x5246,o17x6152,o17x5197,o17x5154,o17x5284,o17x5452])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0211 : Tree := (.split [o17x6128, o17x6146, o17x6129,
    o17x5270, o17x5135, o17x6314, o17x5456, o17x6013, o17x5137,
   o17x5410, o17x6391, o17x6307, o17x5411, o17x6392] q17x11f4_part_0203 q17x11f4_part_0208
    q17x11f4_part_0209 q17x11f4_part_0210)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0212 : Tree := (.leaf [o17x5246, o17x5214, o17x6128,
    o17x6152, o17x5197, o17x6129, o17x6321, o17x5204,
   o17x5154, o17x5272, o17x5155, o17x5350])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0213 : Tree := (.leaf [o17x6086])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0214 : Tree := (.leaf [o17x6086])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0215 : Tree := (.leaf [o17x6086])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0216 : Tree := (.leaf [o17x5268])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0217 : Tree := (.split [o17x6146, o17x5108, o17x5113,
    o17x5137] q17x11f4_part_0213 q17x11f4_part_0214 q17x11f4_part_0215 q17x11f4_part_0216)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0218 : Tree := (.leaf [o17x5108])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0219 : Tree := (.leaf [o17x5452])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0220 : Tree := (.leaf [o17x5108])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0221 : Tree := (.leaf [o17x5108])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0222 : Tree := (.split [o17x5154,o17x6042,o17x5466,o17x6305]
    q17x11f4_part_0218 q17x11f4_part_0219 q17x11f4_part_0220 q17x11f4_part_0221)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0226 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0227 : Tree := (.split [o17x5268,o17x5108,o17x5113]
    q17x11f4_part_0223 q17x11f4_part_0224 q17x11f4_part_0225 q17x11f4_part_0226)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0228 : Tree := (.leaf [o17x5250,o17x5108])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0229 : Tree := (.split [o17x6168, o17x5246, o17x6128,
    o17x5234, o17x6152, o17x5197, o17x5325, o17x5270,
   o17x6041, o17x5373, o17x5244, o17x5350] q17x11f4_part_0217 q17x11f4_part_0222 q17x11f4_part_0227
    q17x11f4_part_0228)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0230 : Tree := (.leaf [o17x6041, o17x5244, o17x6305])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0231 : Tree := (.leaf [o17x6321])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0232 : Tree := (.leaf [o17x6321])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0233 : Tree := (.leaf [o17x5244])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0234 : Tree := (.leaf [o17x6321])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0235 : Tree := (.split [o17x6319,o17x5155]
    q17x11f4_part_0231 q17x11f4_part_0232 q17x11f4_part_0233 q17x11f4_part_0234)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0236 : Tree := (.leaf [o17x6041,o17x5244,o17x6305])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0237 : Tree := (.leaf [o17x5282,o17x6203,o17x5244])
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0238 : Tree := (.split [o17x6168, o17x5246, o17x5214,
    o17x6128, o17x5234, o17x6152, o17x5197, o17x5154,
   o17x6042, o17x5466, o17x5308, o17x5350, o17x5452] q17x11f4_part_0230 q17x11f4_part_0235
    q17x11f4_part_0236 q17x11f4_part_0237)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0239 : Tree := (.split [o17x5236, o17x5355, o17x5166,
    o17x6033, o17x6034, o17x6180, o17x5105, o17x5351,
   o17x6110, o17x5346, o17x6091, o17x5347, o17x6364, o17x6204, o17x6178, o17x5257, o17x5348,
   o17x6256, o17x5195, o17x6250, o17x5266, o17x5314, o17x6247, o17x6197, o17x5451, o17x5462,
   o17x6316, o17x6248, o17x5187, o17x5202, o17x5205, o17x5463, o17x5138, o17x5464]
    q17x11f4_part_0211 q17x11f4_part_0212 q17x11f4_part_0229 q17x11f4_part_0238)
/-- Generated certificate helper. -/
noncomputable def q17x11f4_part_0240 : Tree := (.split [] q17x11f4_part_0076
    q17x11f4_part_0137 q17x11f4_part_0202 q17x11f4_part_0239)

/-- Generated certificate tree. -/
noncomputable def q17x11f4 : Tree := q17x11f4_part_0240
theorem okq17x11f4 : (covered 17 dirs17 (5, 3, 3) (0, 0, 1) (1, 1, 0) q17x11f4 |||
  (sunMask% [
      "4000028z31/2z57/4z41/8z113/8z37/4z13/2z97/9809z12/2008z152/8z37/40240004z107/8",
      "z37/4z72/1z140/1z12/401z280/2z294/100030003001z19/40000031z29/2z76/1400001a6z2",
      "1/8z14/c500000101z20/1z75/1002z21/1z231/48z14/10071cz1147/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
