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


/-- Subdivision tree `q17x11f3` for the tripleq17x11face3 case. -/
noncomputable def q17x11f3_part_0000 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0001 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0002 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0003 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0004 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0005 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0006 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0007 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0008 : Tree := (.leaf
    [o17x6144,o17x5214,o17x5346,o17x6333,o17x5278,o17x5176,o17x5281,o17x5163])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0009 : Tree := (.split [o17x6128, o17x5197, o17x5347,
    o17x5154, o17x6154, o17x5085, o17x6256, o17x6182,
   o17x6157, o17x5237, o17x5272, o17x5273, o17x6163, o17x6013, o17x6239, o17x6076, o17x6022,
   o17x6243, o17x6332, o17x6255] q17x11f3_part_0005 q17x11f3_part_0006 q17x11f3_part_0007
    q17x11f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0010 : Tree := (.split [o17x5246, o17x5282, o17x6319,
    o17x6320, o17x6321, o17x6322, o17x5435, o17x6238,
   o17x5414, o17x6225, o17x5420, o17x6223, o17x6323, o17x6063, o17x5416, o17x6107, o17x6324,
   o17x6252, o17x6325, o17x5188, o17x6326, o17x6327, o17x6328, o17x6329, o17x5418, o17x6330,
   o17x6331] q17x11f3_part_0002 q17x11f3_part_0003 q17x11f3_part_0004 q17x11f3_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0011 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0012 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0013 : Tree := (.leaf [o17x6238])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0014 : Tree := (.leaf [o17x6178])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0015 : Tree := (.split [o17x6086, o17x5166, o17x6263,
    o17x6320, o17x5085,
   o17x5157, o17x6334] q17x11f3_part_0011 q17x11f3_part_0012 q17x11f3_part_0013 q17x11f3_part_0014)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0016 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0017 : Tree := (.leaf [o17x5166, o17x6033, o17x5348,
    o17x6329])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0018 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0019 : Tree := (.leaf
    [o17x6168,o17x6033,o17x5214,o17x5346,o17x6333,o17x5198,o17x6332])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0020 : Tree := (.leaf
    [o17x6168,o17x6033,o17x6110,o17x5214,o17x5346,o17x5348,o17x5198,o17x5168])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0021 : Tree := (.split [o17x5282, o17x5347, o17x6320,
    o17x5085, o17x5227, o17x6238, o17x5272, o17x6239,
   o17x5278, o17x6328] q17x11f3_part_0017 q17x11f3_part_0018 q17x11f3_part_0019 q17x11f3_part_0020)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0022 : Tree := (.leaf [o17x6086,
   o17x5355, o17x5166])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0023 : Tree := (.leaf [o17x5166,o17x5214,o17x6320])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0024 : Tree := (.leaf [o17x5355,o17x5214,o17x6204,o17x6178])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0025 : Tree := (.leaf [o17x5166,o17x5214])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0026 : Tree := (.split [o17x6033, o17x6034, o17x6180,
    o17x6110, o17x5346, o17x5282, o17x5347, o17x5348,
   o17x5227, o17x5272, o17x6159, o17x6239, o17x5157, o17x5278, o17x5168] q17x11f3_part_0022
    q17x11f3_part_0023 q17x11f3_part_0024 q17x11f3_part_0025)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0027 : Tree := (.split [o17x5246, o17x6144, o17x6128,
    o17x5197, o17x6319, o17x6321, o17x5154, o17x6154,
   o17x6157, o17x6133, o17x6163, o17x6042, o17x6013, o17x6014, o17x5419, o17x5466, o17x5420,
   o17x6087, o17x5404, o17x6063, o17x5421, o17x5416, o17x5350, o17x6242, o17x6243, o17x5176,
   o17x6326, o17x5163, o17x6255] q17x11f3_part_0015 q17x11f3_part_0016 q17x11f3_part_0021
    q17x11f3_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0028 : Tree := (.split [o17x5236, o17x5165, o17x5351,
    o17x5306, o17x6315, o17x5211, o17x6102,
    o17x5195, o17x5160, o17x5206, o17x6073, o17x6075, o17x6316, o17x5170, o17x6317, o17x6224,
    o17x5205, o17x5208, o17x5409, o17x6318, o17x5410, o17x5179, o17x5411, o17x5164, o17x5412]
    q17x11f3_part_0000 q17x11f3_part_0001 q17x11f3_part_0010 q17x11f3_part_0027)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0029 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0030 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0031 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0032 : Tree := (.leaf [o17x5201])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0033 : Tree := (.leaf [o17x6168,o17x5250,o17x5347,o17x6320])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0034 : Tree := (.split [o17x5236, o17x5204, o17x5325,
    o17x5206, o17x6159, o17x5420,
   o17x6348, o17x6073, o17x5314, o17x6239, o17x6106, o17x5218, o17x5410, o17x5164]
    q17x11f3_part_0030 q17x11f3_part_0031 q17x11f3_part_0032 q17x11f3_part_0033)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0035 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0036 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0037 : Tree := (.leaf
    [o17x6098,o17x5325,o17x5301,o17x6353,o17x6354,o17x5492])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0038 : Tree := (.leaf [o17x6074,o17x5325])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0039 : Tree := (.split [o17x5201, o17x6095, o17x6064,
    o17x6349, o17x5351, o17x6350, o17x5447, o17x5218,
   o17x6329, o17x5410, o17x6351, o17x6352] q17x11f3_part_0035 q17x11f3_part_0036 q17x11f3_part_0037
    q17x11f3_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0040 : Tree := (.leaf [o17x5351, o17x5228, o17x5410])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0041 : Tree := (.leaf
    [o17x6095,o17x6064,o17x6098,o17x5228,o17x6350])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0042 : Tree := (.leaf
    [o17x6145,o17x5268,o17x6098,o17x5228,o17x6187,o17x6188])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0043 : Tree := (.leaf
    [o17x5351,o17x5214,o17x6145,o17x5268,o17x5228,o17x6187,o17x6188])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0044 : Tree := (.split [o17x6168, o17x6349, o17x5248,
    o17x6152, o17x6155, o17x6204, o17x6315, o17x6167,
   o17x5325, o17x5266, o17x5259, o17x5436, o17x6348, o17x6193, o17x6117, o17x6353, o17x6355,
   o17x6106] q17x11f3_part_0040 q17x11f3_part_0041 q17x11f3_part_0042 q17x11f3_part_0043)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0045 : Tree := (.leaf [o17x6128])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0046 : Tree := (.leaf [o17x5259])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0047 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0048 : Tree := (.leaf [o17x6128])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0049 : Tree := (.split [o17x5236, o17x6168, o17x5214,
    o17x5250, o17x6152, o17x5347, o17x6204, o17x6167] q17x11f3_part_0045 q17x11f3_part_0046
    q17x11f3_part_0047 q17x11f3_part_0048)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0050 : Tree := (.split [o17x5246, o17x6180, o17x6166,
    o17x5282, o17x6321, o17x5318, o17x6153, o17x5435,
   o17x5413, o17x6344, o17x5194, o17x5240, o17x6182, o17x6199, o17x6238, o17x5241, o17x6345,
   o17x5160, o17x5427, o17x6225, o17x6223, o17x6346, o17x5416, o17x5208, o17x6347, o17x5281,
   o17x5429, o17x5430] q17x11f3_part_0034 q17x11f3_part_0039 q17x11f3_part_0044 q17x11f3_part_0049)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0051 : Tree := (.leaf [o17x6096, o17x5488, o17x5194,
    o17x6358, o17x6179, o17x5410])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0052 : Tree := (.leaf [o17x5248,o17x6096,o17x5488,o17x6358])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0053 : Tree := (.leaf
    [o17x6198,o17x5488,o17x5194,o17x6179,o17x6359])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0054 : Tree := (.leaf [o17x6166,o17x5325,o17x5488,o17x5194])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0055 : Tree := (.split [o17x5201, o17x6095, o17x6064,
    o17x5352, o17x5416, o17x6350, o17x5281,
   o17x6329, o17x5492] q17x11f3_part_0051 q17x11f3_part_0052 q17x11f3_part_0053 q17x11f3_part_0054)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0056 : Tree := (.leaf [o17x6096, o17x6358, o17x6329])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0057 : Tree := (.leaf [o17x6291,o17x6104,o17x6209,o17x6329])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0058 : Tree := (.leaf [o17x5248,o17x6291,o17x6209])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0059 : Tree := (.leaf
    [o17x5248,o17x6358,o17x6209,o17x5256,o17x5281,o17x6329])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0060 : Tree := (.split [o17x5201, o17x5142, o17x5153,
    o17x6198, o17x5352, o17x5488, o17x6353, o17x5416,
   o17x6350] q17x11f3_part_0056 q17x11f3_part_0057 q17x11f3_part_0058 q17x11f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0061 : Tree := (.leaf [o17x5270, o17x5281])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0062 : Tree := (.leaf [o17x6360])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0063 : Tree := (.leaf [o17x6156,o17x5396])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0064 : Tree := (.leaf [o17x5270,o17x5396])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0065 : Tree := (.split [o17x6095, o17x5153, o17x6165,
    o17x5248, o17x5232, o17x6198, o17x6322, o17x5488,
   o17x5427, o17x6209, o17x6350, o17x6179, o17x6359, o17x5256] q17x11f3_part_0061 q17x11f3_part_0062
    q17x11f3_part_0063 q17x11f3_part_0064)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0066 : Tree := (.leaf [o17x5201, o17x6095, o17x6166,
    o17x5492])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0067 : Tree := (.leaf
    [o17x5201,o17x6095,o17x6198,o17x5488,o17x5270])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0068 : Tree := (.leaf
    [o17x6168,o17x6112,o17x6198,o17x5270,o17x6188])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0069 : Tree := (.leaf
    [o17x6168,o17x6112,o17x6204,o17x6101,o17x5270,o17x5228,o17x6188])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0070 : Tree := (.split [o17x5248, o17x5246, o17x6180,
    o17x6145, o17x6152, o17x5325, o17x5194, o17x5240,
   o17x5266, o17x6148, o17x5259, o17x6223, o17x5320, o17x6353, o17x5336, o17x5416, o17x6350,
   o17x6179, o17x5281] q17x11f3_part_0066 q17x11f3_part_0067 q17x11f3_part_0068 q17x11f3_part_0069)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0071 : Tree := (.split [o17x6349, o17x6315, o17x6215,
    o17x5431, o17x6098, o17x5318, o17x5301, o17x5294,
   o17x5435, o17x5413, o17x6344, o17x6182, o17x6199, o17x5241, o17x5334, o17x5242, o17x6345,
   o17x5160, o17x6147, o17x5235, o17x6292, o17x6169, o17x5436, o17x6356, o17x6348, o17x6116,
   o17x5480, o17x5496, o17x5438, o17x5439, o17x5307, o17x6346, o17x6208, o17x5391, o17x6218,
   o17x6240, o17x6354, o17x6106, o17x5174, o17x5208, o17x5339, o17x6357, o17x6253, o17x5218,
   o17x6108] q17x11f3_part_0055 q17x11f3_part_0060 q17x11f3_part_0065 q17x11f3_part_0070)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0072 : Tree := (.leaf [o17x5174])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0073 : Tree := (.leaf [o17x5295,o17x6198])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0074 : Tree := (.leaf [o17x5295,o17x6198])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0075 : Tree := (.leaf [o17x6156])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0076 : Tree := (.split [o17x6180, o17x6204, o17x6181,
   o17x6223, o17x6193, o17x5307, o17x5228] q17x11f3_part_0072 q17x11f3_part_0073 q17x11f3_part_0074
    q17x11f3_part_0075)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0078 : Tree := (.leaf [o17x6210])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0079 : Tree := (.leaf [o17x6210])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0081 : Tree := (.split
    [o17x5295,o17x6198,o17x5431,o17x6209,o17x5277] q17x11f3_part_0077 q17x11f3_part_0078
    q17x11f3_part_0079 q17x11f3_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0083 : Tree := (.leaf [o17x6210])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0084 : Tree := (.leaf [o17x6210])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0086 : Tree := (.split [o17x5295,o17x6180,o17x6198,o17x6204]
    q17x11f3_part_0082 q17x11f3_part_0083 q17x11f3_part_0084 q17x11f3_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0087 : Tree := (.leaf [o17x5214, o17x6223])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0088 : Tree := (.leaf [o17x5295,o17x6198])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0089 : Tree := (.leaf [o17x5295,o17x5214,o17x6198])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0090 : Tree := (.leaf [o17x5214,o17x6223])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0091 : Tree := (.split [o17x6180, o17x6204, o17x6181,
    o17x6156, o17x6113, o17x5302, o17x6193, o17x5396] q17x11f3_part_0087 q17x11f3_part_0088
    q17x11f3_part_0089 q17x11f3_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0092 : Tree := (.split [o17x5264, o17x6168, o17x6145,
    o17x5232, o17x6155, o17x6112, o17x6176, o17x5216,
   o17x5268, o17x6215, o17x6167, o17x5318, o17x5294, o17x6153, o17x5435, o17x5194, o17x5270,
   o17x5240, o17x5271, o17x6182, o17x6199, o17x6238, o17x5241, o17x5242, o17x5266, o17x6148,
   o17x6169, o17x5259, o17x6361, o17x6117, o17x6346, o17x6353, o17x6208, o17x5336, o17x6188,
   o17x6106, o17x6179, o17x5208, o17x6359, o17x5281] q17x11f3_part_0076 q17x11f3_part_0081
    q17x11f3_part_0086 q17x11f3_part_0091)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0093 : Tree := (.leaf [o17x5236,
   o17x5413])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0094 : Tree := (.leaf [o17x5351,o17x6145])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0095 : Tree := (.leaf [o17x6199,o17x6184,o17x5208,o17x5245])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0096 : Tree := (.leaf [o17x5236,o17x6184])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0097 : Tree := (.split [o17x5250, o17x5257, o17x5318,
   o17x5435, o17x6225, o17x5420, o17x6346, o17x6221, o17x5443, o17x6189] q17x11f3_part_0093
    q17x11f3_part_0094 q17x11f3_part_0095 q17x11f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0098 : Tree := (.leaf [o17x5257, o17x6181, o17x6225,
   o17x6353, o17x6189])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0099 : Tree := (.leaf [o17x6181,o17x6225,o17x6353,o17x5336])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0100 : Tree := (.leaf [o17x5257,o17x6181,o17x6353,o17x6189])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0101 : Tree := (.leaf [o17x5257,o17x6181,o17x6225,o17x6189])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0102 : Tree := (.split [o17x6145, o17x5318, o17x5435,
    o17x6199, o17x6346] q17x11f3_part_0098 q17x11f3_part_0099 q17x11f3_part_0100 q17x11f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0103 : Tree := (.leaf [o17x6225, o17x6220])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0104 : Tree := (.leaf [o17x6112])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0105 : Tree := (.leaf [o17x6112])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0106 : Tree := (.leaf [o17x6220])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0107 : Tree := (.split [o17x6145, o17x5257, o17x5435,
    o17x6181, o17x6156, o17x6199, o17x6346, o17x6189] q17x11f3_part_0103 q17x11f3_part_0104
    q17x11f3_part_0105 q17x11f3_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0108 : Tree := (.leaf [o17x5236, o17x5318, o17x5435,
    o17x5420])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0109 : Tree := (.leaf
    [o17x5318,o17x5435,o17x6199,o17x5420,o17x6346,o17x5244])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0110 : Tree := (.leaf [o17x5318,o17x5435,o17x6183,o17x5244])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0111 : Tree := (.leaf [o17x5435,o17x6156,o17x6183,o17x5420])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0112 : Tree := (.split [o17x5250, o17x5257, o17x6181,
    o17x6184, o17x6225, o17x6220, o17x6251, o17x5317,
   o17x6189] q17x11f3_part_0108 q17x11f3_part_0109 q17x11f3_part_0110 q17x11f3_part_0111)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0113 : Tree := (.split [o17x5264, o17x6168, o17x6180,
    o17x5214, o17x6166, o17x5316, o17x5282, o17x6152,
   o17x6155, o17x6204, o17x5268, o17x6167, o17x5294, o17x6153, o17x5194, o17x5240, o17x6113,
   o17x6182, o17x5241, o17x5266, o17x5259, o17x6223, o17x5314, o17x5308, o17x6117, o17x5228,
   o17x6187, o17x6188, o17x6355, o17x5278, o17x5281] q17x11f3_part_0097 q17x11f3_part_0102
    q17x11f3_part_0107 q17x11f3_part_0112)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0114 : Tree := (.split [o17x6200, o17x5203, o17x6170,
    o17x5234, o17x6202, o17x5298, o17x5306, o17x5300,
   o17x5509, o17x6335, o17x6158, o17x5419, o17x6336, o17x5466, o17x5251, o17x6337, o17x6323,
   o17x5425, o17x6338, o17x6206, o17x6207, o17x5342, o17x5303, o17x6224, o17x6324, o17x5426,
   o17x5332, o17x5417, o17x6339, o17x5510, o17x6340, o17x6341, o17x5484, o17x6342, o17x6343]
    q17x11f3_part_0050 q17x11f3_part_0071 q17x11f3_part_0092 q17x11f3_part_0113)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0115 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0117 : Tree := (.leaf [o17x5257])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0118 : Tree := (.leaf [o17x5166,o17x5257])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0119 : Tree := (.split [o17x5355,
   o17x6033, o17x6180, o17x6110, o17x6129, o17x6178, o17x6315, o17x5348, o17x5227, o17x5345]
    q17x11f3_part_0115 q17x11f3_part_0116 q17x11f3_part_0117 q17x11f3_part_0118)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0120 : Tree := (.leaf [o17x6110, o17x6091, o17x5186,
    o17x5345])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0121 : Tree := (.leaf [o17x6320,o17x6022,o17x5412])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0122 : Tree := (.leaf [o17x5257,o17x6022])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0123 : Tree := (.leaf [o17x6180,o17x6129,o17x5257])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0124 : Tree := (.split [o17x6033, o17x5165, o17x6315,
    o17x5348, o17x5227, o17x5198, o17x6161, o17x6332] q17x11f3_part_0120 q17x11f3_part_0121
    q17x11f3_part_0122 q17x11f3_part_0123)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0125 : Tree := (.leaf [o17x6033, o17x6110])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0126 : Tree := (.leaf [o17x6170,o17x6178])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0127 : Tree := (.leaf [o17x6170,o17x6178])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0128 : Tree := (.leaf [o17x6033,o17x6170])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0129 : Tree := (.split [o17x6200, o17x5250, o17x5234,
    o17x5257, o17x6167, o17x5348, o17x5198, o17x6161,
   o17x5281] q17x11f3_part_0125 q17x11f3_part_0126 q17x11f3_part_0127 q17x11f3_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0130 : Tree := (.leaf [o17x5105])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0132 : Tree := (.leaf [o17x6167])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0133 : Tree := (.leaf [o17x5105])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0134 : Tree := (.split [o17x5355, o17x5166, o17x6033,
    o17x6180, o17x6110, o17x5257, o17x5348, o17x6248] q17x11f3_part_0130 q17x11f3_part_0131
    q17x11f3_part_0132 q17x11f3_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0135 : Tree := (.split [o17x6168, o17x5214, o17x6128,
    o17x5346, o17x5197, o17x6364, o17x6321, o17x6204, o17x5306,
   o17x5211, o17x6256, o17x5237, o17x5434, o17x5155, o17x6163, o17x6073, o17x5202, o17x5278,
   o17x5350, o17x6242, o17x6318, o17x5189, o17x6141, o17x5164, o17x6255] q17x11f3_part_0119
    q17x11f3_part_0124 q17x11f3_part_0129 q17x11f3_part_0134)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0136 : Tree := (.leaf [o17x5435,
   o17x5205, o17x6141, o17x5412])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0137 : Tree := (.leaf [o17x5284,o17x5435,o17x5205,o17x5412])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0138 : Tree := (.leaf [o17x6166,o17x5234,o17x6167,o17x5163])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0139 : Tree := (.leaf [o17x5234,o17x6167,o17x6141])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0140 : Tree := (.split [o17x6168, o17x5346, o17x5197,
    o17x6256, o17x6163, o17x6255] q17x11f3_part_0136 q17x11f3_part_0137 q17x11f3_part_0138
    q17x11f3_part_0139)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0141 : Tree := (.leaf [o17x5318, o17x6163, o17x6317,
    o17x5205, o17x5412])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0142 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0143 : Tree := (.leaf
    [o17x6168,o17x6180,o17x6166,o17x5257,o17x6167])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0144 : Tree := (.leaf
    [o17x6168,o17x6180,o17x6166,o17x5257,o17x6167])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0145 : Tree := (.split [o17x5165, o17x5250, o17x5234,
    o17x5298, o17x6320, o17x5435, o17x6102, o17x5484] q17x11f3_part_0141 q17x11f3_part_0142
    q17x11f3_part_0143 q17x11f3_part_0144)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0146 : Tree := (.leaf
    [o17x6168,o17x6180,o17x6166,o17x5234,o17x5298,o17x5257,o17x6167,o17x5484])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0147 : Tree := (.leaf
    [o17x6168,o17x6180,o17x6166,o17x5234,o17x5197,o17x5257,o17x6167,o17x6256])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0148 : Tree := (.split [o17x6200, o17x6170, o17x5214,
    o17x6128, o17x6321, o17x6203, o17x5306, o17x5300,
   o17x6182, o17x5434, o17x5509, o17x5155, o17x6236, o17x5198, o17x6225, o17x6073, o17x6075,
   o17x5416, o17x5443, o17x6365, o17x6318, o17x6161, o17x5281, o17x5164, o17x6342, o17x6331]
    q17x11f3_part_0140 q17x11f3_part_0145 q17x11f3_part_0146 q17x11f3_part_0147)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0149 : Tree := (.leaf [o17x6321, o17x5300, o17x5164])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0150 : Tree := (.leaf [o17x6321,o17x5300,o17x5164])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0151 : Tree := (.leaf [o17x5300,o17x5457])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0152 : Tree := (.leaf [o17x5231])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0153 : Tree := (.split [o17x6128, o17x5346, o17x6256,
    o17x5155,
   o17x5443, o17x5350, o17x6318] q17x11f3_part_0149 q17x11f3_part_0150 q17x11f3_part_0151
    q17x11f3_part_0152)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0154 : Tree := (.leaf [o17x6128,
   o17x6256])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0155 : Tree := (.leaf [o17x5264,o17x6128])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0156 : Tree := (.leaf [o17x5264,o17x5320])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0157 : Tree := (.leaf [o17x5264,o17x6128])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0158 : Tree := (.split [o17x5300, o17x5155, o17x5206,
    o17x6185, o17x5443, o17x6318, o17x5457] q17x11f3_part_0154 q17x11f3_part_0155 q17x11f3_part_0156
    q17x11f3_part_0157)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0159 : Tree := (.leaf [o17x5264,o17x5231,o17x5249,o17x5300])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0160 : Tree := (.leaf
    [o17x5231,o17x5249,o17x5346,o17x5195,o17x5155,o17x5350])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0161 : Tree := (.split [o17x6168, o17x6200, o17x6170,
    o17x6180, o17x5214, o17x5250, o17x6166, o17x5234,
   o17x6152, o17x5197, o17x6203, o17x6204, o17x5257, o17x6167, o17x6250, o17x6333, o17x5308,
   o17x6224, o17x6242, o17x5245, o17x5281] q17x11f3_part_0153 q17x11f3_part_0158 q17x11f3_part_0159
    q17x11f3_part_0160)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0162 : Tree := (.leaf [o17x5355, o17x6033, o17x6321,
    o17x5450])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0163 : Tree := (.leaf [o17x6248])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0164 : Tree := (.leaf [o17x5198,o17x5164])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0165 : Tree := (.leaf [o17x5231,o17x6248])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0166 : Tree := (.leaf [o17x5231,o17x6248])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0167 : Tree := (.split [o17x6321,o17x6178]
    q17x11f3_part_0163 q17x11f3_part_0164 q17x11f3_part_0165 q17x11f3_part_0166)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0168 : Tree := (.leaf [o17x5231,o17x6170,o17x6248])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0169 : Tree := (.leaf [o17x5231,o17x6170,o17x5450])
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0170 : Tree := (.split [o17x6168, o17x5166, o17x6180,
    o17x6110, o17x5214, o17x5250, o17x6128, o17x6166,
   o17x5234, o17x5346, o17x6152, o17x5197, o17x6203, o17x6204, o17x5257, o17x6167, o17x6256,
   o17x5195, o17x5237, o17x5434, o17x5155, o17x5278, o17x5350, o17x6318, o17x6255]
    q17x11f3_part_0162 q17x11f3_part_0167 q17x11f3_part_0168 q17x11f3_part_0169)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0171 : Tree := (.split [o17x5236, o17x5246, o17x5351,
    o17x5282, o17x6155, o17x6319, o17x5154, o17x6153,
   o17x6154, o17x5240, o17x6157, o17x5272, o17x5266, o17x5273, o17x5414, o17x6159, o17x5420,
   o17x6223, o17x5444, o17x5314, o17x6337, o17x6239, o17x6362, o17x5196, o17x5445, o17x6324,
   o17x5446, o17x6243, o17x6164, o17x5409, o17x6347, o17x6363, o17x6326, o17x5459]
    q17x11f3_part_0135 q17x11f3_part_0148 q17x11f3_part_0161 q17x11f3_part_0170)
/-- Generated certificate helper. -/
noncomputable def q17x11f3_part_0172 : Tree := (.split [] q17x11f3_part_0028
    q17x11f3_part_0029 q17x11f3_part_0114 q17x11f3_part_0171)

/-- Generated certificate tree. -/
noncomputable def q17x11f3 : Tree := q17x11f3_part_0172
theorem okq17x11f3 : (covered 17 dirs17 (5, 3, 3) (0, -1, 0) (1, 0, 1) q17x11f3 |||
  (sunMask% [
      "102z18/1000004z49/5z24/2z107/102z363/4z56/4z757/4z75/1z43/408000008z10/102z24/",
      "4z21/204z13/2z26/200401000001z25/a100000000010801z24/8z10/4z12/1z24/1z27/10000",
      "002z514/200400000000020000221204z59/11000002z80/2z135/804z14/20208z254/4z15/c4",
      "z113/2z27/8z18/48z37/400000000010011000008z66/4004z34/102z10/8z63/4z11/2z63/b0",
      "230200081008z29/1z17/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
