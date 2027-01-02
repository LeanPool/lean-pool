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


/-- Subdivision tree `q17x11f2` for the tripleq17x11face2 case. -/
noncomputable def q17x11f2Part0000 : Tree := (.leaf [o17x5136])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0001 : Tree := (.leaf [o17x5229])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0002 : Tree := (.leaf [o17x5136,o17x5229])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0003 : Tree := (.leaf [o17x5136])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0004 : Tree := (.split [o17x6053, o17x5107, o17x6043,
    o17x6013, o17x5118, o17x5473, o17x5100] q17x11f2Part0000 q17x11f2Part0001 q17x11f2Part0002
    q17x11f2Part0003)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0006 : Tree := (.leaf [o17x6061])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0007 : Tree := (.leaf [o17x6061])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0008 : Tree := (.leaf [o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0009 : Tree := (.split
    [o17x5107,o17x6043,o17x6013,o17x5118,o17x5473,o17x5229,o17x5260,o17x5100] q17x11f2Part0005
    q17x11f2Part0006 q17x11f2Part0007 q17x11f2Part0008)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0010 : Tree := (.leaf [o17x5107, o17x5118,
   o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0011 : Tree := (.leaf [o17x5144,o17x6262,o17x6085])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0012 : Tree := (.leaf [o17x5118,o17x6085,o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0013 : Tree := (.leaf [o17x6263,o17x6262,o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0014 : Tree := (.split [o17x5385, o17x5224, o17x5139,
    o17x6043, o17x5473, o17x5229] q17x11f2Part0010 q17x11f2Part0011 q17x11f2Part0012
    q17x11f2Part0013)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0016 : Tree := (.leaf [o17x5118])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0019 : Tree := (.split
    [o17x5385,o17x6263,o17x6053,o17x6249,o17x5136,o17x6043,o17x5229] q17x11f2Part0015
    q17x11f2Part0016 q17x11f2Part0017 q17x11f2Part0018)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0020 : Tree := (.split [o17x5355, o17x6008, o17x5082,
    o17x6033, o17x6034,
    o17x6035, o17x5104, o17x5131, o17x6037, o17x5225, o17x6010, o17x6011, o17x5135, o17x6040,
    o17x6041, o17x6042, o17x5088, o17x5145, o17x5112, o17x6115, o17x5117, o17x6015, o17x5089,
    o17x6054, o17x6017, o17x5328, o17x6055, o17x6050, o17x6261, o17x5448, o17x5137, o17x6022]
    q17x11f2Part0004 q17x11f2Part0009 q17x11f2Part0014 q17x11f2Part0019)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0022 : Tree := (.leaf [o17x6069])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0023 : Tree := (.leaf [o17x6069])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0025 : Tree := (.split [o17x5355, o17x5082, o17x6066,
    o17x6037, o17x6013, o17x6054,
   o17x6017, o17x6262, o17x5328, o17x5448, o17x6022, o17x6061] q17x11f2Part0021 q17x11f2Part0022
    q17x11f2Part0023 q17x11f2Part0024)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0026 : Tree := (.leaf [o17x5082,
   o17x6013, o17x5146, o17x6054])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0027 : Tree := (.leaf [o17x5082,o17x6268,o17x6269])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0028 : Tree := (.leaf [o17x6268,o17x5490,o17x6054,o17x6269])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0029 : Tree := (.leaf
    [o17x5355,o17x6013,o17x6054,o17x5328,o17x6270,o17x5448])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0030 : Tree := (.split [o17x6066, o17x6065, o17x6069,
    o17x6266, o17x6267, o17x6017, o17x6022] q17x11f2Part0026 q17x11f2Part0027 q17x11f2Part0028
    q17x11f2Part0029)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0031 : Tree := (.leaf [o17x6017,
   o17x6022])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0032 : Tree := (.leaf [o17x6271,o17x6269])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0033 : Tree := (.leaf [o17x6271,o17x6269])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0034 : Tree := (.leaf [o17x6269])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0035 : Tree := (.split [o17x5355, o17x6268, o17x6066,
    o17x6065, o17x6069, o17x6054, o17x5448] q17x11f2Part0031 q17x11f2Part0032 q17x11f2Part0033
    q17x11f2Part0034)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0036 : Tree := (.leaf [o17x6262, o17x6022, o17x6061])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0037 : Tree := (.leaf [o17x6069,o17x6262,o17x6022])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0038 : Tree := (.leaf [o17x6268,o17x6069])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0040 : Tree := (.split [o17x5355, o17x5082, o17x6066,
    o17x6037, o17x6054, o17x6017, o17x5328, o17x6270,
   o17x6261, o17x5448] q17x11f2Part0036 q17x11f2Part0037 q17x11f2Part0038 q17x11f2Part0039)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0041 : Tree := (.split [o17x5385, o17x6084, o17x6008,
    o17x6035, o17x5104, o17x5254, o17x5224, o17x5225,
   o17x6011, o17x6264, o17x6040, o17x5109, o17x5335, o17x5139, o17x5144, o17x5111, o17x5088,
   o17x5145, o17x5503, o17x6015, o17x5473, o17x5121, o17x6050, o17x6235, o17x6085, o17x6051,
   o17x6265, o17x5094] q17x11f2Part0025 q17x11f2Part0030 q17x11f2Part0035 q17x11f2Part0040)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0042 : Tree := (.leaf [o17x6261, o17x6085])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0043 : Tree := (.leaf [o17x6268,o17x6085])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0044 : Tree := (.leaf [o17x6268,o17x6085])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0045 : Tree := (.leaf [o17x6263,o17x5136,o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0046 : Tree := (.split [o17x6008, o17x5082, o17x6035,
    o17x5131, o17x6011, o17x6275, o17x5121,
   o17x6050, o17x6235, o17x6059] q17x11f2Part0042 q17x11f2Part0043 q17x11f2Part0044
    q17x11f2Part0045)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0047 : Tree := (.leaf [o17x5082, o17x5109])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0048 : Tree := (.leaf [o17x6271])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0049 : Tree := (.leaf [o17x6271])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0050 : Tree := (.leaf [o17x5082,o17x5131])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0051 : Tree := (.split [o17x6008, o17x6268, o17x6035,
    o17x5104, o17x6069, o17x6276, o17x6275, o17x6269,
   o17x6059] q17x11f2Part0047 q17x11f2Part0048 q17x11f2Part0049 q17x11f2Part0050)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0052 : Tree := (.leaf [o17x6174])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0053 : Tree := (.leaf [o17x6174])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0054 : Tree := (.split [o17x5385, o17x5355, o17x6084,
    o17x5254, o17x5134, o17x5224, o17x5225, o17x5226,
   o17x6264, o17x5364, o17x5335, o17x5139, o17x5143, o17x6272, o17x5145, o17x5473, o17x6054,
   o17x6273, o17x6274, o17x5229, o17x6055, o17x6270, o17x5448, o17x5137, o17x6051, o17x5260,
   o17x5094] q17x11f2Part0046 q17x11f2Part0051 q17x11f2Part0052 q17x11f2Part0053)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0058 : Tree := (.leaf [o17x6178,o17x6246])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0059 : Tree := (.split [o17x6035, o17x6263, o17x6053,
   o17x5135] q17x11f2Part0055 q17x11f2Part0056 q17x11f2Part0057 q17x11f2Part0058)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0060 : Tree := (.leaf [o17x6053])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0063 : Tree := (.leaf [o17x6053])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0064 : Tree := (.split
    [o17x6035,o17x5254,o17x6263,o17x5112,o17x6017] q17x11f2Part0060 q17x11f2Part0061
    q17x11f2Part0062 q17x11f2Part0063)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0065 : Tree := (.leaf [o17x6178,o17x6053])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0066 : Tree := (.leaf [o17x6035])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0067 : Tree := (.leaf [o17x5231,o17x5369])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0068 : Tree := (.leaf [o17x5231,o17x6178])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0069 : Tree := (.split
    [o17x5254,o17x6263,o17x5397,o17x6274,o17x5289] q17x11f2Part0065 q17x11f2Part0066
    q17x11f2Part0067 q17x11f2Part0068)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0070 : Tree := (.leaf [o17x6246])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0071 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0072 : Tree := (.leaf [o17x6246])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0073 : Tree := (.leaf [o17x6246])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0074 : Tree := (.split
    [o17x6035,o17x6263,o17x6178,o17x6053,o17x5135] q17x11f2Part0070 q17x11f2Part0071
    q17x11f2Part0072 q17x11f2Part0073)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0075 : Tree := (.split [o17x6086, o17x5355, o17x6008,
    o17x5082, o17x5131, o17x5134, o17x5224, o17x5083,
   o17x5225, o17x5226, o17x5364, o17x6277, o17x5139, o17x5136, o17x6041, o17x6272, o17x5145,
   o17x6043, o17x5117, o17x6275, o17x6054, o17x6137, o17x5370, o17x5229, o17x5121, o17x6055,
   o17x6050, o17x6092, o17x5137, o17x6171, o17x5138] q17x11f2Part0059 q17x11f2Part0064
    q17x11f2Part0069 q17x11f2Part0074)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0076 : Tree := (.split [o17x6032, o17x5102, o17x5103,
    o17x6036, o17x6062, o17x5356, o17x6151,
    o17x6146, o17x5106, o17x5084, o17x5357, o17x5358, o17x6056, o17x6083, o17x6233, o17x5110,
    o17x5115, o17x6057, o17x6177, o17x5359, o17x5360, o17x5361, o17x5132, o17x5156, o17x5230,
    o17x5093, o17x6257, o17x6258, o17x5122, o17x5123, o17x5095, o17x5402, o17x6123, o17x5384,
    o17x5130, o17x6259, o17x6260] q17x11f2Part0020 q17x11f2Part0041 q17x11f2Part0054
    q17x11f2Part0075)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0077 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0078 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0079 : Tree := (.leaf [o17x5389])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0080 : Tree := (.leaf [o17x6054])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0081 : Tree := (.split [o17x6032, o17x6008, o17x6035,
    o17x6011, o17x6015] q17x11f2Part0077 q17x11f2Part0078 q17x11f2Part0079 q17x11f2Part0080)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0082 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0084 : Tree := (.leaf [o17x5378])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0085 : Tree := (.leaf [o17x5226])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0086 : Tree := (.leaf [o17x5226])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0087 : Tree := (.split
    [o17x6032,o17x6035,o17x6216,o17x5389,o17x5397,o17x5505,o17x6284,o17x6274] q17x11f2Part0083
    q17x11f2Part0084 q17x11f2Part0085 q17x11f2Part0086)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0088 : Tree := (.leaf
    [o17x6032,o17x6008,o17x6035,o17x6216,o17x6054,o17x6284,o17x6274])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0089 : Tree := (.split [o17x5104, o17x6151, o17x5134,
   o17x5106, o17x5224, o17x5084, o17x5151, o17x6065, o17x6264, o17x6040, o17x5335, o17x5139,
   o17x5144, o17x6069, o17x5190, o17x5490, o17x5090, o17x6267, o17x6281, o17x6282, o17x6283,
   o17x5260] q17x11f2Part0081 q17x11f2Part0082 q17x11f2Part0087 q17x11f2Part0088)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0090 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0091 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0092 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0093 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0094 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0095 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0096 : Tree := (.split
    [o17x6174,o17x5263,o17x5224,o17x6011,o17x6290] q17x11f2Part0092 q17x11f2Part0093
    q17x11f2Part0094 q17x11f2Part0095)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0097 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0098 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0099 : Tree := (.leaf [o17x6032,o17x5226,o17x5215,o17x6292])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0100 : Tree := (.leaf [o17x6032,o17x5134,o17x5226,o17x6274])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0101 : Tree := (.split
    [o17x5263,o17x5369,o17x5224,o17x6291,o17x6290,o17x6283] q17x11f2Part0097 q17x11f2Part0098
    q17x11f2Part0099 q17x11f2Part0100)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0102 : Tree := (.split [o17x5104, o17x6216, o17x5395,
    o17x5389, o17x5397, o17x5151, o17x5505, o17x6214,
   o17x6212, o17x6264, o17x5387, o17x5144, o17x6285, o17x5365, o17x5090, o17x5378, o17x5442,
   o17x6231, o17x5403, o17x6282, o17x6286, o17x5468, o17x6287, o17x6288, o17x6289, o17x5147]
    q17x11f2Part0090 q17x11f2Part0091 q17x11f2Part0096 q17x11f2Part0101)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0107 : Tree := (.split [o17x5144, o17x6286]
    q17x11f2Part0103 q17x11f2Part0104 q17x11f2Part0105 q17x11f2Part0106)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0109 : Tree := (.leaf [o17x5478])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0110 : Tree := (.leaf [o17x5243])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0112 : Tree := (.split [o17x6174,o17x6294,o17x5144]
    q17x11f2Part0108 q17x11f2Part0109 q17x11f2Part0110 q17x11f2Part0111)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0113 : Tree := (.leaf [o17x6174,o17x5264,o17x6149,o17x6151])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0114 : Tree := (.leaf [o17x6286])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0115 : Tree := (.leaf [o17x6174])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0116 : Tree := (.leaf [o17x6174,o17x6149,o17x6151])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0117 : Tree := (.leaf [o17x6174,o17x6149,o17x6151])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0118 : Tree := (.split [o17x5144] q17x11f2Part0114
    q17x11f2Part0115 q17x11f2Part0116 q17x11f2Part0117)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0119 : Tree := (.split [o17x6032, o17x5263, o17x5369,
    o17x6216, o17x5395, o17x5224, o17x5389, o17x6291,
   o17x5226, o17x5215, o17x5505, o17x6214, o17x6212, o17x6293, o17x6292, o17x6290, o17x5378,
   o17x6274, o17x5321, o17x5392, o17x6282, o17x5468, o17x6288] q17x11f2Part0107 q17x11f2Part0112
    q17x11f2Part0113 q17x11f2Part0118)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0120 : Tree := (.leaf [o17x6008, o17x6035])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0121 : Tree := (.leaf [o17x6035,o17x5104])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0122 : Tree := (.leaf [o17x6284,o17x5392])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0123 : Tree := (.leaf [o17x6008,o17x5230])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0124 : Tree := (.split [o17x5263, o17x5225, o17x6040,
    o17x6258] q17x11f2Part0120 q17x11f2Part0121 q17x11f2Part0122 q17x11f2Part0123)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0125 : Tree := (.leaf [o17x6258])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0126 : Tree := (.leaf [o17x6291,o17x6295,o17x6286])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0127 : Tree := (.leaf [o17x5215])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0128 : Tree := (.leaf [o17x5215])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0129 : Tree := (.split
    [o17x5389,o17x5505,o17x6293,o17x6284,o17x5392] q17x11f2Part0125 q17x11f2Part0126
    q17x11f2Part0127 q17x11f2Part0128)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0130 : Tree := (.leaf [o17x6174])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0132 : Tree := (.leaf [o17x6174])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0133 : Tree := (.leaf [o17x6174])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0134 : Tree := (.split
    [o17x6232,o17x5215,o17x6293,o17x6194,o17x5392] q17x11f2Part0130 q17x11f2Part0131
    q17x11f2Part0132 q17x11f2Part0133)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0135 : Tree := (.leaf [o17x6174,o17x5225])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0136 : Tree := (.split [o17x6032, o17x6036, o17x5369,
    o17x6151, o17x5134, o17x6216, o17x5224, o17x5084,
   o17x5226, o17x6214, o17x6264, o17x6083, o17x5139, o17x5490, o17x6054, o17x6274, o17x6282,
   o17x6288] q17x11f2Part0124 q17x11f2Part0129 q17x11f2Part0134 q17x11f2Part0135)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0137 : Tree := (.split [o17x5385, o17x6084, o17x6271,
    o17x6268, o17x6066, o17x5254, o17x6062, o17x5356,
   o17x5476, o17x6210, o17x6038, o17x5086, o17x5363, o17x6058, o17x6132, o17x5143, o17x5386,
   o17x6134, o17x5477, o17x6135, o17x6177, o17x5359, o17x6082, o17x6269, o17x6273, o17x6278,
   o17x6279, o17x6280, o17x6235, o17x5367, o17x6051] q17x11f2Part0089 q17x11f2Part0102
    q17x11f2Part0119 q17x11f2Part0136)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0138 : Tree := (.leaf [o17x5385, o17x6066, o17x5356,
   o17x5232, o17x5225])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0139 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0140 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0141 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0142 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0143 : Tree := (.split [o17x5385,o17x6066,o17x5356,o17x5232]
    q17x11f2Part0139 q17x11f2Part0140 q17x11f2Part0141 q17x11f2Part0142)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0144 : Tree := (.leaf
    [o17x5264,o17x6149,o17x5232,o17x6216,o17x6301,o17x6192,o17x6235])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0145 : Tree := (.leaf [o17x5385,o17x5264,o17x5232])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0146 : Tree := (.split [o17x5369, o17x5134, o17x5224,
    o17x6181, o17x6083, o17x5139, o17x5087, o17x6293, o17x6054,
   o17x6298, o17x6299, o17x5383, o17x5384, o17x6300] q17x11f2Part0138 q17x11f2Part0143
    q17x11f2Part0144 q17x11f2Part0145)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0147 : Tree := (.leaf [o17x6149, o17x6109, o17x5369,
    o17x5232, o17x6216, o17x5224, o17x5389, o17x6302,
   o17x6301, o17x6184, o17x6079, o17x6231])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0148 : Tree := (.leaf [o17x6079, o17x6136, o17x5132])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0149 : Tree := (.leaf [o17x5389])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0150 : Tree := (.leaf [o17x5389])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0151 : Tree := (.leaf [o17x5389])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0152 : Tree := (.leaf [o17x6136])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0153 : Tree := (.split [o17x5395,o17x6079]
    q17x11f2Part0149 q17x11f2Part0150 q17x11f2Part0151 q17x11f2Part0152)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0154 : Tree := (.leaf [o17x6190,o17x5293,o17x6136])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0155 : Tree := (.leaf [o17x5145,o17x6136,o17x5132])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0156 : Tree := (.split [o17x5264, o17x6149, o17x6109,
    o17x5369, o17x6145, o17x5232, o17x6216, o17x6301,
   o17x5161, o17x6292, o17x6172, o17x6231, o17x6235] q17x11f2Part0148 q17x11f2Part0153
    q17x11f2Part0154 q17x11f2Part0155)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0157 : Tree := (.leaf [o17x5385])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0158 : Tree := (.leaf [o17x5385])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0159 : Tree := (.leaf [o17x6176])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0160 : Tree := (.leaf [o17x5385])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0161 : Tree := (.split [o17x5134, o17x6040, o17x6072,
    o17x6054] q17x11f2Part0157 q17x11f2Part0158 q17x11f2Part0159 q17x11f2Part0160)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0162 : Tree := (.leaf [o17x6040])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0163 : Tree := (.leaf [o17x6235])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0164 : Tree := (.leaf [o17x6040])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0165 : Tree := (.leaf [o17x6040])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0166 : Tree := (.split [o17x6301,o17x5161,o17x6292,o17x5132]
    q17x11f2Part0162 q17x11f2Part0163 q17x11f2Part0164 q17x11f2Part0165)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0167 : Tree := (.leaf [o17x6166,o17x6040])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0172 : Tree := (.split [o17x6176,o17x6040,o17x6072]
    q17x11f2Part0168 q17x11f2Part0169 q17x11f2Part0170 q17x11f2Part0171)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0173 : Tree := (.split [o17x5264, o17x6149, o17x5369,
    o17x6145, o17x5232, o17x6216, o17x6229, o17x6181,
   o17x5145, o17x6057, o17x6136, o17x6231] q17x11f2Part0161 q17x11f2Part0166 q17x11f2Part0167
    q17x11f2Part0172)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0174 : Tree := (.split [o17x6174, o17x6032, o17x6084,
    o17x5102, o17x5103, o17x5263, o17x6036, o17x5213,
   o17x6232, o17x6151, o17x5376, o17x6173, o17x5476, o17x5299, o17x5226, o17x6130, o17x6131,
   o17x5357, o17x6214, o17x6230, o17x5335, o17x5252, o17x6276, o17x6213, o17x5327, o17x6177,
   o17x6296, o17x5378, o17x5379, o17x6175, o17x6269, o17x6119, o17x6055, o17x6297]
    q17x11f2Part0146 q17x11f2Part0147 q17x11f2Part0156 q17x11f2Part0173)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0175 : Tree := (.leaf [o17x5083, o17x5207, o17x5093])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0176 : Tree := (.leaf [o17x5231,o17x6050])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0177 : Tree := (.leaf [o17x5231,o17x6282])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0178 : Tree := (.leaf [o17x5487])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0179 : Tree := (.split [o17x6263,
   o17x6091, o17x6246, o17x6256, o17x6043, o17x6137, o17x5156, o17x6241, o17x5138]
    q17x11f2Part0175 q17x11f2Part0176 q17x11f2Part0177 q17x11f2Part0178)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0180 : Tree := (.leaf [o17x6263, o17x6091])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0181 : Tree := (.leaf [o17x6174,o17x6084])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0182 : Tree := (.leaf [o17x6174,o17x6084])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0183 : Tree := (.leaf [o17x6263,o17x6091,o17x6173])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0184 : Tree := (.split [o17x5231, o17x5106, o17x6277,
    o17x6043, o17x6177, o17x6278, o17x6274, o17x5156,
   o17x6282, o17x5487, o17x5138] q17x11f2Part0180 q17x11f2Part0181 q17x11f2Part0182
    q17x11f2Part0183)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0185 : Tree := (.leaf [o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0186 : Tree := (.leaf [o17x6174])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0187 : Tree := (.leaf [o17x6174])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0188 : Tree := (.leaf [o17x6140,o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0189 : Tree := (.split [o17x5231, o17x6091, o17x5106,
    o17x6173, o17x5283, o17x5421, o17x6018, o17x6241,
   o17x5487] q17x11f2Part0185 q17x11f2Part0186 q17x11f2Part0187 q17x11f2Part0188)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0190 : Tree := (.leaf [o17x6263, o17x6256, o17x6138])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0191 : Tree := (.leaf [o17x5231,o17x6263,o17x6043])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0192 : Tree := (.leaf [o17x5231,o17x5283,o17x5228])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0193 : Tree := (.leaf [o17x5231,o17x6144,o17x6263])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0194 : Tree := (.split [o17x6128, o17x6091, o17x5106,
    o17x5421, o17x6018, o17x6241, o17x5487, o17x6140,
   o17x5138] q17x11f2Part0190 q17x11f2Part0191 q17x11f2Part0192 q17x11f2Part0193)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0195 : Tree := (.split [o17x6086, o17x5355, o17x6032,
    o17x6008, o17x5082, o17x6062, o17x5356,
   o17x6151, o17x6146, o17x5134, o17x5224, o17x6129, o17x6178, o17x5139, o17x5136, o17x6275,
   o17x6054, o17x6310, o17x6055, o17x6283, o17x5094, o17x5095, o17x5402] q17x11f2Part0179
    q17x11f2Part0184 q17x11f2Part0189 q17x11f2Part0194)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0196 : Tree := (.leaf [o17x6008, o17x5084, o17x6177,
    o17x6248])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0197 : Tree := (.leaf [o17x5263,o17x5476,o17x6293])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0198 : Tree := (.leaf [o17x5263,o17x6294,o17x5476])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0199 : Tree := (.leaf [o17x5421])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0200 : Tree := (.leaf [o17x5263,o17x6294])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0201 : Tree := (.leaf [o17x5263,o17x6294])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0202 : Tree := (.leaf [o17x5263,o17x5421])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0203 : Tree := (.split [o17x6129,o17x5217]
    q17x11f2Part0199 q17x11f2Part0200 q17x11f2Part0201 q17x11f2Part0202)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0204 : Tree := (.split [o17x6174, o17x5385, o17x5355,
    o17x6032, o17x6084, o17x5356, o17x6151, o17x5134,
   o17x5106, o17x5224, o17x6083, o17x5139] q17x11f2Part0196 q17x11f2Part0197 q17x11f2Part0198
    q17x11f2Part0203)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0205 : Tree := (.leaf [o17x5385, o17x5356, o17x6294,
    o17x5134])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0206 : Tree := (.leaf
    [o17x5385,o17x5264,o17x6032,o17x6294,o17x5134])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0207 : Tree := (.leaf [o17x5385])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0208 : Tree := (.leaf [o17x5385])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0210 : Tree := (.leaf [o17x5348])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0211 : Tree := (.split [o17x5264, o17x6143, o17x6149,
    o17x5214, o17x6145, o17x6176, o17x6136, o17x6231] q17x11f2Part0207 q17x11f2Part0208
    q17x11f2Part0209 q17x11f2Part0210)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0212 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0213 : Tree := (.leaf [o17x6177])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0214 : Tree := (.leaf [o17x6143,o17x6147])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0215 : Tree := (.leaf [o17x6147,o17x5235])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0216 : Tree := (.split [o17x5385,o17x6294,o17x5134]
    q17x11f2Part0212 q17x11f2Part0213 q17x11f2Part0214 q17x11f2Part0215)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0217 : Tree := (.split [o17x6174, o17x6084, o17x5263,
    o17x6036, o17x5213, o17x5369, o17x6151, o17x5232,
   o17x5106, o17x6173, o17x5224, o17x6129, o17x6131, o17x5262, o17x5217, o17x6114, o17x6311,
   o17x6072, o17x5114, o17x5327, o17x6175, o17x5396, o17x5321, o17x6312, o17x6313]
    q17x11f2Part0205 q17x11f2Part0206 q17x11f2Part0211 q17x11f2Part0216)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0218 : Tree := (.leaf [o17x6032, o17x6144, o17x5356,
    o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0219 : Tree := (.leaf [o17x6032,o17x5356,o17x5283,o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0220 : Tree := (.leaf [o17x6144,o17x5356])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0221 : Tree := (.leaf [o17x6032,o17x6144])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0222 : Tree := (.split [o17x5355, o17x6008, o17x6151,
    o17x6091, o17x5228,
   o17x6241, o17x6055, o17x6140] q17x11f2Part0218 q17x11f2Part0219 q17x11f2Part0220
    q17x11f2Part0221)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0223 : Tree := (.leaf [o17x6032,o17x6091])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0224 : Tree := (.leaf [o17x5232,o17x6091,o17x6241])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0225 : Tree := (.leaf [o17x5232,o17x6091,o17x6111])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0226 : Tree := (.leaf [o17x5232,o17x6091,o17x6111])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0227 : Tree := (.split [o17x6174,o17x5355,o17x5356,o17x6151]
    q17x11f2Part0223 q17x11f2Part0224 q17x11f2Part0225 q17x11f2Part0226)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0228 : Tree := (.leaf [o17x5228])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0229 : Tree := (.leaf [o17x5356])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0230 : Tree := (.leaf [o17x6147,o17x5235,o17x5396])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0231 : Tree := (.leaf [o17x5228])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0232 : Tree := (.split
    [o17x6174,o17x6151,o17x5232,o17x6111,o17x6112] q17x11f2Part0228 q17x11f2Part0229
    q17x11f2Part0230 q17x11f2Part0231)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0233 : Tree := (.leaf [o17x5355,o17x6143])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0234 : Tree := (.leaf [o17x6151,o17x5232])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0235 : Tree := (.leaf [o17x6145,o17x6151,o17x5232])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0236 : Tree := (.leaf [o17x6143,o17x6136])
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0237 : Tree := (.split
    [o17x6008,o17x6144,o17x6111,o17x5228,o17x6140] q17x11f2Part0233 q17x11f2Part0234
    q17x11f2Part0235 q17x11f2Part0236)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0238 : Tree := (.split [o17x5385, o17x5231, o17x5082,
    o17x6062, o17x6109, o17x5369, o17x6146, o17x5134,
   o17x5106, o17x6173, o17x5224, o17x6129, o17x5215, o17x5135, o17x5227, o17x6314, o17x5217,
   o17x6083, o17x5139, o17x5125, o17x6290, o17x5450, o17x6047, o17x6135, o17x5421, o17x6137,
   o17x5094, o17x5095, o17x5487] q17x11f2Part0222 q17x11f2Part0227 q17x11f2Part0232
    q17x11f2Part0237)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0239 : Tree := (.split [o17x5254, o17x5131, o17x5225,
    o17x5397, o17x5226, o17x6078, o17x6053, o17x6130,
   o17x6039, o17x6058, o17x5364, o17x6040, o17x6132, o17x5374, o17x5145, o17x6134, o17x5398,
   o17x5113, o17x6285, o17x6303, o17x5117, o17x6045, o17x5365, o17x5229, o17x6304, o17x5137,
   o17x5230, o17x5400, o17x6305, o17x6306, o17x5289, o17x6307, o17x6308, o17x6125, o17x5124,
   o17x6309] q17x11f2Part0195 q17x11f2Part0204 q17x11f2Part0217 q17x11f2Part0238)
/-- Generated certificate helper. -/
noncomputable def q17x11f2Part0240 : Tree := (.split [] q17x11f2Part0076
    q17x11f2Part0137 q17x11f2Part0174 q17x11f2Part0239)

/-- Generated certificate tree. -/
noncomputable def q17x11f2 : Tree := q17x11f2Part0240
theorem okq17x11f2 : (covered 17 dirs17 (5, 3, 3) (0, 1, 0) (1, 0, 1) q17x11f2 |||
  (sunMask% [
      "90001z69/4z37/2z114/4z37/2z185/8z30/40000000002008z56/8z120/8z98/az28/8z37/4z1",
      "39/1z13/4z24/8z30/16000024000000000401z169/1z405/100030003000002z19/8c001z40/2",
      "04z28/8z16/4z57/80008z75/8z26/1z12/8ez32/108487z208/48z14/10071cz1147/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
