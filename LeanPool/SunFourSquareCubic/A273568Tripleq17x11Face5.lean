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


/-- Subdivision tree `q17x11f5` for the tripleq17x11face5 case. -/
noncomputable def q17x11f5_part_0000 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0001 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0002 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0003 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0004 : Tree := (.leaf [o17x5226])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0005 : Tree := (.leaf [o17x5258])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0006 : Tree := (.split [o17x5385, o17x6084, o17x5356,
    o17x5478, o17x6011,
   o17x6082, o17x5403] q17x11f5_part_0002 q17x11f5_part_0003 q17x11f5_part_0004 q17x11f5_part_0005)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0007 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0008 : Tree := (.leaf [o17x5385,
   o17x6032, o17x6084])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0009 : Tree := (.leaf [o17x6084,o17x6109,o17x5478])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0010 : Tree := (.leaf [o17x6084,o17x6109])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0011 : Tree := (.leaf [o17x6032,o17x6109,o17x5299,o17x5226])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0012 : Tree := (.split [o17x5102, o17x5103, o17x5263,
    o17x5213, o17x6151, o17x6190, o17x6173, o17x6131,
   o17x6132, o17x6184, o17x5243, o17x5319, o17x6082, o17x6397, o17x6160] q17x11f5_part_0008
    q17x11f5_part_0009 q17x11f5_part_0010 q17x11f5_part_0011)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0013 : Tree := (.leaf [o17x6084, o17x5102, o17x6131,
    o17x5177])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0014 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0015 : Tree := (.leaf
    [o17x5264,o17x5102,o17x5213,o17x6109,o17x6151,o17x6131,o17x6398,o17x6397])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0016 : Tree := (.leaf
    [o17x5264,o17x5102,o17x6109,o17x6151,o17x5398,o17x6398,o17x6399])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0017 : Tree := (.split [o17x6190, o17x6173, o17x5478,
    o17x6011, o17x6132, o17x5258, o17x6184, o17x5319,
   o17x6160, o17x5312] q17x11f5_part_0013 q17x11f5_part_0014 q17x11f5_part_0015 q17x11f5_part_0016)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0018 : Tree := (.split [o17x6149, o17x5254, o17x5369,
    o17x6216, o17x5395, o17x5389, o17x6301, o17x5239,
   o17x5364, o17x5472, o17x5087, o17x5088, o17x5386, o17x5161, o17x6292, o17x6290, o17x6361,
   o17x6285, o17x6081, o17x6135, o17x5473, o17x6104, o17x5474, o17x6279, o17x6231, o17x5380,
   o17x5475, o17x6259, o17x5381] q17x11f5_part_0006 q17x11f5_part_0007 q17x11f5_part_0012
    q17x11f5_part_0017)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0019 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0020 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0021 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0022 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0023 : Tree := (.leaf
    [o17x5254,o17x6109,o17x6151,o17x5398,o17x6160,o17x6279,o17x6189,o17x6259])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0024 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0025 : Tree := (.split [o17x5369, o17x6216, o17x6173,
    o17x6301, o17x6011, o17x5357, o17x5239, o17x5364,
   o17x5483, o17x6233, o17x5472, o17x6184, o17x5087, o17x5386, o17x5319, o17x5486, o17x5092,
   o17x5475, o17x6399, o17x5381] q17x11f5_part_0021 q17x11f5_part_0022 q17x11f5_part_0023
    q17x11f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0026 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0027 : Tree := (.split [o17x6149, o17x6190, o17x5395,
    o17x5478, o17x5389, o17x5318, o17x6101, o17x5258,
   o17x6290, o17x6219, o17x5436, o17x5311, o17x5480, o17x5473, o17x5438, o17x6104, o17x6105,
   o17x6400, o17x5336, o17x5474, o17x6401, o17x5312, o17x5177, o17x5447, o17x6402, o17x5428,
   o17x5430] q17x11f5_part_0019 q17x11f5_part_0020 q17x11f5_part_0025 q17x11f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0028 : Tree := (.split [o17x6174, o17x6066, o17x6232,
    o17x6198, o17x5467, o17x5505, o17x6214,
    o17x6212, o17x6266, o17x6103, o17x5502, o17x5503, o17x5365, o17x5378, o17x6267, o17x5441,
    o17x6269, o17x6218, o17x6393, o17x6394, o17x6298, o17x5337, o17x6299, o17x6395, o17x6396]
    q17x11f5_part_0000 q17x11f5_part_0001 q17x11f5_part_0018 q17x11f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0029 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0031 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0032 : Tree := (.leaf [o17x6084,o17x6130])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0033 : Tree := (.leaf [o17x6130])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0034 : Tree := (.split [o17x6032,
   o17x5102, o17x5263, o17x5213, o17x5224, o17x5226, o17x5467, o17x6131, o17x6132, o17x6228]
    q17x11f5_part_0030 q17x11f5_part_0031 q17x11f5_part_0032 q17x11f5_part_0033)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0035 : Tree := (.leaf [o17x5213, o17x5376, o17x6134,
    o17x6228])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0036 : Tree := (.leaf [o17x5478,o17x5092,o17x6396])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0037 : Tree := (.leaf [o17x5263,o17x5224,o17x6130])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0038 : Tree := (.leaf [o17x6130,o17x5092])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0039 : Tree := (.split [o17x5102, o17x6066, o17x5467,
    o17x6131, o17x6132, o17x6398, o17x5245, o17x6399] q17x11f5_part_0035 q17x11f5_part_0036
    q17x11f5_part_0037 q17x11f5_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0040 : Tree := (.leaf [o17x6036])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0041 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0042 : Tree := (.leaf [o17x6036])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0043 : Tree := (.leaf [o17x5269])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0044 : Tree := (.split [o17x6032, o17x5295, o17x5102,
    o17x5263, o17x5213, o17x6130, o17x6131, o17x5379] q17x11f5_part_0040 q17x11f5_part_0041
    q17x11f5_part_0042 q17x11f5_part_0043)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0045 : Tree := (.leaf [o17x5102, o17x5213])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0046 : Tree := (.leaf [o17x5249,o17x5226])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0047 : Tree := (.leaf [o17x5102,o17x5249])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0048 : Tree := (.leaf [o17x5249,o17x5226])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0049 : Tree := (.split [o17x5295, o17x6166, o17x6145,
    o17x6130, o17x5269, o17x6131, o17x6398, o17x5245,
   o17x6189] q17x11f5_part_0045 q17x11f5_part_0046 q17x11f5_part_0047 q17x11f5_part_0048)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0050 : Tree := (.split [o17x5264, o17x6109, o17x5369,
    o17x6151, o17x6216, o17x5476, o17x5389, o17x6198, o17x5299,
   o17x5357, o17x6212, o17x6404, o17x6233, o17x6079, o17x5386, o17x5502, o17x6175, o17x6160,
   o17x6231, o17x5380, o17x6313, o17x5337, o17x6395, o17x6142, o17x5381] q17x11f5_part_0034
    q17x11f5_part_0039 q17x11f5_part_0044 q17x11f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0051 : Tree := (.leaf [o17x6101,
   o17x6269, o17x6142, o17x6396])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0052 : Tree := (.leaf [o17x6192,o17x6101,o17x6269,o17x6396])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0053 : Tree := (.leaf [o17x6145,o17x5269,o17x6142])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0054 : Tree := (.leaf [o17x5250,o17x6145,o17x5269,o17x6259])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0055 : Tree := (.split [o17x5264, o17x6151, o17x6216,
    o17x5357, o17x5386, o17x5381] q17x11f5_part_0051 q17x11f5_part_0052 q17x11f5_part_0053
    q17x11f5_part_0054)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0056 : Tree := (.leaf [o17x6322, o17x5386, o17x5365,
    o17x6269, o17x6396])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0057 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0058 : Tree := (.leaf
    [o17x5264,o17x5263,o17x5250,o17x6130,o17x5269])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0059 : Tree := (.leaf
    [o17x5264,o17x5263,o17x5250,o17x6130,o17x5269])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0060 : Tree := (.split [o17x6066, o17x6166, o17x6145,
    o17x6202, o17x5478, o17x5505, o17x6101, o17x6342] q17x11f5_part_0056 q17x11f5_part_0057
    q17x11f5_part_0058 q17x11f5_part_0059)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0061 : Tree := (.leaf
    [o17x5264,o17x5263,o17x5250,o17x6145,o17x6216,o17x6130,o17x5269,o17x5357])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0062 : Tree := (.leaf
    [o17x5264,o17x5263,o17x5250,o17x6145,o17x6202,o17x6130,o17x5269,o17x6342])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0063 : Tree := (.split [o17x5295, o17x5249, o17x6109,
    o17x5369, o17x5293, o17x5389, o17x6198, o17x6215,
   o17x6404, o17x6199, o17x5483, o17x6079, o17x5285, o17x5502, o17x5503, o17x6398, o17x5436,
   o17x6104, o17x6405, o17x5507, o17x5245, o17x6189, o17x5337, o17x5484, o17x5430, o17x6395]
    q17x11f5_part_0055 q17x11f5_part_0060 q17x11f5_part_0061 q17x11f5_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0064 : Tree := (.leaf [o17x6032, o17x5102, o17x5389,
    o17x6115])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0065 : Tree := (.leaf [o17x5379])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0066 : Tree := (.leaf [o17x6398,o17x6395])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0067 : Tree := (.leaf [o17x6143,o17x5379])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0068 : Tree := (.leaf [o17x6143,o17x5379])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0069 : Tree := (.split [o17x5389,o17x5226]
    q17x11f5_part_0065 q17x11f5_part_0066 q17x11f5_part_0067 q17x11f5_part_0068)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0070 : Tree := (.leaf [o17x6143,o17x5249,o17x6115])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0071 : Tree := (.leaf [o17x6143,o17x5249,o17x5379])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0072 : Tree := (.split [o17x5264, o17x5295, o17x5263,
    o17x5213, o17x6109, o17x5369, o17x5250, o17x6166,
   o17x6145, o17x6151, o17x5232, o17x6216, o17x5293, o17x5299, o17x6130, o17x5269, o17x5357,
   o17x6214, o17x6404, o17x6233, o17x6079, o17x6160, o17x6231, o17x5337, o17x5381]
    q17x11f5_part_0064 q17x11f5_part_0069 q17x11f5_part_0070 q17x11f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0073 : Tree := (.leaf [o17x5389, o17x6215, o17x6395])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0074 : Tree := (.leaf [o17x5389,o17x6215,o17x6395])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0075 : Tree := (.leaf [o17x6143])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0076 : Tree := (.leaf [o17x6215,o17x6406])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0077 : Tree := (.split [o17x5369, o17x6151, o17x5357,
    o17x6079,
   o17x6405, o17x6231, o17x5337] q17x11f5_part_0073 q17x11f5_part_0074 q17x11f5_part_0075
    q17x11f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0078 : Tree := (.leaf [o17x5369,
   o17x5357])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0079 : Tree := (.leaf [o17x6168,o17x5369])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0080 : Tree := (.leaf [o17x6168,o17x5369])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0081 : Tree := (.leaf [o17x6168,o17x6116])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0082 : Tree := (.split [o17x6215, o17x6079, o17x6103,
    o17x5253, o17x6405, o17x5337, o17x6406] q17x11f5_part_0078 q17x11f5_part_0079 q17x11f5_part_0080
    q17x11f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0083 : Tree := (.leaf
    [o17x6143,o17x6170,o17x6151,o17x6214,o17x6079,o17x6231])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0084 : Tree := (.leaf [o17x6168,o17x6143,o17x6170,o17x6215])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0085 : Tree := (.split [o17x5264, o17x5295, o17x5249,
    o17x5263, o17x6109, o17x5250, o17x6166, o17x6145,
   o17x5232, o17x6216, o17x5293, o17x5299, o17x6130, o17x6167, o17x5335, o17x5398, o17x6172,
   o17x5441, o17x5380, o17x6189, o17x6161] q17x11f5_part_0077 q17x11f5_part_0082 q17x11f5_part_0083
    q17x11f5_part_0084)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0086 : Tree := (.split [o17x6174, o17x6149, o17x6232,
    o17x6190, o17x5395, o17x5238, o17x6301, o17x6156,
   o17x5262, o17x5239, o17x6230, o17x6183, o17x5472, o17x6184, o17x5243, o17x6290, o17x6219,
   o17x5319, o17x5311, o17x6217, o17x5394, o17x6213, o17x5496, o17x5438, o17x6284, o17x6403,
   o17x6234, o17x5498, o17x5474, o17x5475, o17x5275, o17x5500, o17x6393, o17x6162]
    q17x11f5_part_0050 q17x11f5_part_0063 q17x11f5_part_0072 q17x11f5_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0087 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0088 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0089 : Tree := (.leaf [o17x5264,o17x6166,o17x6173,o17x5478])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0090 : Tree := (.leaf [o17x6411])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0091 : Tree := (.split [o17x6174, o17x6302, o17x6229,
    o17x6103, o17x5243, o17x6290,
   o17x5424, o17x5502, o17x5319, o17x6213, o17x5307, o17x6122, o17x6298, o17x5200]
    q17x11f5_part_0087 q17x11f5_part_0088 q17x11f5_part_0089 q17x11f5_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0092 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0093 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0094 : Tree := (.leaf [o17x5159,o17x6229])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0095 : Tree := (.leaf
    [o17x5431,o17x6229,o17x6412,o17x5303,o17x5510,o17x6108])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0096 : Tree := (.split [o17x6411, o17x5142, o17x5153,
    o17x5203, o17x6232, o17x5439, o17x6327, o17x6122,
   o17x5177, o17x6298, o17x5433, o17x5200] q17x11f5_part_0092 q17x11f5_part_0093 q17x11f5_part_0094
    q17x11f5_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0097 : Tree := (.leaf [o17x5369])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0098 : Tree := (.leaf [o17x6356])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0099 : Tree := (.leaf [o17x5369])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0100 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0101 : Tree := (.split [o17x6174, o17x5264, o17x6109,
    o17x6166, o17x5232, o17x6173, o17x5299, o17x5269] q17x11f5_part_0097 q17x11f5_part_0098
    q17x11f5_part_0099 q17x11f5_part_0100)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0102 : Tree := (.leaf [o17x6232, o17x6139, o17x6298])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0103 : Tree := (.leaf
    [o17x5142,o17x5153,o17x5431,o17x5439,o17x6139])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0104 : Tree := (.leaf
    [o17x6109,o17x6232,o17x5234,o17x6176,o17x6160,o17x6139,o17x5277])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0105 : Tree := (.leaf
    [o17x5234,o17x6176,o17x5431,o17x6139,o17x5277,o17x5279])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0106 : Tree := (.split [o17x5264, o17x6165, o17x5203,
    o17x5232, o17x5238, o17x5299, o17x5467, o17x5269,
   o17x6229, o17x6230, o17x6225, o17x5424, o17x6356, o17x5302, o17x5309, o17x6136, o17x5303,
   o17x5338] q17x11f5_part_0102 q17x11f5_part_0103 q17x11f5_part_0104 q17x11f5_part_0105)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0107 : Tree := (.split [o17x6149, o17x5263, o17x5250,
    o17x6190, o17x5389, o17x6322, o17x5488, o17x6156,
   o17x6210, o17x5262, o17x6101, o17x6408, o17x5387, o17x5483, o17x5509, o17x5258, o17x6148,
   o17x6266, o17x6409, o17x5436, o17x5311, o17x6104, o17x6218, o17x5500, o17x6295, o17x6189,
   o17x6410, o17x6331] q17x11f5_part_0091 q17x11f5_part_0096 q17x11f5_part_0101 q17x11f5_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0108 : Tree := (.leaf [o17x6097, o17x6210, o17x6344,
    o17x5396, o17x6415, o17x6298])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0109 : Tree := (.leaf [o17x6165,o17x6097,o17x6344,o17x6415])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0110 : Tree := (.leaf [o17x5250,o17x6229,o17x6210,o17x6344])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0111 : Tree := (.leaf
    [o17x5306,o17x6210,o17x6344,o17x5396,o17x5256])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0112 : Tree := (.split [o17x6411, o17x5142, o17x5153,
    o17x6291, o17x5439, o17x6104, o17x6189,
   o17x5177, o17x6108] q17x11f5_part_0108 q17x11f5_part_0109 q17x11f5_part_0110 q17x11f5_part_0111)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0113 : Tree := (.leaf [o17x6097, o17x6415, o17x5177])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0114 : Tree := (.leaf [o17x5352,o17x6206,o17x5416,o17x5177])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0115 : Tree := (.leaf
    [o17x6165,o17x6206,o17x6415,o17x6189,o17x5177,o17x6359])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0116 : Tree := (.leaf [o17x6165,o17x5352,o17x6206])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0117 : Tree := (.split [o17x6411, o17x5142, o17x5153,
    o17x6291, o17x5306, o17x6344, o17x5439, o17x6104,
   o17x5303] q17x11f5_part_0113 q17x11f5_part_0114 q17x11f5_part_0115 q17x11f5_part_0116)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0118 : Tree := (.leaf [o17x6411, o17x5153, o17x5250,
    o17x6108])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0119 : Tree := (.leaf
    [o17x6411,o17x5153,o17x5306,o17x6181,o17x6344])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0120 : Tree := (.leaf
    [o17x5264,o17x5299,o17x5216,o17x5435,o17x6181,o17x6139,o17x5277])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0121 : Tree := (.leaf
    [o17x5264,o17x5216,o17x5306,o17x6181,o17x5277])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0122 : Tree := (.split [o17x6165, o17x6149, o17x5263,
    o17x5234, o17x5232, o17x6229, o17x6156, o17x6210,
   o17x6230, o17x5241, o17x6356, o17x6116, o17x5311, o17x5396, o17x5439, o17x6104, o17x5303,
   o17x6252, o17x6189] q17x11f5_part_0118 q17x11f5_part_0119 q17x11f5_part_0120 q17x11f5_part_0121)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0123 : Tree := (.leaf [o17x6181, o17x6189])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0124 : Tree := (.leaf [o17x5426])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0125 : Tree := (.leaf [o17x6181,o17x6179])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0126 : Tree := (.leaf [o17x6181,o17x6179])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0127 : Tree := (.split [o17x5142, o17x5153, o17x6165,
    o17x5248, o17x5232, o17x5306, o17x5318, o17x6344,
   o17x6409, o17x5396, o17x5439, o17x6206, o17x6359, o17x5256] q17x11f5_part_0123 q17x11f5_part_0124
    q17x11f5_part_0125 q17x11f5_part_0126)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0128 : Tree := (.split [o17x5203, o17x5467, o17x5300,
    o17x5431, o17x6098, o17x6322, o17x6412, o17x5488,
   o17x6205, o17x6101, o17x6408, o17x5387, o17x5483, o17x5509, o17x6335, o17x6158, o17x6148,
   o17x6147, o17x6266, o17x5235, o17x6225, o17x5424, o17x5259, o17x5466, o17x5251, o17x5320,
   o17x6323, o17x6362, o17x5307, o17x6413, o17x6218, o17x6414, o17x5342, o17x6295, o17x6106,
   o17x6324, o17x6350, o17x5417, o17x6339, o17x5208, o17x5322, o17x5510, o17x6122, o17x6237,
   o17x5492] q17x11f5_part_0112 q17x11f5_part_0117 q17x11f5_part_0122 q17x11f5_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0129 : Tree := (.leaf [o17x6174,
   o17x6408])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0130 : Tree := (.leaf [o17x6232,o17x5234])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0131 : Tree := (.leaf [o17x6174,o17x5272])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0132 : Tree := (.leaf [o17x5272,o17x5509,o17x6218,o17x6161])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0133 : Tree := (.split [o17x6166, o17x6130, o17x6322,
   o17x6101, o17x6290, o17x5436, o17x6405, o17x6295, o17x5310, o17x5281] q17x11f5_part_0129
    q17x11f5_part_0130 q17x11f5_part_0131 q17x11f5_part_0132)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0134 : Tree := (.leaf [o17x6130, o17x5270,
   o17x5436, o17x5303, o17x5281])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0135 : Tree := (.leaf [o17x5270,o17x5436,o17x5303,o17x6252])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0136 : Tree := (.leaf [o17x6130,o17x5270,o17x5436,o17x5281])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0137 : Tree := (.leaf [o17x6130,o17x5270,o17x5303,o17x5281])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0138 : Tree := (.split [o17x5234, o17x6322, o17x6101,
    o17x5509, o17x6136, o17x6295] q17x11f5_part_0134 q17x11f5_part_0135 q17x11f5_part_0136
    q17x11f5_part_0137)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0139 : Tree := (.leaf [o17x6174, o17x6322, o17x6101,
    o17x6290])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0140 : Tree := (.leaf
    [o17x6322,o17x6101,o17x5509,o17x6290,o17x6136,o17x6295])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0141 : Tree := (.leaf [o17x6101,o17x5240,o17x5273,o17x6290])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0142 : Tree := (.leaf [o17x6322,o17x6101,o17x5273,o17x6136])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0143 : Tree := (.split [o17x6166, o17x6130, o17x5270,
    o17x5272, o17x5436, o17x5288, o17x5332, o17x6306,
   o17x5281] q17x11f5_part_0139 q17x11f5_part_0140 q17x11f5_part_0141 q17x11f5_part_0142)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0144 : Tree := (.leaf [o17x5436, o17x5288])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0145 : Tree := (.leaf [o17x5216])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0146 : Tree := (.leaf [o17x5288])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0147 : Tree := (.leaf [o17x5216])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0148 : Tree := (.split [o17x5234, o17x6130, o17x6101,
    o17x5270, o17x5240, o17x5509, o17x6295, o17x5281] q17x11f5_part_0144 q17x11f5_part_0145
    q17x11f5_part_0146 q17x11f5_part_0147)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0149 : Tree := (.split [o17x5264, o17x6168, o17x5263,
    o17x6109, o17x5250, o17x6294, o17x6190, o17x5232,
   o17x5238, o17x5299, o17x6176, o17x6167, o17x6156, o17x6210, o17x6205, o17x5262, o17x6230,
   o17x5217, o17x5483, o17x6148, o17x6356, o17x6172, o17x5302, o17x5311, o17x6213, o17x6160,
   o17x6139, o17x5277, o17x5338, o17x5279, o17x6189] q17x11f5_part_0133 q17x11f5_part_0138
    q17x11f5_part_0143 q17x11f5_part_0148)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0150 : Tree := (.leaf [o17x6413])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0151 : Tree := (.leaf [o17x6200,o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0152 : Tree := (.leaf [o17x5240])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0153 : Tree := (.leaf [o17x6200,o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0154 : Tree := (.split [o17x5263, o17x5299, o17x5270,
   o17x5311, o17x5309, o17x6106, o17x6139] q17x11f5_part_0150 q17x11f5_part_0151 q17x11f5_part_0152
    q17x11f5_part_0153)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0156 : Tree := (.leaf [o17x5194])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0158 : Tree := (.leaf [o17x5194])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0159 : Tree := (.split
    [o17x6200,o17x5306,o17x6098,o17x6206,o17x6188] q17x11f5_part_0155 q17x11f5_part_0156
    q17x11f5_part_0157 q17x11f5_part_0158)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0160 : Tree := (.leaf [o17x6109, o17x5311])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0161 : Tree := (.leaf [o17x6200,o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0162 : Tree := (.leaf [o17x6109,o17x5311])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0163 : Tree := (.leaf [o17x6200,o17x6109,o17x6204])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0164 : Tree := (.split [o17x5263, o17x5299, o17x5270,
    o17x5240, o17x5217, o17x6117, o17x5309, o17x6139] q17x11f5_part_0160 q17x11f5_part_0161
    q17x11f5_part_0162 q17x11f5_part_0163)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0166 : Tree := (.leaf [o17x5194])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0168 : Tree := (.leaf [o17x5194])
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0169 : Tree := (.split [o17x6200,o17x5263,o17x5299,o17x5306]
    q17x11f5_part_0165 q17x11f5_part_0166 q17x11f5_part_0167 q17x11f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0170 : Tree := (.split [o17x5264, o17x6168, o17x5234,
    o17x5232, o17x5238, o17x6112, o17x6176, o17x5216,
   o17x5268, o17x5300, o17x6167, o17x6322, o17x6181, o17x6156, o17x6210, o17x6205, o17x5262,
   o17x6101, o17x6230, o17x5241, o17x6114, o17x5483, o17x5509, o17x5258, o17x6158, o17x6148,
   o17x5419, o17x6356, o17x5251, o17x5302, o17x6136, o17x5396, o17x6218, o17x6295, o17x5303,
   o17x5417, o17x6252, o17x5277, o17x6189, o17x5256] q17x11f5_part_0154 q17x11f5_part_0159
    q17x11f5_part_0164 q17x11f5_part_0169)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0171 : Tree := (.split [o17x5295, o17x6349, o17x5249,
    o17x6145, o17x6202, o17x5298, o17x6198, o17x6215,
   o17x6199, o17x5334, o17x5242, o17x6292, o17x6169, o17x6361, o17x6348, o17x5394, o17x5480,
   o17x6407, o17x5441, o17x5438, o17x6251, o17x6360, o17x6353, o17x6208, o17x5391, o17x6354,
   o17x5506, o17x6209, o17x5304, o17x6357, o17x5504, o17x5305, o17x5484, o17x5508, o17x6342]
    q17x11f5_part_0107 q17x11f5_part_0128 q17x11f5_part_0149 q17x11f5_part_0170)
/-- Generated certificate helper. -/
noncomputable def q17x11f5_part_0172 : Tree := (.split [] q17x11f5_part_0028
    q17x11f5_part_0029 q17x11f5_part_0086 q17x11f5_part_0171)

/-- Generated certificate tree. -/
noncomputable def q17x11f5 : Tree := q17x11f5_part_0172
theorem okq17x11f5 : (covered 17 dirs17 (5, 3, 3) (0, 0, -1) (1, 1, 0) q17x11f5 |||
  (sunMask% [
      "4z251/2z319/808z22/208z71/404z89/6z24/2z415/4z75/1z231/101008z30/3020020404z28",
      "/80100402z25/4040000000001z11/808z24/8z32/200004z12/2z26/8z219/8z13/8z326/8z11",
      "/20000041004z13/10000020401z12/12z52/4000008z150/1z48/8z23/24z13/2z21/19200012",
      "409000001z61/4z14/4z67/4z26/200400008000000090012004z92/208z15/2202z57/9001z88",
      "/2z274/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
