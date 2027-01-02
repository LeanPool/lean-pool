/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x5 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x5f1` for the tripleq29x5face1 case. -/
noncomputable def q29x5f1Part0000 : Tree := (.leaf [o29x6349])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0002 : Tree := (.leaf [o29x6349])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0003 : Tree := (.leaf [o29x6350])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0004 : Tree := (.split [o29x6347, o29x4275, o29x6348,
    o29x4451] q29x5f1Part0000 q29x5f1Part0001 q29x5f1Part0002 q29x5f1Part0003)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0009 : Tree := (.split [o29x6347,o29x4275,o29x6348,o29x4451]
    q29x5f1Part0005 q29x5f1Part0006 q29x5f1Part0007 q29x5f1Part0008)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0010 : Tree := (.leaf [o29x6348])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0011 : Tree := (.leaf [o29x4275,o29x6348])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0013 : Tree := (.leaf [o29x4275,o29x6348])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0014 : Tree := (.split
    [o29x6347,o29x4018,o29x4451,o29x6351,o29x6349] q29x5f1Part0010 q29x5f1Part0011
    q29x5f1Part0012 q29x5f1Part0013)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0015 : Tree := (.leaf [o29x4451])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0016 : Tree := (.leaf [o29x6347,o29x4451])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0017 : Tree := (.leaf [o29x6347,o29x4451])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0019 : Tree := (.split
    [o29x6352,o29x4275,o29x6348,o29x4410,o29x6350] q29x5f1Part0015 q29x5f1Part0016
    q29x5f1Part0017 q29x5f1Part0018)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0020 : Tree := (.split [o29x6332, o29x4199, o29x4138,
    o29x6333, o29x4201, o29x6334, o29x4402, o29x6335, o29x4140, o29x6336, o29x6337, o29x4362,
    o29x6338, o29x4450, o29x6339, o29x4602, o29x6340, o29x4207, o29x6341, o29x4605, o29x6342,
    o29x4368, o29x6343, o29x4526, o29x4382, o29x6344, o29x4520, o29x6345, o29x6346, o29x4564]
    q29x5f1Part0004 q29x5f1Part0009 q29x5f1Part0014 q29x5f1Part0019)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0021 : Tree := (.leaf [o29x6348, o29x4451, o29x6369,
    o29x4398])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0023 : Tree := (.leaf [o29x4451,o29x6369,o29x4398])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0024 : Tree := (.leaf [o29x6348,o29x6369,o29x4398])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0025 : Tree := (.split [o29x6332, o29x4199, o29x4052,
   o29x6337, o29x4362, o29x4768, o29x6368] q29x5f1Part0021 q29x5f1Part0022 q29x5f1Part0023
    q29x5f1Part0024)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0026 : Tree := (.leaf [o29x4768, o29x6368, o29x6371,
   o29x4287])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0027 : Tree := (.leaf
    [o29x4141,o29x6372,o29x6373,o29x6374,o29x4669,o29x4151,o29x4192])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0028 : Tree := (.leaf
    [o29x6373,o29x4768,o29x6368,o29x6371,o29x4194,o29x6375])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0029 : Tree := (.leaf
    [o29x4768,o29x6374,o29x4669,o29x4194,o29x4287,o29x6375])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0030 : Tree := (.split [o29x6332, o29x4199, o29x4555,
    o29x6370, o29x4152] q29x5f1Part0026 q29x5f1Part0027 q29x5f1Part0028 q29x5f1Part0029)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0031 : Tree := (.leaf [o29x4199, o29x6337, o29x6373,
    o29x4451, o29x6369])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0032 : Tree := (.leaf [o29x6378,o29x6373,o29x4451,o29x4194])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0033 : Tree := (.leaf [o29x6337,o29x6338,o29x6373,o29x4451])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0034 : Tree := (.leaf [o29x4199])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0035 : Tree := (.split [o29x6332, o29x4052, o29x6376,
    o29x4768, o29x4430, o29x4574, o29x6377, o29x6371] q29x5f1Part0031 q29x5f1Part0032
    q29x5f1Part0033 q29x5f1Part0034)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0036 : Tree := (.leaf [o29x6332, o29x4362, o29x6348,
    o29x4669, o29x4398])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0037 : Tree := (.leaf [o29x4555,o29x6348,o29x4669,o29x6375])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0038 : Tree := (.leaf [o29x6332])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0039 : Tree := (.leaf [o29x4362,o29x4602,o29x6348,o29x4669])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0040 : Tree := (.split [o29x4199, o29x6379, o29x4686,
    o29x6380, o29x6368, o29x6381, o29x4609, o29x4287] q29x5f1Part0036 q29x5f1Part0037
    q29x5f1Part0038 q29x5f1Part0039)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0041 : Tree := (.split [o29x6347, o29x4275, o29x4138,
    o29x6333, o29x4201, o29x6334, o29x4203, o29x4140,
   o29x6353, o29x6336, o29x6339, o29x4331, o29x6354, o29x4207, o29x6355, o29x6356, o29x6342,
   o29x4368, o29x6343, o29x4526, o29x6357, o29x4154, o29x4813, o29x6358, o29x4926, o29x6359,
   o29x4551, o29x6360, o29x6361, o29x4849, o29x6362, o29x4520, o29x4934, o29x6363, o29x4703,
   o29x4659, o29x6364, o29x6365, o29x6366, o29x6367] q29x5f1Part0025 q29x5f1Part0030
    q29x5f1Part0035 q29x5f1Part0040)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0042 : Tree := (.leaf [o29x6333, o29x4207])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0043 : Tree := (.leaf [o29x6333,o29x4207,o29x4934])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0044 : Tree := (.leaf [o29x4207,o29x4934])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0045 : Tree := (.leaf [o29x6333,o29x4207,o29x4934])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0046 : Tree := (.split [o29x4018,
   o29x6341, o29x4527, o29x4936, o29x6351, o29x6349, o29x6346, o29x6387, o29x4533] q29x5f1Part0042
    q29x5f1Part0043 q29x5f1Part0044 q29x5f1Part0045)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0047 : Tree := (.leaf [o29x6343, o29x6389])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0048 : Tree := (.leaf [o29x4275,o29x4142])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0049 : Tree := (.leaf [o29x4004,o29x3938,o29x6389])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0050 : Tree := (.leaf [o29x4275,o29x6343])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0051 : Tree := (.split [o29x6333, o29x4207, o29x4686,
    o29x6373, o29x4934, o29x6346, o29x6388, o29x6371] q29x5f1Part0047 q29x5f1Part0048
    q29x5f1Part0049 q29x5f1Part0050)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0052 : Tree := (.leaf [o29x6346, o29x4533])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0053 : Tree := (.leaf [o29x6390,o29x4686])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0054 : Tree := (.leaf [o29x6390])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0055 : Tree := (.leaf
    [o29x6333,o29x4207,o29x4686,o29x6346,o29x4533])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0056 : Tree := (.split [o29x6335, o29x4004, o29x6341,
    o29x4527, o29x4936, o29x6373, o29x6351, o29x6349,
   o29x4934, o29x6389, o29x6388, o29x6387] q29x5f1Part0052 q29x5f1Part0053 q29x5f1Part0054
    q29x5f1Part0055)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0058 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0059 : Tree := (.leaf [o29x6349])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0060 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0061 : Tree := (.split
    [o29x4275,o29x6333,o29x6335,o29x6343,o29x4398] q29x5f1Part0057 q29x5f1Part0058
    q29x5f1Part0059 q29x5f1Part0060)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0062 : Tree := (.split [o29x6332, o29x4199, o29x6347,
    o29x4138, o29x4201, o29x6334, o29x4052, o29x6336,
   o29x3980, o29x6338, o29x4450, o29x6339, o29x6354, o29x6340, o29x6382, o29x6355, o29x6342,
   o29x4368, o29x4150, o29x4768, o29x4430, o29x6383, o29x4451, o29x6368, o29x4760, o29x4526,
   o29x4574, o29x4520, o29x6384, o29x6385, o29x6386, o29x6369, o29x4556] q29x5f1Part0046
    q29x5f1Part0051 q29x5f1Part0056 q29x5f1Part0061)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0063 : Tree := (.leaf [o29x4138, o29x6339])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0064 : Tree := (.leaf [o29x4138,o29x6339,o29x6364])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0065 : Tree := (.leaf [o29x4138,o29x6339,o29x6364])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0066 : Tree := (.leaf [o29x6339,o29x6364])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0067 : Tree := (.split [o29x6352,
   o29x4605, o29x6394, o29x6395, o29x4410, o29x6350, o29x4520, o29x6396, o29x6397] q29x5f1Part0063
    q29x5f1Part0064 q29x5f1Part0065 q29x5f1Part0066)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0068 : Tree := (.leaf [o29x4526, o29x6398])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0069 : Tree := (.leaf [o29x6347,o29x6399])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0070 : Tree := (.leaf [o29x6347,o29x4526])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0071 : Tree := (.leaf [o29x6400,o29x6401,o29x6398])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0072 : Tree := (.split [o29x4138, o29x6339, o29x6376,
    o29x4669, o29x4520, o29x4459, o29x6364, o29x4287] q29x5f1Part0068 q29x5f1Part0069
    q29x5f1Part0070 q29x5f1Part0071)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0076 : Tree := (.leaf [o29x6350])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0077 : Tree := (.split
    [o29x6347,o29x4138,o29x4402,o29x4526,o29x6369] q29x5f1Part0073 q29x5f1Part0074
    q29x5f1Part0075 q29x5f1Part0076)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0078 : Tree := (.leaf [o29x4520, o29x6397])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0079 : Tree := (.leaf [o29x4143,o29x6376])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0080 : Tree := (.leaf
    [o29x4138,o29x6339,o29x6376,o29x4520,o29x6397])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0081 : Tree := (.leaf [o29x4143])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0082 : Tree := (.split [o29x4402, o29x6400, o29x4605,
    o29x6394, o29x6395, o29x4410, o29x4669, o29x6350,
   o29x6396, o29x6398, o29x4459, o29x6364] q29x5f1Part0078 q29x5f1Part0079 q29x5f1Part0080
    q29x5f1Part0081)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0083 : Tree := (.split [o29x6332, o29x4199, o29x4275,
    o29x6333, o29x4201, o29x6334, o29x6379, o29x4140,
   o29x6391, o29x4450, o29x4205, o29x4331, o29x4602, o29x6340, o29x4207, o29x6356, o29x6342,
   o29x4324, o29x4368, o29x6348, o29x4768, o29x6392, o29x6343, o29x6380, o29x6368, o29x4282,
   o29x6381, o29x6362, o29x4815, o29x6346, o29x4857, o29x6393, o29x4398] q29x5f1Part0067
    q29x5f1Part0072 q29x5f1Part0077 q29x5f1Part0082)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0084 : Tree := (.split [o29x6297, o29x4327, o29x6298,
    o29x4085, o29x6299, o29x4087, o29x4343,
    o29x6300, o29x4759, o29x6301, o29x4088, o29x6302, o29x4090, o29x4091, o29x4092, o29x6303,
    o29x4094, o29x6304, o29x6305, o29x6306, o29x6307, o29x4096, o29x4098, o29x6308, o29x4100,
    o29x6309, o29x6310, o29x4101, o29x4371, o29x4215, o29x6311, o29x6312, o29x6313, o29x6314,
    o29x4302, o29x4102, o29x6315, o29x4107, o29x6316, o29x4927, o29x4109, o29x4110, o29x4111,
    o29x6317, o29x4169, o29x6318, o29x6319, o29x4116, o29x4118, o29x6320, o29x6321, o29x6322,
    o29x6323, o29x6324, o29x6325, o29x6326, o29x6327, o29x4120, o29x6328, o29x6329, o29x4122,
    o29x4123, o29x4535, o29x6330, o29x6331, o29x4129] q29x5f1Part0020 q29x5f1Part0041
    q29x5f1Part0062 q29x5f1Part0083)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0085 : Tree := (.leaf [o29x4343,
   o29x6300, o29x4555, o29x6427, o29x4613, o29x6378, o29x6307, o29x4100])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0086 : Tree := (.leaf
    [o29x6254,o29x3853,o29x6428,o29x6427,o29x4613,o29x4694,o29x4241,o29x6429])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0087 : Tree := (.leaf
    [o29x3853,o29x4555,o29x6427,o29x4613,o29x6307,o29x4100,o29x4241])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0088 : Tree := (.leaf
    [o29x6254,o29x6427,o29x4613,o29x4694,o29x6307,o29x4100,o29x6429])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0089 : Tree := (.split [o29x4090,
   o29x6304, o29x4270, o29x6426, o29x6373, o29x6311, o29x4669, o29x4302] q29x5f1Part0085
    q29x5f1Part0086 q29x5f1Part0087 q29x5f1Part0088)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0090 : Tree := (.leaf [o29x6430,o29x6427])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0091 : Tree := (.leaf [o29x6307, o29x4674])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0092 : Tree := (.leaf [o29x4230])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0093 : Tree := (.leaf [o29x4230])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0094 : Tree := (.leaf [o29x3852,o29x6432,o29x4694,o29x6429])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0095 : Tree := (.split [o29x6254, o29x3853, o29x6428,
    o29x4090, o29x6427, o29x4006, o29x4613, o29x6431,
   o29x4270, o29x6373, o29x6311, o29x4241, o29x4901, o29x6371] q29x5f1Part0091 q29x5f1Part0092
    q29x5f1Part0093 q29x5f1Part0094)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0096 : Tree := (.leaf [o29x4100, o29x6435])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0097 : Tree := (.leaf [o29x6430])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0098 : Tree := (.leaf [o29x3852,o29x6432,o29x6428,o29x4241])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0099 : Tree := (.leaf [o29x6430])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0100 : Tree := (.split [o29x6254, o29x3853, o29x6427,
    o29x4613, o29x4694, o29x6304, o29x6433, o29x4844,
   o29x6426, o29x4669, o29x4302, o29x6434, o29x6429, o29x4287] q29x5f1Part0096 q29x5f1Part0097
    q29x5f1Part0098 q29x5f1Part0099)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0101 : Tree := (.split [o29x6332,
   o29x4199, o29x6347, o29x4275, o29x4201, o29x6334, o29x4203, o29x6353, o29x4205, o29x6339,
   o29x4331, o29x6382, o29x4207, o29x6355, o29x6421, o29x6422, o29x6423, o29x4214, o29x4215,
   o29x6314, o29x4223, o29x4934, o29x6424, o29x6364, o29x4229, o29x6425] q29x5f1Part0089
    q29x5f1Part0090 q29x5f1Part0095 q29x5f1Part0100)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0102 : Tree := (.leaf [o29x6347, o29x4275])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0103 : Tree := (.leaf [o29x3947,o29x6347])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0104 : Tree := (.leaf [o29x3947,o29x6347])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0105 : Tree := (.leaf [o29x6347,o29x4275])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0106 : Tree := (.split [o29x6332, o29x4199, o29x4201,
    o29x6334] q29x5f1Part0102 q29x5f1Part0103 q29x5f1Part0104 q29x5f1Part0105)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0107 : Tree := (.leaf [o29x6428, o29x4694,
   o29x6450, o29x4280])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0108 : Tree := (.leaf [o29x6235,o29x3769,o29x6450,o29x4280])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0109 : Tree := (.leaf [o29x6451,o29x3938,o29x3769,o29x6452])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0110 : Tree := (.leaf [o29x4289,o29x6235,o29x6401,o29x4678])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0111 : Tree := (.split [o29x3947, o29x6448, o29x6257,
    o29x3836, o29x4545, o29x6449] q29x5f1Part0107 q29x5f1Part0108 q29x5f1Part0109
    q29x5f1Part0110)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0112 : Tree := (.leaf [o29x6332, o29x4201,
   o29x6334])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0113 : Tree := (.leaf [o29x3769,o29x6452])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0114 : Tree := (.leaf [o29x6332,o29x4201,o29x4241])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0115 : Tree := (.leaf [o29x6332,o29x4201,o29x6334])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0116 : Tree := (.split [o29x3947, o29x6347, o29x6428,
    o29x4006, o29x3836, o29x4545] q29x5f1Part0112 q29x5f1Part0113 q29x5f1Part0114
    q29x5f1Part0115)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0117 : Tree := (.leaf [o29x4199, o29x4201,
   o29x6334])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0118 : Tree := (.leaf [o29x6235,o29x4678])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0119 : Tree := (.leaf [o29x4199,o29x4201,o29x6334])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0120 : Tree := (.leaf [o29x4199,o29x6334,o29x6429])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0121 : Tree := (.split [o29x6448, o29x4275, o29x4694,
    o29x6433, o29x6257, o29x6453] q29x5f1Part0117 q29x5f1Part0118 q29x5f1Part0119
    q29x5f1Part0120)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0122 : Tree := (.split [o29x6430, o29x6436, o29x4033,
    o29x3852, o29x4039, o29x6254, o29x3853, o29x4205,
   o29x6437, o29x6236, o29x6382, o29x4277, o29x3770, o29x6438, o29x4656, o29x4342, o29x4038,
   o29x3846, o29x6439, o29x6440, o29x6441, o29x4240, o29x6434, o29x4224, o29x6442, o29x6443,
   o29x6444, o29x4237, o29x6445, o29x6446, o29x4901, o29x4661, o29x4663, o29x3904, o29x6447]
    q29x5f1Part0106 q29x5f1Part0111 q29x5f1Part0116 q29x5f1Part0121)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0123 : Tree := (.leaf [o29x4275, o29x4640, o29x6366])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0124 : Tree := (.leaf [o29x4199,o29x3947])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0125 : Tree := (.leaf [o29x3947,o29x6438,o29x4640,o29x6456])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0126 : Tree := (.leaf [o29x4199,o29x3947])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0127 : Tree := (.split [o29x6373, o29x6314, o29x6455]
    q29x5f1Part0123 q29x5f1Part0124 q29x5f1Part0125 q29x5f1Part0126)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0128 : Tree := (.leaf [o29x4199])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0132 : Tree := (.split [o29x3947,o29x6436,o29x6236,o29x6440]
    q29x5f1Part0128 q29x5f1Part0129 q29x5f1Part0130 q29x5f1Part0131)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0134 : Tree := (.leaf [o29x6236])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0136 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0137 : Tree := (.split
    [o29x3947,o29x6244,o29x6438,o29x6440,o29x4640,o29x6456] q29x5f1Part0133 q29x5f1Part0134
    q29x5f1Part0135 q29x5f1Part0136)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0138 : Tree := (.leaf [o29x4199,o29x4613,o29x6445,o29x6446])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0139 : Tree := (.split [o29x4230, o29x6332, o29x6347,
    o29x4033, o29x4201, o29x6334, o29x4039, o29x6254,
   o29x3853, o29x6428, o29x6427, o29x6339, o29x4006, o29x6382, o29x4270, o29x6423, o29x4214,
   o29x6450, o29x6454, o29x4656, o29x4281, o29x6439, o29x4240, o29x4241, o29x6447] q29x5f1Part0127
    q29x5f1Part0132 q29x5f1Part0137 q29x5f1Part0138)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0140 : Tree := (.leaf [o29x6347, o29x6457, o29x6363])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0141 : Tree := (.leaf [o29x6332,o29x6448])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0142 : Tree := (.leaf [o29x6332,o29x6347])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0143 : Tree := (.leaf [o29x6448,o29x4656,o29x6457,o29x6453])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0144 : Tree := (.split [o29x4215, o29x4669, o29x4318]
    q29x5f1Part0140 q29x5f1Part0141 q29x5f1Part0142 q29x5f1Part0143)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0145 : Tree := (.leaf [o29x6332])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0149 : Tree := (.split [o29x6448,o29x4033,o29x3770,o29x3846]
    q29x5f1Part0145 q29x5f1Part0146 q29x5f1Part0147 q29x5f1Part0148)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0150 : Tree := (.leaf [o29x6332,o29x6427,o29x4240,o29x4224])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0151 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0152 : Tree := (.leaf [o29x3770])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0153 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0154 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0155 : Tree := (.split
    [o29x6448,o29x3816,o29x4656,o29x3846,o29x6457,o29x6453] q29x5f1Part0151 q29x5f1Part0152
    q29x5f1Part0153 q29x5f1Part0154)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0156 : Tree := (.split [o29x6430, o29x4199, o29x4275,
    o29x6436, o29x4201, o29x6334, o29x3852, o29x6254,
   o29x3853, o29x4205, o29x4613, o29x4694, o29x4207, o29x6433, o29x6421, o29x6422, o29x6426,
   o29x6438, o29x6454, o29x6314, o29x4281, o29x4342, o29x4237, o29x6445, o29x6429] q29x5f1Part0144
    q29x5f1Part0149 q29x5f1Part0150 q29x5f1Part0155)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0157 : Tree := (.split [o29x4138, o29x6333, o29x4140,
    o29x4141, o29x6336, o29x4142, o29x6372, o29x6399,
   o29x4143, o29x6402, o29x6390, o29x4149, o29x6403, o29x4098, o29x4150, o29x6310, o29x6370,
   o29x6374, o29x6312, o29x4151, o29x4152, o29x4102, o29x4153, o29x6404, o29x4157, o29x4160,
   o29x4161, o29x6405, o29x6406, o29x6407, o29x6408, o29x4162, o29x4167, o29x4168, o29x4169,
   o29x6409, o29x6410, o29x6411, o29x6412, o29x4117, o29x6413, o29x6414, o29x6415, o29x4172,
   o29x6323, o29x4176, o29x6416, o29x4179, o29x4180, o29x4184, o29x4185, o29x4187, o29x6417,
   o29x4188, o29x4192, o29x4195, o29x6418, o29x6419, o29x4196, o29x6420] q29x5f1Part0101
    q29x5f1Part0122 q29x5f1Part0139 q29x5f1Part0156)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0158 : Tree := (.leaf [o29x4199, o29x4018, o29x6484,
    o29x6341])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0159 : Tree := (.leaf [o29x4142,o29x6484,o29x4213,o29x4929])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0160 : Tree := (.leaf [o29x4142,o29x6484,o29x4407,o29x4686])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0161 : Tree := (.leaf
    [o29x4199,o29x4142,o29x6484,o29x4686,o29x4101])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0162 : Tree := (.split [o29x4327, o29x3978, o29x6335,
    o29x4343, o29x3980, o29x4004,
   o29x6338, o29x4450, o29x4091, o29x6340, o29x6304, o29x4371, o29x6313, o29x6314, o29x6351,
   o29x4574, o29x6482, o29x6483, o29x4772, o29x4554, o29x4564, o29x6388, o29x6369, o29x4556]
    q29x5f1Part0158 q29x5f1Part0159 q29x5f1Part0160 q29x5f1Part0161)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0163 : Tree := (.leaf [o29x4327, o29x6335, o29x4428,
    o29x3980, o29x4088, o29x6340, o29x4371,
   o29x6313, o29x4574, o29x6483, o29x4772, o29x4554, o29x6425, o29x4556])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0164 : Tree := (.leaf
    [o29x6249,o29x4428,o29x6427,o29x4899,o29x3940,o29x6406,o29x4885,o29x4674,o29x6425])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0165 : Tree := (.leaf [o29x3950, o29x6249, o29x6335,
    o29x4428, o29x3980, o29x6427, o29x6340, o29x4899,
   o29x4371, o29x3940, o29x6408, o29x4574, o29x6425])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0166 : Tree := (.leaf [o29x4327, o29x4343, o29x3980,
    o29x4207, o29x4371, o29x6368, o29x4574, o29x4772,
   o29x6487, o29x4659, o29x4674])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0167 : Tree := (.split [o29x4140, o29x4142, o29x6300,
    o29x4091, o29x6304, o29x6484, o29x4213, o29x4686,
   o29x4504, o29x6314, o29x6485, o29x4506, o29x6486, o29x6482, o29x6411, o29x4929, o29x4640,
   o29x4193] q29x5f1Part0163 q29x5f1Part0164 q29x5f1Part0165 q29x5f1Part0166)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0168 : Tree := (.leaf [o29x3950, o29x6249, o29x3978,
    o29x6338, o29x6313, o29x4129])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0169 : Tree := (.leaf [o29x3950,o29x6249,o29x6408])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0170 : Tree := (.leaf [o29x3977,o29x3950])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0171 : Tree := (.leaf
    [o29x3950,o29x6249,o29x3978,o29x6304,o29x6313,o29x4129])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0172 : Tree := (.split [o29x4327, o29x6335, o29x4142,
    o29x4428, o29x3980, o29x6340, o29x6484, o29x4213,
   o29x4407, o29x4686, o29x4371, o29x4504, o29x6485, o29x4506, o29x4574, o29x6486, o29x6482,
   o29x6483, o29x4772, o29x4554, o29x6411, o29x4357, o29x6345, o29x4563, o29x4640, o29x4193,
   o29x4556] q29x5f1Part0168 q29x5f1Part0169 q29x5f1Part0170 q29x5f1Part0171)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0173 : Tree := (.leaf [o29x4085, o29x4004, o29x4207,
    o29x6488, o29x4101])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0174 : Tree := (.leaf [o29x6333,o29x4207,o29x4506,o29x4432])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0175 : Tree := (.leaf
    [o29x6335,o29x4428,o29x4004,o29x6338,o29x4213,o29x6485,o29x4506,o29x6483,o29x4929])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0176 : Tree := (.leaf
    [o29x6333,o29x4085,o29x6338,o29x4207,o29x4101,o29x6369])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0177 : Tree := (.split [o29x4327, o29x4142, o29x4343,
    o29x3980, o29x4088, o29x4091, o29x6340, o29x6304,
   o29x6484, o29x4686, o29x4371, o29x6313, o29x6314, o29x6368, o29x4107, o29x4574, o29x4772,
   o29x4554, o29x4674] q29x5f1Part0173 q29x5f1Part0174 q29x5f1Part0175 q29x5f1Part0176)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0178 : Tree := (.split [o29x6297, o29x4138, o29x6451,
    o29x4203,
   o29x6336, o29x6299, o29x4087, o29x6471, o29x4090, o29x3938, o29x6303, o29x6305, o29x6355,
   o29x6431, o29x6307, o29x6472, o29x6309, o29x4527, o29x4150, o29x4936, o29x4465, o29x4437,
   o29x4451, o29x4526, o29x4505, o29x4867, o29x6473, o29x6474, o29x6359, o29x6475, o29x4488,
   o29x4927, o29x4109, o29x6476, o29x4520, o29x4116, o29x6477, o29x6478, o29x6479, o29x6325,
   o29x6384, o29x6389, o29x6385, o29x6447, o29x6455, o29x6480, o29x6386, o29x4535, o29x6330,
   o29x4049, o29x6481] q29x5f1Part0162 q29x5f1Part0167 q29x5f1Part0172 q29x5f1Part0177)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0179 : Tree := (.leaf [o29x6297, o29x6251, o29x6249,
    o29x6300, o29x6471, o29x6303, o29x6487,
   o29x6479, o29x6480])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0180 : Tree := (.leaf
    [o29x4230,o29x4033,o29x6249,o29x4039,o29x4240])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0181 : Tree := (.leaf [o29x4230,o29x6249,o29x4899,o29x6480])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0182 : Tree := (.leaf
    [o29x6251,o29x6333,o29x4033,o29x6399,o29x6471,o29x6488,o29x6497,o29x6487])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0183 : Tree := (.split [o29x4273, o29x6336, o29x6299,
    o29x4087, o29x6307, o29x4366, o29x6314, o29x6485, o29x4012,
   o29x6408, o29x6359, o29x6482, o29x6495, o29x6476, o29x4921, o29x6366, o29x4535, o29x6330,
   o29x6496] q29x5f1Part0179 q29x5f1Part0180 q29x5f1Part0181 q29x5f1Part0182)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0184 : Tree := (.leaf [o29x6333, o29x4087, o29x4366,
    o29x4921, o29x6366])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0185 : Tree := (.leaf [o29x3947,o29x6333,o29x4087,o29x4895])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0186 : Tree := (.leaf
    [o29x4087,o29x4366,o29x4921,o29x4895,o29x4229])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0187 : Tree := (.leaf [o29x6333,o29x4553,o29x6488])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0188 : Tree := (.split [o29x4230, o29x4033, o29x6249,
    o29x4273, o29x4039, o29x6399, o29x4240, o29x4641,
   o29x4195] q29x5f1Part0184 q29x5f1Part0185 q29x5f1Part0186 q29x5f1Part0187)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0189 : Tree := (.leaf [o29x6299])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0190 : Tree := (.leaf [o29x6498])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0191 : Tree := (.leaf [o29x6498])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0192 : Tree := (.leaf [o29x6299])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0193 : Tree := (.split [o29x4230, o29x4033, o29x6249,
    o29x4273, o29x4039, o29x4087, o29x4366, o29x4240,
   o29x4921, o29x6477, o29x4895, o29x4229] q29x5f1Part0189 q29x5f1Part0190 q29x5f1Part0191
    q29x5f1Part0192)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0194 : Tree := (.leaf [o29x4921, o29x6487])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0195 : Tree := (.leaf [o29x4240])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0196 : Tree := (.leaf [o29x4240])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0197 : Tree := (.leaf [o29x4275])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0198 : Tree := (.split [o29x4230, o29x6333, o29x4033,
    o29x4039, o29x4203, o29x6399, o29x6299, o29x4553,
   o29x4366, o29x6488, o29x6314, o29x6499, o29x6366, o29x4535] q29x5f1Part0194 q29x5f1Part0195
    q29x5f1Part0196 q29x5f1Part0197)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0199 : Tree := (.split [o29x4138, o29x6451, o29x4140,
    o29x4141, o29x4142, o29x6372, o29x6427, o29x3938,
   o29x6402, o29x4006, o29x6305, o29x6355, o29x4685, o29x6489, o29x6472, o29x4527, o29x6423,
   o29x6490, o29x4465, o29x6392, o29x4451, o29x4152, o29x4102, o29x4526, o29x4581, o29x4635,
   o29x6439, o29x4867, o29x3940, o29x4157, o29x4221, o29x6406, o29x4455, o29x6491, o29x4169,
   o29x6478, o29x6411, o29x6320, o29x6492, o29x4901, o29x4176, o29x4238, o29x6493, o29x4640,
   o29x6447, o29x6455, o29x6386, o29x4192, o29x4193, o29x6494, o29x6419, o29x4586] q29x5f1Part0183
    q29x5f1Part0188 q29x5f1Part0193 q29x5f1Part0198)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0200 : Tree := (.leaf [o29x3980,
   o29x4371, o29x4574])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0201 : Tree := (.leaf [o29x4885])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0202 : Tree := (.leaf [o29x3980,o29x4371,o29x4574])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0203 : Tree := (.leaf [o29x3980,o29x4371,o29x4574])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0204 : Tree := (.split [o29x3977,
   o29x6297, o29x4138, o29x3950, o29x3918, o29x6299, o29x4428, o29x4116] q29x5f1Part0200
    q29x5f1Part0201 q29x5f1Part0202 q29x5f1Part0203)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0205 : Tree := (.leaf [o29x3977, o29x6297, o29x4138,
    o29x3950,
   o29x6299])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0206 : Tree := (.leaf [o29x4230,o29x3977,o29x4033])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0207 : Tree := (.leaf [o29x4230,o29x3977,o29x3950])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0208 : Tree := (.leaf
    [o29x4230,o29x3977,o29x4138,o29x4240,o29x4169])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0209 : Tree := (.split [o29x4428, o29x6427, o29x6305,
    o29x6355, o29x4685, o29x4655, o29x3985, o29x6490,
   o29x4537, o29x4526, o29x3940, o29x4221, o29x6406, o29x3963, o29x4885, o29x4519, o29x6491,
   o29x4641, o29x4895, o29x6504, o29x6505] q29x5f1Part0205 q29x5f1Part0206 q29x5f1Part0207
    q29x5f1Part0208)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0210 : Tree := (.leaf [o29x4909])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0211 : Tree := (.leaf [o29x4909])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0212 : Tree := (.leaf [o29x3998,o29x4909])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0213 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0214 : Tree := (.split [o29x3977, o29x6297, o29x4138,
    o29x3950, o29x3918, o29x4428, o29x4885, o29x4116] q29x5f1Part0210 q29x5f1Part0211
    q29x5f1Part0212 q29x5f1Part0213)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0215 : Tree := (.leaf [o29x3950, o29x6335, o29x4537,
    o29x6314])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0216 : Tree := (.leaf
    [o29x6402,o29x4685,o29x4537,o29x6314,o29x3963,o29x4169,o29x4895,o29x4192])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0217 : Tree := (.leaf [o29x3977,o29x3950])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0218 : Tree := (.leaf [o29x6300,o29x6402,o29x6314])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0219 : Tree := (.split [o29x6297, o29x4138, o29x6336,
    o29x6299, o29x4428, o29x6427, o29x6303, o29x6305,
   o29x6355, o29x4526, o29x3940, o29x6406, o29x6359, o29x6475, o29x4885, o29x6491, o29x6479]
    q29x5f1Part0215 q29x5f1Part0216 q29x5f1Part0217 q29x5f1Part0218)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0220 : Tree := (.split [o29x6249, o29x4273, o29x6451,
    o29x4203, o29x4140, o29x4141, o29x4142, o29x4087,
   o29x6471, o29x3938, o29x6500, o29x6306, o29x6484, o29x6431, o29x4043, o29x6307, o29x4366,
   o29x4899, o29x6472, o29x4527, o29x4150, o29x4213, o29x4504, o29x4451, o29x4581, o29x4505,
   o29x4867, o29x6485, o29x4506, o29x4012, o29x6408, o29x6482, o29x4488, o29x4927, o29x6483,
   o29x6497, o29x6476, o29x4921, o29x4520, o29x6477, o29x6478, o29x6411, o29x4357, o29x6501,
   o29x4901, o29x4119, o29x4929, o29x6502, o29x4227, o29x4640, o29x6385, o29x6447, o29x6455,
   o29x6503, o29x6480, o29x6386, o29x4535, o29x4193, o29x6330, o29x4049] q29x5f1Part0204
    q29x5f1Part0209 q29x5f1Part0214 q29x5f1Part0219)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0221 : Tree := (.leaf [o29x4327, o29x4085, o29x6337,
    o29x4574])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0222 : Tree := (.leaf [o29x4085,o29x4867,o29x4193,o29x6418])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0223 : Tree := (.leaf [o29x4327,o29x4867,o29x4574,o29x4193])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0224 : Tree := (.leaf [o29x4327,o29x4085,o29x4772,o29x4193])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0225 : Tree := (.split [o29x6297, o29x4275, o29x6399,
    o29x4087, o29x4343,
   o29x6300, o29x6303, o29x6304, o29x4207, o29x4368, o29x4527, o29x4371, o29x6313, o29x4451,
   o29x4302, o29x6368, o29x6404, o29x4813, o29x4107, o29x6473, o29x6509, o29x4488, o29x6324,
   o29x6510, o29x6511] q29x5f1Part0221 q29x5f1Part0222 q29x5f1Part0223 q29x5f1Part0224)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0226 : Tree := (.leaf [o29x6300, o29x4685, o29x6479])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0227 : Tree := (.leaf
    [o29x4033,o29x3853,o29x4143,o29x4160,o29x4640])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0228 : Tree := (.leaf
    [o29x4143,o29x4685,o29x6374,o29x6476,o29x4640])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0229 : Tree := (.leaf [o29x3853,o29x4143,o29x4160])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0230 : Tree := (.split [o29x6251, o29x4275, o29x6451,
    o29x6399, o29x6427, o29x4331, o29x4676, o29x6472,
   o29x4527, o29x6370, o29x4152, o29x4581, o29x6439, o29x6512, o29x6406, o29x4169, o29x6411,
   o29x4901, o29x6364, o29x6513, o29x4192, o29x6418] q29x5f1Part0226 q29x5f1Part0227
    q29x5f1Part0228 q29x5f1Part0229)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0231 : Tree := (.leaf [o29x6297, o29x4343, o29x6304,
    o29x4207,
   o29x6368, o29x6439, o29x4659, o29x4929, o29x6364, o29x6481])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0232 : Tree := (.leaf
    [o29x6251,o29x4275,o29x6399,o29x6304,o29x6512])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0233 : Tree := (.leaf
    [o29x6297,o29x6304,o29x6439,o29x6485,o29x4929])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0234 : Tree := (.leaf
    [o29x6297,o29x4275,o29x6399,o29x4343,o29x6304])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0235 : Tree := (.split [o29x6451, o29x4087, o29x6300,
    o29x6471, o29x6427, o29x3938, o29x6303, o29x6431,
   o29x4676, o29x6472, o29x4527, o29x4451, o29x4152, o29x4581, o29x4867, o29x6473, o29x3940,
   o29x6486, o29x6482, o29x4488, o29x4823, o29x6476, o29x6411, o29x4901, o29x6479, o29x4640,
   o29x6513, o29x6447, o29x6455, o29x4193] q29x5f1Part0231 q29x5f1Part0232 q29x5f1Part0233
    q29x5f1Part0234)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0236 : Tree := (.leaf [o29x6297, o29x4327, o29x6378,
    o29x4371, o29x6473])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0237 : Tree := (.leaf
    [o29x4199,o29x4143,o29x6427,o29x6378,o29x6374,o29x6405])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0238 : Tree := (.leaf
    [o29x6297,o29x4343,o29x6427,o29x4527,o29x4635,o29x6473,o29x6514,o29x6513])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0239 : Tree := (.leaf
    [o29x4199,o29x4343,o29x4143,o29x6378,o29x4368,o29x6374,o29x6405])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0240 : Tree := (.split [o29x4275, o29x4085, o29x6399,
    o29x6300, o29x4555, o29x4331, o29x6304, o29x4207,
   o29x4100, o29x6370, o29x4302, o29x4152, o29x4813, o29x4107, o29x4161, o29x6512, o29x4109,
   o29x4702, o29x4169, o29x4659, o29x6324, o29x6364, o29x4192, o29x6418, o29x6375] q29x5f1Part0236
    q29x5f1Part0237 q29x5f1Part0238 q29x5f1Part0239)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0241 : Tree := (.split [o29x4138, o29x6333, o29x4203,
    o29x4140, o29x6336, o29x4142, o29x6372, o29x6299,
   o29x4090, o29x4091, o29x4553, o29x6305, o29x6355, o29x6307, o29x4366, o29x6403, o29x4210,
   o29x6309, o29x4150, o29x6423, o29x6488, o29x4686, o29x4465, o29x4437, o29x6314, o29x4526,
   o29x6506, o29x6359, o29x4927, o29x4455, o29x4167, o29x4700, o29x6491, o29x6478, o29x6487,
   o29x6414, o29x6416, o29x6385, o29x6507, o29x6366, o29x4535, o29x4229, o29x4674, o29x6425,
   o29x6419, o29x6496, o29x6508] q29x5f1Part0225 q29x5f1Part0230 q29x5f1Part0235
    q29x5f1Part0240)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0242 : Tree := (.split [o29x6332, o29x6347, o29x4201,
    o29x6353, o29x4759, o29x6458, o29x6339, o29x6437,
   o29x4092, o29x6354, o29x6390, o29x6382, o29x6459, o29x4209, o29x4270, o29x6460, o29x4214,
   o29x6373, o29x6450, o29x6311, o29x6383, o29x6461, o29x4151, o29x4760, o29x4476, o29x6358,
   o29x6462, o29x6407, o29x4926, o29x6463, o29x6464, o29x6465, o29x4113, o29x4934, o29x4459,
   o29x6323, o29x4917, o29x6417, o29x4688, o29x4309, o29x6466, o29x6467, o29x4126, o29x6468,
   o29x6469, o29x6371, o29x6470, o29x4461] q29x5f1Part0178 q29x5f1Part0199 q29x5f1Part0220
    q29x5f1Part0241)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0243 : Tree := (.leaf [o29x6332, o29x6352, o29x4348,
    o29x4605])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0244 : Tree := (.leaf [o29x6399,o29x4348,o29x6421,o29x6539])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0245 : Tree := (.leaf
    [o29x6332,o29x6399,o29x4348,o29x6308,o29x6376])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0246 : Tree := (.leaf [o29x6399,o29x4348,o29x6540,o29x6376])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0247 : Tree := (.split [o29x6297, o29x6536, o29x4402,
    o29x6300, o29x6391, o29x6400,
   o29x4090, o29x4450, o29x4602, o29x6340, o29x6305, o29x4371, o29x4410, o29x4215, o29x6313,
   o29x4715, o29x6381, o29x4355, o29x6537, o29x6344, o29x4459, o29x6538, o29x6393, o29x4398]
    q29x5f1Part0243 q29x5f1Part0244 q29x5f1Part0245 q29x5f1Part0246)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0248 : Tree := (.leaf [o29x6297, o29x4402, o29x6544,
    o29x6391, o29x4450, o29x6303, o29x4371,
   o29x6313, o29x6381, o29x4355, o29x6537, o29x6538, o29x6330, o29x6393])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0249 : Tree := (.leaf
    [o29x3828,o29x6544,o29x4613,o29x6545,o29x6546,o29x4160,o29x6547,o29x6435,o29x4229])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0250 : Tree := (.leaf [o29x6297, o29x6300, o29x6391,
    o29x6339, o29x4768, o29x6313, o29x6381, o29x6537,
   o29x6548, o29x6365, o29x6435])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0251 : Tree := (.leaf [o29x6283, o29x3828, o29x4402,
    o29x6544, o29x6391, o29x4450, o29x4613, o29x6545,
   o29x6313, o29x6546, o29x6547, o29x4162, o29x4229])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0252 : Tree := (.split [o29x6336, o29x6399, o29x4343,
    o29x4090, o29x4348, o29x6305, o29x6421, o29x6376,
   o29x4215, o29x6541, o29x4353, o29x6542, o29x4715, o29x6543, o29x6539, o29x6457, o29x4180,
   o29x6511] q29x5f1Part0248 q29x5f1Part0249 q29x5f1Part0250 q29x5f1Part0251)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0253 : Tree := (.leaf [o29x6298, o29x6400, o29x6339,
    o29x4210, o29x6308])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0254 : Tree := (.leaf [o29x4138,o29x6339,o29x6542,o29x6549])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0255 : Tree := (.leaf
    [o29x4138,o29x6298,o29x6339,o29x4602,o29x6308,o29x4398])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0256 : Tree := (.leaf
    [o29x4402,o29x6544,o29x6400,o29x4602,o29x6421,o29x4353,o29x6542,o29x4355,o29x6539])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0257 : Tree := (.split [o29x6297, o29x6399, o29x6300,
    o29x6391, o29x4090, o29x4450, o29x4348, o29x6303,
   o29x6305, o29x6376, o29x4371, o29x4215, o29x4768, o29x6313, o29x6315, o29x6381, o29x6537,
   o29x6538, o29x6435] q29x5f1Part0253 q29x5f1Part0254 q29x5f1Part0255 q29x5f1Part0256)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0258 : Tree := (.leaf [o29x6283, o29x3828, o29x6536,
    o29x4602, o29x4371, o29x6330])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0259 : Tree := (.leaf [o29x6283,o29x3828,o29x4162])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0260 : Tree := (.leaf
    [o29x6283,o29x3828,o29x6536,o29x4090,o29x4371,o29x6330])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0261 : Tree := (.leaf [o29x6551,o29x6283])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0262 : Tree := (.split [o29x6297, o29x4402, o29x6399,
    o29x6544, o29x6391, o29x4450, o29x4348, o29x6421,
   o29x6540, o29x6376, o29x6313, o29x6541, o29x4353, o29x6542, o29x4715, o29x6381, o29x6543,
   o29x4355, o29x6537, o29x4382, o29x6550, o29x6457, o29x4180, o29x6502, o29x6538, o29x6393]
    q29x5f1Part0258 q29x5f1Part0259 q29x5f1Part0260 q29x5f1Part0261)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0263 : Tree := (.split [o29x4327, o29x6333, o29x6379,
    o29x4140,
   o29x6353, o29x6299, o29x4087, o29x4344, o29x4088, o29x4091, o29x4331, o29x6401, o29x6304,
   o29x4844, o29x4096, o29x6394, o29x4324, o29x6395, o29x4100, o29x4279, o29x6526, o29x6348,
   o29x6343, o29x6527, o29x6528, o29x6529, o29x4770, o29x6530, o29x4926, o29x6531, o29x6532,
   o29x6316, o29x6533, o29x4110, o29x6362, o29x4815, o29x4358, o29x4237, o29x4318, o29x4705,
   o29x6346, o29x6324, o29x6327, o29x4744, o29x4745, o29x4330, o29x4857, o29x6331, o29x6425,
   o29x6534, o29x6535] q29x5f1Part0247 q29x5f1Part0252 q29x5f1Part0257 q29x5f1Part0262)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0264 : Tree := (.leaf [o29x4327, o29x3887, o29x3828,
    o29x4343, o29x4344, o29x4088, o29x6533,
   o29x6548, o29x4330])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0265 : Tree := (.leaf
    [o29x6430,o29x6436,o29x3828,o29x6566,o29x6445])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0266 : Tree := (.leaf
    [o29x3887,o29x4138,o29x6436,o29x4142,o29x4344,o29x4210,o29x6567,o29x6548])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0267 : Tree := (.leaf [o29x6430,o29x3828,o29x6545,o29x4330])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0268 : Tree := (.split [o29x6560, o29x4140, o29x6299,
    o29x4087, o29x6561, o29x4100, o29x4215, o29x4353, o29x6562,
   o29x4926, o29x4715, o29x4162, o29x6563, o29x6363, o29x4705, o29x6564, o29x6331, o29x6425,
   o29x6565] q29x5f1Part0264 q29x5f1Part0265 q29x5f1Part0266 q29x5f1Part0267)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0269 : Tree := (.leaf [o29x4138, o29x6299, o29x6561,
    o29x6363, o29x6564])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0270 : Tree := (.leaf [o29x6448,o29x4138,o29x6299,o29x6569])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0271 : Tree := (.leaf [o29x4138,o29x6570,o29x4210])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0272 : Tree := (.leaf
    [o29x6299,o29x6561,o29x6569,o29x6564,o29x6425])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0273 : Tree := (.split [o29x6430, o29x6436, o29x3828,
    o29x6560, o29x6566, o29x4142, o29x6568, o29x6445,
   o29x6419] q29x5f1Part0269 q29x5f1Part0270 q29x5f1Part0271 q29x5f1Part0272)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0274 : Tree := (.leaf [o29x6564, o29x6548])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0275 : Tree := (.leaf [o29x6445])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0276 : Tree := (.leaf [o29x6347])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0277 : Tree := (.leaf [o29x6445])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0278 : Tree := (.split [o29x6430, o29x4138, o29x6436,
    o29x6566, o29x6353, o29x4142, o29x4087, o29x6570,
   o29x4210, o29x6561, o29x4215, o29x4546, o29x6363, o29x6331] q29x5f1Part0274 q29x5f1Part0275
    q29x5f1Part0276 q29x5f1Part0277)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0279 : Tree := (.leaf [o29x4087])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0280 : Tree := (.leaf [o29x6571])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0281 : Tree := (.leaf [o29x4087])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0282 : Tree := (.leaf [o29x6571])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0283 : Tree := (.split [o29x6430, o29x6436, o29x3828,
    o29x6560, o29x6566, o29x6299, o29x6561, o29x6568,
   o29x6569, o29x6445, o29x6564, o29x4744, o29x6425] q29x5f1Part0279 q29x5f1Part0280
    q29x5f1Part0281 q29x5f1Part0282)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0284 : Tree := (.split [o29x6333, o29x6379, o29x4141,
    o29x6336, o29x6372, o29x6399, o29x4091, o29x6552,
   o29x4331, o29x4613, o29x6401, o29x4149, o29x6433, o29x6553, o29x6394, o29x6421, o29x4313,
   o29x4279, o29x6348, o29x6370, o29x6312, o29x6343, o29x6527, o29x4760, o29x4153, o29x6554,
   o29x4342, o29x6529, o29x6546, o29x4160, o29x6405, o29x4284, o29x6555, o29x6556, o29x4168,
   o29x6434, o29x6409, o29x6557, o29x6457, o29x4237, o29x4318, o29x4172, o29x6323, o29x4180,
   o29x4745, o29x4122, o29x4857, o29x6558, o29x4195, o29x6418, o29x6511, o29x6559] q29x5f1Part0268
    q29x5f1Part0273 q29x5f1Part0278 q29x5f1Part0283)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0285 : Tree := (.leaf [o29x6297, o29x6298, o29x4362,
    o29x6381])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0286 : Tree := (.leaf [o29x6298,o29x6529,o29x4192,o29x4194])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0287 : Tree := (.leaf [o29x6297,o29x6298,o29x6537,o29x6511])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0288 : Tree := (.leaf [o29x6297,o29x6529,o29x6381,o29x6511])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0289 : Tree := (.split [o29x4327, o29x6347, o29x4142,
    o29x6299, o29x4343,
   o29x6300, o29x4088, o29x4090, o29x6339, o29x6342, o29x6394, o29x4371, o29x6348, o29x6311,
   o29x4768, o29x6313, o29x4153, o29x6357, o29x6315, o29x4770, o29x4490, o29x6532, o29x4109,
   o29x4193, o29x6574] q29x5f1Part0285 q29x5f1Part0286 q29x5f1Part0287 q29x5f1Part0288)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0290 : Tree := (.leaf [o29x4343, o29x6552, o29x6533])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0291 : Tree := (.leaf
    [o29x6436,o29x6254,o29x6390,o29x6406,o29x6457])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0292 : Tree := (.leaf [o29x6254,o29x6390,o29x6406])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0293 : Tree := (.leaf
    [o29x6552,o29x6390,o29x4151,o29x6457,o29x4705])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0294 : Tree := (.split [o29x3887, o29x6347, o29x6379,
    o29x4142, o29x4613, o29x6355, o29x6575, o29x6394,
   o29x4279, o29x6370, o29x4152, o29x4153, o29x4342, o29x4160, o29x6576, o29x6434, o29x4934,
   o29x4914, o29x6323, o29x4180, o29x4192, o29x6418] q29x5f1Part0290 q29x5f1Part0291
    q29x5f1Part0292 q29x5f1Part0293)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0295 : Tree := (.leaf [o29x6297, o29x4327, o29x4555,
    o29x4768, o29x4770])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0296 : Tree := (.leaf
    [o29x6332,o29x4555,o29x6390,o29x4613,o29x4151,o29x4157])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0297 : Tree := (.leaf
    [o29x6332,o29x6300,o29x4555,o29x6390,o29x6342,o29x4151,o29x4157])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0298 : Tree := (.leaf
    [o29x4327,o29x6300,o29x4613,o29x6394,o29x6554,o29x4770,o29x6578,o29x4914])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0299 : Tree := (.split [o29x6347, o29x6298, o29x4142,
    o29x4343, o29x4090, o29x6339, o29x6378, o29x6355,
   o29x6307, o29x6311, o29x6370, o29x4152, o29x6357, o29x6315, o29x6407, o29x6576, o29x4109,
   o29x4934, o29x6577, o29x6323, o29x6324, o29x6365, o29x4192, o29x4194, o29x6418] q29x5f1Part0295
    q29x5f1Part0296 q29x5f1Part0297 q29x5f1Part0298)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0300 : Tree := (.leaf [o29x4327, o29x6300, o29x4090,
    o29x6339,
   o29x4768, o29x4342, o29x6539, o29x4934, o29x6365, o29x6535])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0301 : Tree := (.leaf
    [o29x3887,o29x6347,o29x4142,o29x4090,o29x6576])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0302 : Tree := (.leaf
    [o29x4327,o29x6347,o29x4142,o29x6300,o29x4090])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0303 : Tree := (.leaf
    [o29x4327,o29x4090,o29x4342,o29x4353,o29x6539])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0304 : Tree := (.split [o29x6379, o29x6299, o29x4343,
    o29x4344, o29x4088, o29x4613, o29x6401, o29x4844,
   o29x6575, o29x6394, o29x4279, o29x6348, o29x6370, o29x4153, o29x6529, o29x4770, o29x6546,
   o29x4715, o29x6543, o29x6532, o29x6533, o29x6434, o29x6457, o29x4914, o29x4237, o29x4318,
   o29x4705, o29x6579, o29x4180, o29x6511] q29x5f1Part0300 q29x5f1Part0301 q29x5f1Part0302
    q29x5f1Part0303)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0305 : Tree := (.split [o29x4138, o29x6333, o29x4140,
    o29x6353, o29x4141, o29x6336, o29x6399, o29x4087,
   o29x4091, o29x4331, o29x6304, o29x6305, o29x6570, o29x4096, o29x6403, o29x6421, o29x4210,
   o29x6376, o29x6561, o29x4100, o29x4150, o29x6488, o29x6526, o29x4215, o29x6343, o29x6527,
   o29x4926, o29x6572, o29x6316, o29x6555, o29x4167, o29x4815, o29x4334, o29x6363, o29x4172,
   o29x6416, o29x6573, o29x4745, o29x6548, o29x4184, o29x6435, o29x4229, o29x4195, o29x6331,
   o29x6425, o29x6565, o29x4135] q29x5f1Part0289 q29x5f1Part0294 q29x5f1Part0299
    q29x5f1Part0304)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0306 : Tree := (.leaf [o29x6391,
   o29x6313, o29x6381])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0307 : Tree := (.leaf [o29x6547])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0308 : Tree := (.leaf [o29x6391,o29x6313,o29x6547])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0309 : Tree := (.leaf [o29x6391,o29x6313,o29x6547])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0310 : Tree := (.split [o29x6551,
   o29x4327, o29x6283, o29x6333, o29x6248, o29x4087, o29x6544, o29x6327] q29x5f1Part0306
    q29x5f1Part0307 q29x5f1Part0308 q29x5f1Part0309)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0311 : Tree := (.leaf [o29x6551, o29x4327, o29x6283,
    o29x4087])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0312 : Tree := (.leaf [o29x6430,o29x6551,o29x6436])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0313 : Tree := (.leaf
    [o29x6430,o29x6551,o29x6333,o29x6445,o29x6323])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0314 : Tree := (.leaf [o29x6430,o29x6551,o29x6283])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0315 : Tree := (.split [o29x6544, o29x4091, o29x6552,
    o29x4331, o29x4613, o29x4313, o29x6583, o29x6584,
   o29x6343, o29x6585, o29x6546, o29x4160, o29x6290, o29x4284, o29x6547, o29x6568, o29x6569,
   o29x4172, o29x6586, o29x6587, o29x4707] q29x5f1Part0311 q29x5f1Part0312 q29x5f1Part0313
    q29x5f1Part0314)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0316 : Tree := (.leaf [o29x6283, o29x4402, o29x4215,
    o29x6585])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0317 : Tree := (.leaf
    [o29x6552,o29x4149,o29x4215,o29x6585,o29x6290,o29x6569,o29x6323,o29x6418])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0318 : Tree := (.leaf [o29x4343,o29x4149,o29x4215])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0319 : Tree := (.leaf [o29x6551,o29x6283])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0320 : Tree := (.split [o29x4327, o29x6333, o29x4140,
    o29x4087, o29x6544, o29x4088, o29x4091, o29x4331,
   o29x4613, o29x6343, o29x6546, o29x4160, o29x4926, o29x6531, o29x6547, o29x6533, o29x4172]
    q29x5f1Part0316 q29x5f1Part0317 q29x5f1Part0318 q29x5f1Part0319)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0321 : Tree := (.leaf [o29x6588])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0322 : Tree := (.leaf [o29x6588])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0323 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0324 : Tree := (.leaf [o29x6589,o29x6588])
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0325 : Tree := (.split [o29x6551, o29x4327, o29x6283,
    o29x6333, o29x6248, o29x6544, o29x6547, o29x6327] q29x5f1Part0321 q29x5f1Part0322
    q29x5f1Part0323 q29x5f1Part0324)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0326 : Tree := (.split [o29x3828, o29x6560, o29x6379,
    o29x6353, o29x6336, o29x6372, o29x6399, o29x6299,
   o29x4344, o29x4092, o29x4348, o29x6401, o29x6433, o29x4844, o29x6580, o29x6394, o29x4324,
   o29x6421, o29x6561, o29x4100, o29x6545, o29x4279, o29x6348, o29x6541, o29x6581, o29x6528,
   o29x6529, o29x4353, o29x6542, o29x6562, o29x4715, o29x4162, o29x6532, o29x4355, o29x6316,
   o29x6539, o29x6434, o29x6317, o29x4815, o29x6457, o29x4357, o29x6582, o29x4237, o29x4318,
   o29x4705, o29x6564, o29x6346, o29x6567, o29x4744, o29x4180, o29x6502, o29x4745, o29x4806,
   o29x4330, o29x4857, o29x4190, o29x6331, o29x6425, o29x6534, o29x6511] q29x5f1Part0310
    q29x5f1Part0315 q29x5f1Part0320 q29x5f1Part0325)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0327 : Tree := (.split [o29x4199, o29x4275, o29x6334,
    o29x4203, o29x6301, o29x4297, o29x4143, o29x4205,
   o29x4207, o29x4277, o29x6306, o29x6356, o29x4211, o29x6422, o29x4301, o29x6423, o29x6426,
   o29x6515, o29x6374, o29x6392, o29x4669, o29x4280, o29x4302, o29x4282, o29x6516, o29x4154,
   o29x6517, o29x4161, o29x6359, o29x6518, o29x6519, o29x4169, o29x6520, o29x4117, o29x6521,
   o29x4306, o29x6322, o29x6364, o29x6388, o29x4309, o29x6522, o29x6468, o29x4290, o29x4228,
   o29x6523, o29x6524, o29x4287, o29x6525] q29x5f1Part0263 q29x5f1Part0284 q29x5f1Part0305
    q29x5f1Part0326)
/-- Generated certificate helper. -/
noncomputable def q29x5f1Part0328 : Tree := (.split [] q29x5f1Part0084 q29x5f1Part0157
    q29x5f1Part0242 q29x5f1Part0327)

/-- Generated certificate tree. -/
noncomputable def q29x5f1 : Tree := q29x5f1Part0328
theorem okq29x5f1 : (covered 29 dirs29 (2, 5, 5) (-1, 0, 0) (0, 1, 1) q29x5f1 |||
  (sunMask% [
      "c48800008000011z19/4z13/8z32/482400008242z17/9z32/84z45/104az24/12000000000101",
      "000004z13/148z11/90000001z36/4z235/908z30/84z12/8z33/402z24/121z10/10000000004",
      "800000000108z11/1z183/7z40/c002z23/8242z22/109080008084z23/84z12/8z40/8z244/20",
      "2z110/4080000000001402z27/804000002z153/20090000000030120000400002z33/4z29/400",
      "1z19/400201000406000018z34/8z65/80c00003z34/1z55/218z43/18z15/4z132/1805z17/40",
      "40000000040200001az14/2z19/8001000001z16/430180003008z28/80400003z174/8z111/18",
      "0cz28/6060008180000801z27/8z52/1000800000c4z53/22008z65/404z163/4z332/8828z28/",
      "4142z18/508z21/84000008z55/8ez19/38z15/60008z270/10c2z15/61z22/420002z33/4828z",
      "23/20a004z13/5002z24/20040000002z240/104840480480848z13/3041008000000418009290",
      "b4z11/d09az12/800000900010000900000000030008z35/104z34/4z99/8z25/2z67/4z34/4z7",
      "7/cz25/2z214/8100001202001204008008z18/1000c001z15/1z10/8002z11/1z16/1z15/4z27",
      "/404z28/2022200088z34/89z10/200000001z13/8020214000001z28/4z72/2z96/404z23/103",
      "01z29/18z25/4040480000000008000008044z16/100000002010000000002z24/4z13/2008z38",
      "/1z96/201010000000210000004z42/2z43/810000008z25/4z81/9041002208z17/104008z29/",
      "1z38/104z13/8z99/14z12/2z87/21802008z14/cz28/80200800008z61/8z168/20020000001z",
      "32/6c6z29/6z14/2c60008c0000001000018z12/2z65/8001z14/1z100/800100002z263/122z6",
      "6/88z10/4z195/100100000000020020000001z166/3z21/4z199/1z22/1004z19/48z74/1z70/",
      "410008004002z33/4z135/81000002z24/13z67/18000000001z176/81z36/40800001z169/200",
      "01z14/1z44/1139z25/az15/232z17/1c8z10/40012001z177/80008z18/2z184/8z119/804000",
      "008z37/5z168/9000008z70/202010000804z42/4z40/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
