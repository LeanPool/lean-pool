/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x10 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x10f3` for the tripleq23x10face3 case. -/
noncomputable def q23x10f3Part0000 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0001 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0002 : Tree := (.leaf [o23x7262])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0003 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0004 : Tree := (.split [o23x4015, o23x4057, o23x4877,
    o23x4575, o23x4239, o23x7606] q23x10f3Part0000 q23x10f3Part0001 q23x10f3Part0002
    q23x10f3Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0005 : Tree := (.leaf [o23x4027, o23x7328])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0006 : Tree := (.leaf [o23x4221])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0007 : Tree := (.leaf [o23x4221])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0008 : Tree := (.leaf [o23x7606])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0009 : Tree := (.split [o23x7311, o23x4389, o23x7217,
    o23x4407, o23x4224, o23x7262, o23x4169, o23x4254,
   o23x7268, o23x4101, o23x7617, o23x4239] q23x10f3Part0005 q23x10f3Part0006 q23x10f3Part0007
    q23x10f3Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0010 : Tree := (.leaf [o23x4169])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0011 : Tree := (.leaf [o23x7217,o23x4221])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0012 : Tree := (.leaf [o23x4221])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0013 : Tree := (.leaf [o23x4719,o23x4169])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0014 : Tree := (.split [o23x7311, o23x4389, o23x4407,
    o23x4224, o23x7454, o23x7262, o23x4627, o23x7617,
   o23x4239, o23x4882] q23x10f3Part0010 q23x10f3Part0011 q23x10f3Part0012 q23x10f3Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0015 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0016 : Tree := (.leaf [o23x4239])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0017 : Tree := (.leaf [o23x4719])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0018 : Tree := (.leaf [o23x4719])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0019 : Tree := (.split
    [o23x4015,o23x7262,o23x7607,o23x4575,o23x7606] q23x10f3Part0015 q23x10f3Part0016
    q23x10f3Part0017 q23x10f3Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0020 : Tree := (.split [o23x4268, o23x3953, o23x4361,
    o23x7477, o23x7176, o23x7604,
    o23x4354, o23x7209, o23x7218, o23x3962, o23x7277, o23x7241, o23x3964, o23x7260, o23x7415,
    o23x4411, o23x7412, o23x7605, o23x4823, o23x7407, o23x4216, o23x7619, o23x7294, o23x7202,
    o23x4539, o23x7613] q23x10f3Part0004 q23x10f3Part0009 q23x10f3Part0014 q23x10f3Part0019)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0021 : Tree := (.leaf [o23x7415, o23x7412,
   o23x4169, o23x7754, o23x4101])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0022 : Tree := (.leaf
    [o23x7226,o23x4187,o23x7754,o23x4101,o23x7276])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0023 : Tree := (.leaf
    [o23x4187,o23x7412,o23x7754,o23x4101,o23x4563])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0024 : Tree := (.leaf
    [o23x7415,o23x4411,o23x7412,o23x4625,o23x4169,o23x7613,o23x4575])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0025 : Tree := (.split [o23x7477, o23x7604, o23x7605,
    o23x4216, o23x4859, o23x4242] q23x10f3Part0021 q23x10f3Part0022 q23x10f3Part0023
    q23x10f3Part0024)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0026 : Tree := (.leaf [o23x7605, o23x4216])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0027 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0028 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0029 : Tree := (.leaf [o23x7605,o23x4216,o23x4866])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0030 : Tree := (.split [o23x7312, o23x7226, o23x4187,
    o23x7330, o23x4101, o23x7276, o23x4563, o23x4242] q23x10f3Part0026 q23x10f3Part0027
    q23x10f3Part0028 q23x10f3Part0029)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0031 : Tree := (.leaf [o23x4216, o23x4816, o23x4627,
   o23x7276])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0032 : Tree := (.leaf
    [o23x4547,o23x7226,o23x7330,o23x7276,o23x4242])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0033 : Tree := (.leaf
    [o23x4547,o23x7611,o23x4878,o23x4627,o23x4844])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0034 : Tree := (.leaf
    [o23x4547,o23x7412,o23x4216,o23x4816,o23x4627,o23x4882,o23x4844])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0035 : Tree := (.split [o23x7312, o23x4187, o23x4101,
    o23x4563, o23x4866] q23x10f3Part0031 q23x10f3Part0032 q23x10f3Part0033 q23x10f3Part0034)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0036 : Tree := (.leaf [o23x4625])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0037 : Tree := (.leaf [o23x4575])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0038 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0039 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0040 : Tree := (.split [o23x7477, o23x7412, o23x7605,
    o23x4216, o23x4627, o23x7754, o23x7613, o23x7614,
   o23x4882, o23x4844] q23x10f3Part0036 q23x10f3Part0037 q23x10f3Part0038 q23x10f3Part0039)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0041 : Tree := (.split [o23x4268, o23x3953, o23x7311,
    o23x7176, o23x4514, o23x4389, o23x4354, o23x7209,
   o23x4221, o23x7218, o23x4407, o23x7277, o23x7608, o23x7259, o23x3964, o23x7260, o23x7278,
   o23x7279, o23x4269, o23x4224, o23x4294, o23x4033, o23x7183, o23x7324, o23x4134, o23x7353,
   o23x4254, o23x7617, o23x7609, o23x7301, o23x4539, o23x4200, o23x4239, o23x7790]
    q23x10f3Part0025 q23x10f3Part0030 q23x10f3Part0035 q23x10f3Part0040)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0042 : Tree := (.leaf [o23x3964,
   o23x7301])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0043 : Tree := (.leaf [o23x4418,o23x7301])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0044 : Tree := (.leaf [o23x4418,o23x4571])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0045 : Tree := (.leaf [o23x7423])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0046 : Tree := (.split [o23x3953, o23x7477, o23x7260,
    o23x4411, o23x7412, o23x7454,
   o23x7605, o23x4625, o23x4033, o23x4216, o23x7324, o23x7619, o23x4882] q23x10f3Part0042
    q23x10f3Part0043 q23x10f3Part0044 q23x10f3Part0045)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0047 : Tree := (.leaf [o23x7312, o23x7605, o23x4216,
   o23x4816])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0048 : Tree := (.leaf [o23x7470,o23x7312,o23x4816,o23x4254])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0049 : Tree := (.leaf [o23x7470,o23x7312,o23x4254])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0050 : Tree := (.leaf [o23x7454,o23x4216,o23x4816])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0051 : Tree := (.split [o23x3953, o23x4418, o23x7611,
    o23x7260, o23x7278, o23x7279, o23x4224, o23x4033,
   o23x4878, o23x7324, o23x7353, o23x7609, o23x7301] q23x10f3Part0047 q23x10f3Part0048
    q23x10f3Part0049 q23x10f3Part0050)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0052 : Tree := (.leaf [o23x7423, o23x4411, o23x7653])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0053 : Tree := (.leaf
    [o23x3953,o23x7312,o23x7653,o23x7333,o23x7417])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0054 : Tree := (.leaf
    [o23x7423,o23x4411,o23x7653,o23x7333,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0055 : Tree := (.leaf [o23x7423,o23x4411])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0056 : Tree := (.split [o23x4418, o23x7470, o23x7611,
    o23x4391, o23x4216, o23x4433, o23x7324, o23x4254,
   o23x4557, o23x4571, o23x7301] q23x10f3Part0052 q23x10f3Part0053 q23x10f3Part0054
    q23x10f3Part0055)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0058 : Tree := (.leaf [o23x7470,o23x7324])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0059 : Tree := (.leaf [o23x7470,o23x7324])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0060 : Tree := (.leaf [o23x7470,o23x7792])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0061 : Tree := (.split [o23x7423, o23x7477, o23x7611,
    o23x4411, o23x7626, o23x7454, o23x4391, o23x4216,
   o23x4433, o23x4571] q23x10f3Part0057 q23x10f3Part0058 q23x10f3Part0059 q23x10f3Part0060)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0062 : Tree := (.split [o23x4268, o23x4547, o23x7311,
    o23x4514, o23x4389, o23x7209, o23x4221, o23x7218,
   o23x4407, o23x7277, o23x7608, o23x7529, o23x4622, o23x7530, o23x4144, o23x4294, o23x4823,
   o23x4244, o23x4627, o23x4686, o23x7617, o23x7791, o23x7790, o23x4844, o23x7539, o23x4148,
   o23x4866, o23x7541] q23x10f3Part0046 q23x10f3Part0051 q23x10f3Part0056 q23x10f3Part0061)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0067 : Tree := (.split [o23x4015, o23x7423, o23x4354,
    o23x4210, o23x7202] q23x10f3Part0063 q23x10f3Part0064 q23x10f3Part0065 q23x10f3Part0066)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0068 : Tree := (.leaf [o23x4361, o23x4407, o23x3964,
    o23x4224])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0069 : Tree := (.leaf
    [o23x4389,o23x4221,o23x4407,o23x3964,o23x4224])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0070 : Tree := (.leaf [o23x7423,o23x4221,o23x4407])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0071 : Tree := (.leaf [o23x7423])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0072 : Tree := (.split [o23x7176, o23x4354, o23x7218,
    o23x7277, o23x7241, o23x7260, o23x7531, o23x4033,
   o23x7202, o23x7790] q23x10f3Part0068 q23x10f3Part0069 q23x10f3Part0070 q23x10f3Part0071)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0073 : Tree := (.leaf [o23x4361, o23x4354, o23x7241,
    o23x4210,
   o23x7202])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0074 : Tree := (.leaf
    [o23x4221,o23x7218,o23x4407,o23x7277,o23x7260,o23x4033])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0075 : Tree := (.leaf
    [o23x4416,o23x4618,o23x7254,o23x7277,o23x4579])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0076 : Tree := (.leaf
    [o23x4416,o23x4618,o23x7254,o23x4579,o23x7649])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0077 : Tree := (.split [o23x7423, o23x7531, o23x7637,
    o23x7618] q23x10f3Part0073 q23x10f3Part0074 q23x10f3Part0075 q23x10f3Part0076)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0078 : Tree := (.leaf [o23x4015,o23x4210])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0079 : Tree := (.leaf [o23x4015,o23x4210,o23x7202])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0080 : Tree := (.leaf [o23x4416])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0081 : Tree := (.leaf [o23x7469])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0082 : Tree := (.split
    [o23x7423,o23x4361,o23x7531,o23x7649,o23x4396] q23x10f3Part0078 q23x10f3Part0079
    q23x10f3Part0080 q23x10f3Part0081)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0083 : Tree := (.split [o23x4547, o23x3953, o23x4285,
    o23x7477, o23x7311, o23x4514, o23x7604, o23x7209,
   o23x4411, o23x7412, o23x4112, o23x7529, o23x7454, o23x7262, o23x4823, o23x4625, o23x4216,
   o23x7592, o23x7183, o23x4627, o23x7619, o23x7607, o23x7633, o23x7294, o23x7606]
    q23x10f3Part0067 q23x10f3Part0072 q23x10f3Part0077 q23x10f3Part0082)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0084 : Tree := (.split [o23x4217, o23x7256, o23x7214,
    o23x4286, o23x7230, o23x4084, o23x7225,
    o23x7594, o23x7595, o23x4212, o23x7307, o23x4410, o23x7399, o23x7532, o23x7413, o23x4390,
    o23x7598, o23x7404, o23x4807, o23x7240, o23x4665, o23x7266, o23x7731, o23x4809, o23x7401,
    o23x4629, o23x7408, o23x4291, o23x4122, o23x4812, o23x4315, o23x7229, o23x7271, o23x4371,
    o23x4384, o23x4813, o23x7600, o23x7272, o23x7601, o23x4398, o23x7331, o23x4300, o23x7602,
    o23x4401, o23x7603] q23x10f3Part0020 q23x10f3Part0041 q23x10f3Part0062 q23x10f3Part0083)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0085 : Tree := (.leaf [o23x3953, o23x7598])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0086 : Tree := (.leaf [o23x7380,o23x7188,o23x7264])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0087 : Tree := (.leaf [o23x7470,o23x7598,o23x7380])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0088 : Tree := (.leaf [o23x3953,o23x7598])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0089 : Tree := (.split [o23x7230, o23x7176, o23x7217,
    o23x7225, o23x4354,
   o23x4133, o23x4120, o23x7183, o23x7532, o23x7263, o23x4390, o23x7330, o23x7271, o23x4242,
   o23x4388, o23x7603] q23x10f3Part0085 q23x10f3Part0086 q23x10f3Part0087 q23x10f3Part0088)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0090 : Tree := (.leaf [o23x7230, o23x7225, o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0091 : Tree := (.leaf [o23x7734,o23x7291,o23x4033,o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0092 : Tree := (.leaf [o23x4547,o23x7470,o23x7291])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0093 : Tree := (.leaf
    [o23x4547,o23x7470,o23x7225,o23x7291,o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0094 : Tree := (.split [o23x4219, o23x7217, o23x4354,
    o23x7377, o23x7745, o23x4120, o23x7263, o23x7380,
   o23x7188, o23x7264, o23x7271, o23x4242] q23x10f3Part0090 q23x10f3Part0091 q23x10f3Part0092
    q23x10f3Part0093)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0095 : Tree := (.leaf [o23x7611, o23x7217, o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0096 : Tree := (.leaf [o23x7217,o23x7188])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0097 : Tree := (.leaf [o23x7611,o23x7381,o23x7606])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0098 : Tree := (.leaf [o23x7611,o23x7273,o23x7606])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0099 : Tree := (.split [o23x4547, o23x7470, o23x4219,
    o23x7291, o23x7530, o23x7745, o23x7263, o23x4833,
   o23x4571] q23x10f3Part0095 q23x10f3Part0096 q23x10f3Part0097 q23x10f3Part0098)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0100 : Tree := (.leaf [o23x3953,o23x7263])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0101 : Tree := (.leaf
    [o23x7611,o23x4219,o23x7217,o23x7745,o23x7263,o23x7380])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0102 : Tree := (.leaf
    [o23x7611,o23x4219,o23x7745,o23x7263,o23x4557,o23x4571,o23x7606])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0103 : Tree := (.leaf [o23x3953,o23x4866])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0104 : Tree := (.split
    [o23x4547,o23x7470,o23x7225,o23x4390,o23x7598,o23x7603] q23x10f3Part0100 q23x10f3Part0101
    q23x10f3Part0102 q23x10f3Part0103)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0105 : Tree := (.split [o23x4217, o23x7256, o23x4273,
    o23x4084, o23x4514, o23x7312, o23x4389,
   o23x7594, o23x7226, o23x7218, o23x7277, o23x7608, o23x7259, o23x7260, o23x7278, o23x4223,
   o23x7398, o23x4224, o23x7300, o23x7303, o23x4244, o23x4134, o23x7353, o23x4254, o23x7283,
   o23x7192, o23x7284, o23x4686, o23x4146, o23x4050, o23x4300, o23x7791, o23x4200, o23x4239,
   o23x7790, o23x7276, o23x7743] q23x10f3Part0089 q23x10f3Part0094 q23x10f3Part0099
    q23x10f3Part0104)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0106 : Tree := (.leaf [o23x7175, o23x4084, o23x7377])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0107 : Tree := (.leaf
    [o23x4547,o23x7175,o23x7293,o23x7505,o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0108 : Tree := (.leaf [o23x4547,o23x7470,o23x7381,o23x7293])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0109 : Tree := (.leaf [o23x4547,o23x7470,o23x4084,o23x7659])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0110 : Tree := (.split [o23x7734, o23x7260,
   o23x7278, o23x4134, o23x7188, o23x7192, o23x4370, o23x7271, o23x4300, o23x4200, o23x7743]
    q23x10f3Part0106 q23x10f3Part0107 q23x10f3Part0108 q23x10f3Part0109)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0111 : Tree := (.leaf [o23x3967, o23x7743, o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0112 : Tree := (.leaf [o23x3967,o23x4553,o23x7381])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0113 : Tree := (.leaf [o23x7470,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0114 : Tree := (.leaf [o23x7470,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0115 : Tree := (.split [o23x4547, o23x7175, o23x4305,
    o23x7734, o23x7260, o23x4650, o23x4134, o23x7188,
   o23x7659, o23x7293, o23x7505] q23x10f3Part0111 q23x10f3Part0112 q23x10f3Part0113
    q23x10f3Part0114)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0116 : Tree := (.leaf [o23x7260, o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0117 : Tree := (.leaf [o23x7175,o23x7260])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0118 : Tree := (.leaf [o23x7385,o23x7688,o23x7657])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0119 : Tree := (.leaf [o23x7688])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0120 : Tree := (.split [o23x4547, o23x7470, o23x4305,
    o23x7734, o23x7188, o23x7381, o23x4846, o23x7293,
   o23x7505, o23x7744] q23x10f3Part0116 q23x10f3Part0117 q23x10f3Part0118 q23x10f3Part0119)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0121 : Tree := (.leaf [o23x4084, o23x4514, o23x7734,
    o23x7278])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0122 : Tree := (.leaf [o23x7734,o23x7188,o23x4846,o23x7293])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0123 : Tree := (.leaf [o23x7734,o23x7188,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0124 : Tree := (.leaf [o23x4084,o23x4514,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0125 : Tree := (.split [o23x4547, o23x7470, o23x7260,
    o23x4134, o23x7381, o23x7659, o23x7192, o23x7505,
   o23x4300] q23x10f3Part0121 q23x10f3Part0122 q23x10f3Part0123 q23x10f3Part0124)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0126 : Tree := (.split [o23x4217, o23x7256, o23x4273,
    o23x7312, o23x4219, o23x4389, o23x7217, o23x7226,
   o23x7277, o23x7291, o23x7259, o23x4191, o23x4223, o23x7219, o23x7398, o23x4224, o23x7653,
   o23x7300, o23x4430, o23x7745, o23x4192, o23x4120, o23x7282, o23x7303, o23x4244, o23x7263,
   o23x4254, o23x7380, o23x4833, o23x4074, o23x7405, o23x4228, o23x4686, o23x7793, o23x4922,
   o23x4146, o23x7601, o23x4050, o23x7739, o23x7791, o23x4242] q23x10f3Part0110 q23x10f3Part0115
    q23x10f3Part0120 q23x10f3Part0125)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0127 : Tree := (.leaf [o23x4084, o23x4514, o23x4050,
    o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0128 : Tree := (.leaf [o23x4305,o23x4050,o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0129 : Tree := (.leaf [o23x4305,o23x7688,o23x7657])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0130 : Tree := (.leaf
    [o23x7611,o23x4084,o23x4514,o23x4305,o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0131 : Tree := (.split [o23x7226, o23x7218, o23x7277,
    o23x7259, o23x4224, o23x4192, o23x4228, o23x4686,
   o23x7744] q23x10f3Part0127 q23x10f3Part0128 q23x10f3Part0129 q23x10f3Part0130)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0132 : Tree := (.leaf [o23x7273])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0133 : Tree := (.leaf [o23x7188])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0134 : Tree := (.leaf [o23x7765])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0135 : Tree := (.leaf [o23x7765])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0136 : Tree := (.split [o23x7474, o23x4305, o23x7218,
    o23x7277, o23x4192, o23x7385, o23x7688, o23x4228,
   o23x4686, o23x7293, o23x7744, o23x7657, o23x4148] q23x10f3Part0132 q23x10f3Part0133
    q23x10f3Part0134 q23x10f3Part0135)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0137 : Tree := (.leaf [o23x7218])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0138 : Tree := (.leaf [o23x7473,o23x7218])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0139 : Tree := (.leaf [o23x4548,o23x7473,o23x7643])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0140 : Tree := (.leaf [o23x7473,o23x7482,o23x7218])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0141 : Tree := (.split [o23x7474, o23x4468, o23x4305,
    o23x7530, o23x7282, o23x7385, o23x7765, o23x4228,
   o23x7293] q23x10f3Part0137 q23x10f3Part0138 q23x10f3Part0139 q23x10f3Part0140)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0142 : Tree := (.leaf [o23x4084,
   o23x7226, o23x7277, o23x7259, o23x4686, o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0143 : Tree := (.leaf
    [o23x7277,o23x7385,o23x7688,o23x4228,o23x4686,o23x4148])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0144 : Tree := (.leaf [o23x4468,o23x7385])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0145 : Tree := (.leaf [o23x4084,o23x4300,o23x4148])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0146 : Tree := (.split [o23x7611, o23x7474, o23x4305,
    o23x7218, o23x7530, o23x7765, o23x7657] q23x10f3Part0142 q23x10f3Part0143 q23x10f3Part0144
    q23x10f3Part0145)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0147 : Tree := (.split [o23x4547, o23x7215, o23x7470,
    o23x4273, o23x7312, o23x4219, o23x4389, o23x7608,
   o23x7291, o23x7794, o23x4411, o23x4223, o23x7219, o23x7653, o23x7261, o23x4430, o23x7745,
   o23x4553, o23x4650, o23x7322, o23x7263, o23x4878, o23x4254, o23x7380, o23x4557, o23x7659,
   o23x7382, o23x4571, o23x4922, o23x4846, o23x7505, o23x4146, o23x7302, o23x4180, o23x7791]
    q23x10f3Part0131 q23x10f3Part0136 q23x10f3Part0141 q23x10f3Part0146)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0148 : Tree := (.leaf [o23x3953, o23x4627, o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0149 : Tree := (.leaf
    [o23x4219,o23x7226,o23x7260,o23x7263,o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0150 : Tree := (.leaf [o23x4219,o23x4627])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0151 : Tree := (.leaf [o23x3953,o23x4418,o23x7529,o23x4627])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0152 : Tree := (.split [o23x4217, o23x7225, o23x7278,
    o23x7398, o23x4224, o23x7627, o23x7353,
   o23x4686, o23x4146, o23x7610, o23x4866] q23x10f3Part0148 q23x10f3Part0149 q23x10f3Part0150
    q23x10f3Part0151)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0153 : Tree := (.leaf [o23x7226, o23x7260, o23x7278,
    o23x7353, o23x7284, o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0154 : Tree := (.leaf
    [o23x7226,o23x7353,o23x7284,o23x4846,o23x7505])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0155 : Tree := (.leaf
    [o23x7226,o23x4411,o23x7284,o23x4846,o23x7505])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0156 : Tree := (.leaf [o23x4411,o23x7627,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0157 : Tree := (.split [o23x4217, o23x4273, o23x4219,
    o23x7794, o23x7398, o23x4224, o23x7263, o23x7382,
   o23x4686, o23x4146] q23x10f3Part0153 q23x10f3Part0154 q23x10f3Part0155 q23x10f3Part0156)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0158 : Tree := (.leaf [o23x4866])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0159 : Tree := (.leaf [o23x7505])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0160 : Tree := (.leaf [o23x7484,o23x7661])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0161 : Tree := (.leaf [o23x7484,o23x7661,o23x4866])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0162 : Tree := (.split [o23x7215, o23x4273, o23x7474,
    o23x4219, o23x4411, o23x7745, o23x7263, o23x7382,
   o23x4686, o23x4846, o23x4146] q23x10f3Part0158 q23x10f3Part0159 q23x10f3Part0160
    q23x10f3Part0161)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0163 : Tree := (.leaf [o23x4418, o23x7209, o23x7278,
    o23x7529, o23x7353])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0164 : Tree := (.leaf [o23x4217,o23x4411,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0165 : Tree := (.leaf
    [o23x4418,o23x4411,o23x7484,o23x7383,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0166 : Tree := (.leaf [o23x7423,o23x7529])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0167 : Tree := (.split [o23x4162, o23x7225, o23x4469,
    o23x4112, o23x7626, o23x7627, o23x4627, o23x7382,
   o23x4838, o23x4686, o23x4866] q23x10f3Part0163 q23x10f3Part0164 q23x10f3Part0165
    q23x10f3Part0166)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0168 : Tree := (.split [o23x4547, o23x7470, o23x7611,
    o23x4084, o23x4514, o23x7312, o23x4389, o23x7594,
   o23x7218, o23x7277, o23x7608, o23x7653, o23x7530, o23x4144, o23x7300, o23x4430, o23x7532,
   o23x7645, o23x4556, o23x7333, o23x7303, o23x4878, o23x4254, o23x4557, o23x4571, o23x4847,
   o23x4850, o23x4300, o23x7791, o23x7795, o23x7606, o23x7624, o23x4565, o23x4148, o23x4500,
   o23x7417] q23x10f3Part0152 q23x10f3Part0157 q23x10f3Part0162 q23x10f3Part0167)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0169 : Tree := (.split [o23x4268, o23x7311, o23x4287,
    o23x4221, o23x4407, o23x7241, o23x4212, o23x7279,
   o23x4269, o23x4410, o23x7329, o23x4294, o23x4823, o23x7597, o23x7639, o23x7386, o23x4825,
   o23x7316, o23x4276, o23x7324, o23x4412, o23x7265, o23x7266, o23x7631, o23x4454, o23x7411,
   o23x4392, o23x4101, o23x7617, o23x4830, o23x7609, o23x7623, o23x7301, o23x4562, o23x7321,
   o23x4563] q23x10f3Part0105 q23x10f3Part0126 q23x10f3Part0147 q23x10f3Part0168)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0170 : Tree := (.leaf [o23x4162, o23x4084, o23x7529,
    o23x4838, o23x4686])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0171 : Tree := (.leaf
    [o23x7257,o23x4084,o23x7513,o23x7383,o23x4838,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0172 : Tree := (.leaf
    [o23x7469,o23x7604,o23x4618,o23x4481,o23x7513,o23x7383])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0173 : Tree := (.leaf
    [o23x4162,o23x7604,o23x4618,o23x7529,o23x7465,o23x7513,o23x4576])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0174 : Tree := (.split [o23x7423,
   o23x7311, o23x7225, o23x4407, o23x4112, o23x7596, o23x4164, o23x4556, o23x4148]
    q23x10f3Part0170 q23x10f3Part0171 q23x10f3Part0172 q23x10f3Part0173)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0175 : Tree := (.leaf [o23x7469, o23x4084])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0176 : Tree := (.leaf
    [o23x4273,o23x4084,o23x7482,o23x4180,o23x4148])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0177 : Tree := (.leaf [o23x7469,o23x4273,o23x4468])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0178 : Tree := (.leaf [o23x7469,o23x4418])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0179 : Tree := (.split [o23x7257, o23x7311, o23x7312,
    o23x7604, o23x4407, o23x7279, o23x4112, o23x4430,
   o23x7597, o23x4556, o23x7263, o23x7515, o23x7382, o23x7383, o23x4830, o23x4146, o23x7518]
    q23x10f3Part0175 q23x10f3Part0176 q23x10f3Part0177 q23x10f3Part0178)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0180 : Tree := (.leaf [o23x4418])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0181 : Tree := (.leaf [o23x7304,o23x7385])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0182 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0183 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0184 : Tree := (.split [o23x7469, o23x7604, o23x4618,
    o23x4468, o23x7482, o23x7645, o23x4481, o23x7513,
   o23x7515, o23x4560, o23x7518, o23x7774, o23x7540] q23x10f3Part0180 q23x10f3Part0181
    q23x10f3Part0182 q23x10f3Part0183)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0185 : Tree := (.leaf [o23x7225, o23x4148])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0186 : Tree := (.leaf [o23x4560,o23x7774])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0187 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0188 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0189 : Tree := (.split [o23x7469, o23x7423, o23x7604,
    o23x4618, o23x7482, o23x4481, o23x7513, o23x7675,
   o23x7540] q23x10f3Part0185 q23x10f3Part0186 q23x10f3Part0187 q23x10f3Part0188)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0190 : Tree := (.split [o23x4547, o23x7611,
   o23x4514, o23x4287, o23x7594, o23x4221, o23x4426, o23x7298, o23x7292, o23x7422, o23x7653,
   o23x4294, o23x7532, o23x4824, o23x7639, o23x7386, o23x4337, o23x4276, o23x4627, o23x7266,
   o23x7631, o23x4846, o23x4847, o23x7797, o23x7301, o23x7661, o23x7606] q23x10f3Part0174
    q23x10f3Part0179 q23x10f3Part0184 q23x10f3Part0189)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0191 : Tree := (.leaf [o23x4084, o23x7312, o23x4112,
    o23x7661])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0192 : Tree := (.leaf [o23x7312,o23x7798,o23x7219])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0193 : Tree := (.leaf [o23x7798,o23x7643,o23x7661])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0194 : Tree := (.leaf [o23x7469,o23x7798])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0195 : Tree := (.split [o23x7257, o23x7611, o23x7311,
    o23x4287, o23x7594, o23x4221, o23x7292, o23x7745,
   o23x4294, o23x7631, o23x7797, o23x4180] q23x10f3Part0191 q23x10f3Part0192 q23x10f3Part0193
    q23x10f3Part0194)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0196 : Tree := (.leaf [o23x7215, o23x7312, o23x7643,
    o23x4228, o23x7302])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0197 : Tree := (.leaf
    [o23x7215,o23x7312,o23x7282,o23x7643,o23x4228,o23x7293,o23x7302])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0198 : Tree := (.leaf
    [o23x7215,o23x4768,o23x7643,o23x7503,o23x7293,o23x7302])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0199 : Tree := (.leaf [o23x7643,o23x7797,o23x4644])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0200 : Tree := (.split [o23x7257, o23x4548, o23x7473,
    o23x7311, o23x4287, o23x4334, o23x7262, o23x7631,
   o23x4180] q23x10f3Part0196 q23x10f3Part0197 q23x10f3Part0198 q23x10f3Part0199)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0201 : Tree := (.leaf [o23x7257, o23x7311, o23x7594,
    o23x7631, o23x7661])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0202 : Tree := (.leaf [o23x4178,o23x7257,o23x7311,o23x7503])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0203 : Tree := (.leaf [o23x7469])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0204 : Tree := (.leaf [o23x7469,o23x4481])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0205 : Tree := (.split [o23x4418, o23x7611, o23x7473,
    o23x4287, o23x4334, o23x7512, o23x7643, o23x4665,
   o23x7797, o23x4180, o23x7540] q23x10f3Part0201 q23x10f3Part0202 q23x10f3Part0203
    q23x10f3Part0204)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0206 : Tree := (.leaf [o23x7257,o23x4294])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0207 : Tree := (.leaf [o23x7257,o23x4294])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0208 : Tree := (.leaf [o23x4418])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0209 : Tree := (.leaf [o23x4418])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0210 : Tree := (.split
    [o23x7469,o23x7798,o23x4287,o23x7631,o23x7540,o23x4544] q23x10f3Part0206 q23x10f3Part0207
    q23x10f3Part0208 q23x10f3Part0209)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0211 : Tree := (.split [o23x4547, o23x4273, o23x4514,
    o23x7604, o23x4468, o23x7482, o23x4407, o23x7241,
   o23x7291, o23x7298, o23x4223, o23x7653, o23x7281, o23x4430, o23x4824, o23x7597, o23x7639,
   o23x7386, o23x4556, o23x7322, o23x7263, o23x7385, o23x4276, o23x7515, o23x7382, o23x7266,
   o23x7383, o23x7683, o23x4846, o23x4830, o23x4146, o23x7301, o23x7518, o23x4923, o23x7774]
    q23x10f3Part0195 q23x10f3Part0200 q23x10f3Part0205 q23x10f3Part0210)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0212 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0213 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0214 : Tree := (.split [o23x4268, o23x7470, o23x7474,
    o23x4389, o23x4469, o23x7608, o23x4579, o23x7307,
   o23x4385, o23x4411, o23x7329, o23x7530, o23x4144, o23x7335, o23x7407, o23x4433, o23x4878,
   o23x7714, o23x4534, o23x7404, o23x4254, o23x7649, o23x7779, o23x4557, o23x7484, o23x4279,
   o23x7659, o23x4558, o23x4571, o23x7485, o23x7646, o23x4841, o23x7651, o23x4613, o23x7796,
   o23x4300, o23x7613, o23x4843, o23x7624, o23x4565, o23x7332] q23x10f3Part0190 q23x10f3Part0211
    q23x10f3Part0212 q23x10f3Part0213)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0215 : Tree := (.leaf [o23x4015, o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0216 : Tree := (.leaf [o23x4217,o23x4371])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0217 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0218 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0219 : Tree := (.split [o23x4540, o23x4514, o23x4167,
   o23x4216, o23x7294] q23x10f3Part0215 q23x10f3Part0216 q23x10f3Part0217 q23x10f3Part0218)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0220 : Tree := (.leaf [o23x4540,o23x7294])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0221 : Tree := (.leaf [o23x4873,o23x4253])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0222 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0223 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0224 : Tree := (.split [o23x4162,o23x4514,o23x4216,o23x4371]
    q23x10f3Part0220 q23x10f3Part0221 q23x10f3Part0222 q23x10f3Part0223)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0225 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0226 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0227 : Tree := (.split [o23x4416, o23x4285, o23x4286,
    o23x4784, o23x7477, o23x4618, o23x7225,
   o23x7402, o23x7209, o23x7254, o23x7422, o23x4112, o23x7626, o23x7454, o23x4391, o23x7399,
   o23x7592, o23x7596, o23x4867, o23x7597, o23x4157, o23x4868, o23x4412, o23x7649, o23x7799,
   o23x7641, o23x4844, o23x4401, o23x7800, o23x4565] q23x10f3Part0219 q23x10f3Part0224
    q23x10f3Part0225 q23x10f3Part0226)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0228 : Tree := (.leaf [o23x4217, o23x4416])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0229 : Tree := (.leaf [o23x4217,o23x4407,o23x7277])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0230 : Tree := (.leaf [o23x4416,o23x4469,o23x7649])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0231 : Tree := (.leaf [o23x4540,o23x4416])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0232 : Tree := (.split [o23x4162, o23x7477, o23x4618,
    o23x7225, o23x7209, o23x4216, o23x4867,
   o23x4868, o23x4878, o23x7607, o23x7331] q23x10f3Part0228 q23x10f3Part0229 q23x10f3Part0230
    q23x10f3Part0231)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0233 : Tree := (.leaf [o23x7209, o23x7510, o23x4212,
   o23x4686])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0234 : Tree := (.leaf
    [o23x7209,o23x4212,o23x7653,o23x7465,o23x4686])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0235 : Tree := (.leaf [o23x7510,o23x7653,o23x7513])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0236 : Tree := (.leaf [o23x7209,o23x7510,o23x7716,o23x4544])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0237 : Tree := (.split [o23x4162, o23x4084, o23x4389,
    o23x4618, o23x7225, o23x4469, o23x4221, o23x4407,
   o23x4878, o23x7649, o23x7799, o23x4846, o23x7331] q23x10f3Part0233 q23x10f3Part0234
    q23x10f3Part0235 q23x10f3Part0236)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0238 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0239 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0240 : Tree := (.split [o23x4268, o23x7470, o23x7611,
    o23x4514, o23x7594, o23x7608, o23x4112, o23x7626,
   o23x4391, o23x4433, o23x7532, o23x7596, o23x7639, o23x7404, o23x4254, o23x7792, o23x7266,
   o23x7662, o23x4571, o23x4873, o23x4847, o23x4576, o23x4300, o23x7618, o23x7624, o23x4565,
   o23x4148] q23x10f3Part0232 q23x10f3Part0237 q23x10f3Part0238 q23x10f3Part0239)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0241 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0242 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0243 : Tree := (.split [o23x4547, o23x7423, o23x7311,
    o23x7230, o23x7630, o23x4426, o23x4579, o23x4411,
   o23x7412, o23x7529, o23x7530, o23x7531, o23x4625, o23x7645, o23x4164, o23x4390, o23x7635,
   o23x4808, o23x7659, o23x4862, o23x7631, o23x7636, o23x4653, o23x4864, o23x7420, o23x4292,
   o23x7616, o23x7629, o23x7660, o23x4456, o23x4848, o23x7661, o23x7539, o23x4866, o23x7332,
   o23x7541] q23x10f3Part0227 q23x10f3Part0240 q23x10f3Part0241 q23x10f3Part0242)
/-- Generated certificate helper. -/
noncomputable def q23x10f3Part0244 : Tree := (.split [] q23x10f3Part0084
    q23x10f3Part0169 q23x10f3Part0214 q23x10f3Part0243)

/-- Generated certificate tree. -/
noncomputable def q23x10f3 : Tree := q23x10f3Part0244
theorem okq23x10f3 : (covered 23 dirs23 (5, 2, 5) (0, -1, 0) (1, 0, 1) q23x10f3 |||
  (sunMask% [
      "4z37/2z28/9z27/3z20/4z91/40000000119z17/800000000020000000c8000000230008100c00",
      "5z33/c1z20/1z49/3z18/1z12/408z30/2z20/2z21/9z35/180000004000010000000084004000",
      "00818z19/8z11/10000000040000001z61/900000004z365/2282z27/2z39/1z136/6084002080",
      "000000008210042z14/201z52/104002z107/21508z18/a8z13/2840042z126/8z74/8z2082/80",
      "400001z10/8z16/2z35/4004z43/8z27/5z22/2a02z11/28080010100002z149/42z13/4000000",
      "8z10/2z11/6z12/8z26/1z28/400000000c0000001z86/404z20/23200000000040000000001z5",
      "3/10000408z128/20000004z13/2z214/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
