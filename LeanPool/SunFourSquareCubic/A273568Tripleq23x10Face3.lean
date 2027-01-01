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
noncomputable def q23x10f3_part_0000 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0001 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0002 : Tree := (.leaf [o23x7262])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0003 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0004 : Tree := (.split [o23x4015, o23x4057, o23x4877,
    o23x4575, o23x4239, o23x7606] q23x10f3_part_0000 q23x10f3_part_0001 q23x10f3_part_0002
    q23x10f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0005 : Tree := (.leaf [o23x4027, o23x7328])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0006 : Tree := (.leaf [o23x4221])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0007 : Tree := (.leaf [o23x4221])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0008 : Tree := (.leaf [o23x7606])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0009 : Tree := (.split [o23x7311, o23x4389, o23x7217,
    o23x4407, o23x4224, o23x7262, o23x4169, o23x4254,
   o23x7268, o23x4101, o23x7617, o23x4239] q23x10f3_part_0005 q23x10f3_part_0006 q23x10f3_part_0007
    q23x10f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0010 : Tree := (.leaf [o23x4169])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0011 : Tree := (.leaf [o23x7217,o23x4221])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0012 : Tree := (.leaf [o23x4221])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0013 : Tree := (.leaf [o23x4719,o23x4169])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0014 : Tree := (.split [o23x7311, o23x4389, o23x4407,
    o23x4224, o23x7454, o23x7262, o23x4627, o23x7617,
   o23x4239, o23x4882] q23x10f3_part_0010 q23x10f3_part_0011 q23x10f3_part_0012 q23x10f3_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0015 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0016 : Tree := (.leaf [o23x4239])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0017 : Tree := (.leaf [o23x4719])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0018 : Tree := (.leaf [o23x4719])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0019 : Tree := (.split
    [o23x4015,o23x7262,o23x7607,o23x4575,o23x7606] q23x10f3_part_0015 q23x10f3_part_0016
    q23x10f3_part_0017 q23x10f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0020 : Tree := (.split [o23x4268, o23x3953, o23x4361,
    o23x7477, o23x7176, o23x7604,
    o23x4354, o23x7209, o23x7218, o23x3962, o23x7277, o23x7241, o23x3964, o23x7260, o23x7415,
    o23x4411, o23x7412, o23x7605, o23x4823, o23x7407, o23x4216, o23x7619, o23x7294, o23x7202,
    o23x4539, o23x7613] q23x10f3_part_0004 q23x10f3_part_0009 q23x10f3_part_0014 q23x10f3_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0021 : Tree := (.leaf [o23x7415, o23x7412,
   o23x4169, o23x7754, o23x4101])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0022 : Tree := (.leaf
    [o23x7226,o23x4187,o23x7754,o23x4101,o23x7276])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0023 : Tree := (.leaf
    [o23x4187,o23x7412,o23x7754,o23x4101,o23x4563])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0024 : Tree := (.leaf
    [o23x7415,o23x4411,o23x7412,o23x4625,o23x4169,o23x7613,o23x4575])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0025 : Tree := (.split [o23x7477, o23x7604, o23x7605,
    o23x4216, o23x4859, o23x4242] q23x10f3_part_0021 q23x10f3_part_0022 q23x10f3_part_0023
    q23x10f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0026 : Tree := (.leaf [o23x7605, o23x4216])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0027 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0028 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0029 : Tree := (.leaf [o23x7605,o23x4216,o23x4866])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0030 : Tree := (.split [o23x7312, o23x7226, o23x4187,
    o23x7330, o23x4101, o23x7276, o23x4563, o23x4242] q23x10f3_part_0026 q23x10f3_part_0027
    q23x10f3_part_0028 q23x10f3_part_0029)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0031 : Tree := (.leaf [o23x4216, o23x4816, o23x4627,
   o23x7276])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0032 : Tree := (.leaf
    [o23x4547,o23x7226,o23x7330,o23x7276,o23x4242])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0033 : Tree := (.leaf
    [o23x4547,o23x7611,o23x4878,o23x4627,o23x4844])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0034 : Tree := (.leaf
    [o23x4547,o23x7412,o23x4216,o23x4816,o23x4627,o23x4882,o23x4844])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0035 : Tree := (.split [o23x7312, o23x4187, o23x4101,
    o23x4563, o23x4866] q23x10f3_part_0031 q23x10f3_part_0032 q23x10f3_part_0033 q23x10f3_part_0034)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0036 : Tree := (.leaf [o23x4625])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0037 : Tree := (.leaf [o23x4575])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0038 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0039 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0040 : Tree := (.split [o23x7477, o23x7412, o23x7605,
    o23x4216, o23x4627, o23x7754, o23x7613, o23x7614,
   o23x4882, o23x4844] q23x10f3_part_0036 q23x10f3_part_0037 q23x10f3_part_0038 q23x10f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0041 : Tree := (.split [o23x4268, o23x3953, o23x7311,
    o23x7176, o23x4514, o23x4389, o23x4354, o23x7209,
   o23x4221, o23x7218, o23x4407, o23x7277, o23x7608, o23x7259, o23x3964, o23x7260, o23x7278,
   o23x7279, o23x4269, o23x4224, o23x4294, o23x4033, o23x7183, o23x7324, o23x4134, o23x7353,
   o23x4254, o23x7617, o23x7609, o23x7301, o23x4539, o23x4200, o23x4239, o23x7790]
    q23x10f3_part_0025 q23x10f3_part_0030 q23x10f3_part_0035 q23x10f3_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0042 : Tree := (.leaf [o23x3964,
   o23x7301])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0043 : Tree := (.leaf [o23x4418,o23x7301])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0044 : Tree := (.leaf [o23x4418,o23x4571])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0045 : Tree := (.leaf [o23x7423])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0046 : Tree := (.split [o23x3953, o23x7477, o23x7260,
    o23x4411, o23x7412, o23x7454,
   o23x7605, o23x4625, o23x4033, o23x4216, o23x7324, o23x7619, o23x4882] q23x10f3_part_0042
    q23x10f3_part_0043 q23x10f3_part_0044 q23x10f3_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0047 : Tree := (.leaf [o23x7312, o23x7605, o23x4216,
   o23x4816])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0048 : Tree := (.leaf [o23x7470,o23x7312,o23x4816,o23x4254])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0049 : Tree := (.leaf [o23x7470,o23x7312,o23x4254])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0050 : Tree := (.leaf [o23x7454,o23x4216,o23x4816])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0051 : Tree := (.split [o23x3953, o23x4418, o23x7611,
    o23x7260, o23x7278, o23x7279, o23x4224, o23x4033,
   o23x4878, o23x7324, o23x7353, o23x7609, o23x7301] q23x10f3_part_0047 q23x10f3_part_0048
    q23x10f3_part_0049 q23x10f3_part_0050)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0052 : Tree := (.leaf [o23x7423, o23x4411, o23x7653])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0053 : Tree := (.leaf
    [o23x3953,o23x7312,o23x7653,o23x7333,o23x7417])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0054 : Tree := (.leaf
    [o23x7423,o23x4411,o23x7653,o23x7333,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0055 : Tree := (.leaf [o23x7423,o23x4411])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0056 : Tree := (.split [o23x4418, o23x7470, o23x7611,
    o23x4391, o23x4216, o23x4433, o23x7324, o23x4254,
   o23x4557, o23x4571, o23x7301] q23x10f3_part_0052 q23x10f3_part_0053 q23x10f3_part_0054
    q23x10f3_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0058 : Tree := (.leaf [o23x7470,o23x7324])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0059 : Tree := (.leaf [o23x7470,o23x7324])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0060 : Tree := (.leaf [o23x7470,o23x7792])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0061 : Tree := (.split [o23x7423, o23x7477, o23x7611,
    o23x4411, o23x7626, o23x7454, o23x4391, o23x4216,
   o23x4433, o23x4571] q23x10f3_part_0057 q23x10f3_part_0058 q23x10f3_part_0059 q23x10f3_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0062 : Tree := (.split [o23x4268, o23x4547, o23x7311,
    o23x4514, o23x4389, o23x7209, o23x4221, o23x7218,
   o23x4407, o23x7277, o23x7608, o23x7529, o23x4622, o23x7530, o23x4144, o23x4294, o23x4823,
   o23x4244, o23x4627, o23x4686, o23x7617, o23x7791, o23x7790, o23x4844, o23x7539, o23x4148,
   o23x4866, o23x7541] q23x10f3_part_0046 q23x10f3_part_0051 q23x10f3_part_0056 q23x10f3_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0067 : Tree := (.split [o23x4015, o23x7423, o23x4354,
    o23x4210, o23x7202] q23x10f3_part_0063 q23x10f3_part_0064 q23x10f3_part_0065 q23x10f3_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0068 : Tree := (.leaf [o23x4361, o23x4407, o23x3964,
    o23x4224])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0069 : Tree := (.leaf
    [o23x4389,o23x4221,o23x4407,o23x3964,o23x4224])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0070 : Tree := (.leaf [o23x7423,o23x4221,o23x4407])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0071 : Tree := (.leaf [o23x7423])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0072 : Tree := (.split [o23x7176, o23x4354, o23x7218,
    o23x7277, o23x7241, o23x7260, o23x7531, o23x4033,
   o23x7202, o23x7790] q23x10f3_part_0068 q23x10f3_part_0069 q23x10f3_part_0070 q23x10f3_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0073 : Tree := (.leaf [o23x4361, o23x4354, o23x7241,
    o23x4210,
   o23x7202])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0074 : Tree := (.leaf
    [o23x4221,o23x7218,o23x4407,o23x7277,o23x7260,o23x4033])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0075 : Tree := (.leaf
    [o23x4416,o23x4618,o23x7254,o23x7277,o23x4579])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0076 : Tree := (.leaf
    [o23x4416,o23x4618,o23x7254,o23x4579,o23x7649])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0077 : Tree := (.split [o23x7423, o23x7531, o23x7637,
    o23x7618] q23x10f3_part_0073 q23x10f3_part_0074 q23x10f3_part_0075 q23x10f3_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0078 : Tree := (.leaf [o23x4015,o23x4210])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0079 : Tree := (.leaf [o23x4015,o23x4210,o23x7202])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0080 : Tree := (.leaf [o23x4416])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0081 : Tree := (.leaf [o23x7469])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0082 : Tree := (.split
    [o23x7423,o23x4361,o23x7531,o23x7649,o23x4396] q23x10f3_part_0078 q23x10f3_part_0079
    q23x10f3_part_0080 q23x10f3_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0083 : Tree := (.split [o23x4547, o23x3953, o23x4285,
    o23x7477, o23x7311, o23x4514, o23x7604, o23x7209,
   o23x4411, o23x7412, o23x4112, o23x7529, o23x7454, o23x7262, o23x4823, o23x4625, o23x4216,
   o23x7592, o23x7183, o23x4627, o23x7619, o23x7607, o23x7633, o23x7294, o23x7606]
    q23x10f3_part_0067 q23x10f3_part_0072 q23x10f3_part_0077 q23x10f3_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0084 : Tree := (.split [o23x4217, o23x7256, o23x7214,
    o23x4286, o23x7230, o23x4084, o23x7225,
    o23x7594, o23x7595, o23x4212, o23x7307, o23x4410, o23x7399, o23x7532, o23x7413, o23x4390,
    o23x7598, o23x7404, o23x4807, o23x7240, o23x4665, o23x7266, o23x7731, o23x4809, o23x7401,
    o23x4629, o23x7408, o23x4291, o23x4122, o23x4812, o23x4315, o23x7229, o23x7271, o23x4371,
    o23x4384, o23x4813, o23x7600, o23x7272, o23x7601, o23x4398, o23x7331, o23x4300, o23x7602,
    o23x4401, o23x7603] q23x10f3_part_0020 q23x10f3_part_0041 q23x10f3_part_0062 q23x10f3_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0085 : Tree := (.leaf [o23x3953, o23x7598])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0086 : Tree := (.leaf [o23x7380,o23x7188,o23x7264])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0087 : Tree := (.leaf [o23x7470,o23x7598,o23x7380])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0088 : Tree := (.leaf [o23x3953,o23x7598])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0089 : Tree := (.split [o23x7230, o23x7176, o23x7217,
    o23x7225, o23x4354,
   o23x4133, o23x4120, o23x7183, o23x7532, o23x7263, o23x4390, o23x7330, o23x7271, o23x4242,
   o23x4388, o23x7603] q23x10f3_part_0085 q23x10f3_part_0086 q23x10f3_part_0087 q23x10f3_part_0088)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0090 : Tree := (.leaf [o23x7230, o23x7225, o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0091 : Tree := (.leaf [o23x7734,o23x7291,o23x4033,o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0092 : Tree := (.leaf [o23x4547,o23x7470,o23x7291])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0093 : Tree := (.leaf
    [o23x4547,o23x7470,o23x7225,o23x7291,o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0094 : Tree := (.split [o23x4219, o23x7217, o23x4354,
    o23x7377, o23x7745, o23x4120, o23x7263, o23x7380,
   o23x7188, o23x7264, o23x7271, o23x4242] q23x10f3_part_0090 q23x10f3_part_0091 q23x10f3_part_0092
    q23x10f3_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0095 : Tree := (.leaf [o23x7611, o23x7217, o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0096 : Tree := (.leaf [o23x7217,o23x7188])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0097 : Tree := (.leaf [o23x7611,o23x7381,o23x7606])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0098 : Tree := (.leaf [o23x7611,o23x7273,o23x7606])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0099 : Tree := (.split [o23x4547, o23x7470, o23x4219,
    o23x7291, o23x7530, o23x7745, o23x7263, o23x4833,
   o23x4571] q23x10f3_part_0095 q23x10f3_part_0096 q23x10f3_part_0097 q23x10f3_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0100 : Tree := (.leaf [o23x3953,o23x7263])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0101 : Tree := (.leaf
    [o23x7611,o23x4219,o23x7217,o23x7745,o23x7263,o23x7380])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0102 : Tree := (.leaf
    [o23x7611,o23x4219,o23x7745,o23x7263,o23x4557,o23x4571,o23x7606])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0103 : Tree := (.leaf [o23x3953,o23x4866])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0104 : Tree := (.split
    [o23x4547,o23x7470,o23x7225,o23x4390,o23x7598,o23x7603] q23x10f3_part_0100 q23x10f3_part_0101
    q23x10f3_part_0102 q23x10f3_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0105 : Tree := (.split [o23x4217, o23x7256, o23x4273,
    o23x4084, o23x4514, o23x7312, o23x4389,
   o23x7594, o23x7226, o23x7218, o23x7277, o23x7608, o23x7259, o23x7260, o23x7278, o23x4223,
   o23x7398, o23x4224, o23x7300, o23x7303, o23x4244, o23x4134, o23x7353, o23x4254, o23x7283,
   o23x7192, o23x7284, o23x4686, o23x4146, o23x4050, o23x4300, o23x7791, o23x4200, o23x4239,
   o23x7790, o23x7276, o23x7743] q23x10f3_part_0089 q23x10f3_part_0094 q23x10f3_part_0099
    q23x10f3_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0106 : Tree := (.leaf [o23x7175, o23x4084, o23x7377])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0107 : Tree := (.leaf
    [o23x4547,o23x7175,o23x7293,o23x7505,o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0108 : Tree := (.leaf [o23x4547,o23x7470,o23x7381,o23x7293])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0109 : Tree := (.leaf [o23x4547,o23x7470,o23x4084,o23x7659])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0110 : Tree := (.split [o23x7734, o23x7260,
   o23x7278, o23x4134, o23x7188, o23x7192, o23x4370, o23x7271, o23x4300, o23x4200, o23x7743]
    q23x10f3_part_0106 q23x10f3_part_0107 q23x10f3_part_0108 q23x10f3_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0111 : Tree := (.leaf [o23x3967, o23x7743, o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0112 : Tree := (.leaf [o23x3967,o23x4553,o23x7381])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0113 : Tree := (.leaf [o23x7470,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0114 : Tree := (.leaf [o23x7470,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0115 : Tree := (.split [o23x4547, o23x7175, o23x4305,
    o23x7734, o23x7260, o23x4650, o23x4134, o23x7188,
   o23x7659, o23x7293, o23x7505] q23x10f3_part_0111 q23x10f3_part_0112 q23x10f3_part_0113
    q23x10f3_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0116 : Tree := (.leaf [o23x7260, o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0117 : Tree := (.leaf [o23x7175,o23x7260])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0118 : Tree := (.leaf [o23x7385,o23x7688,o23x7657])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0119 : Tree := (.leaf [o23x7688])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0120 : Tree := (.split [o23x4547, o23x7470, o23x4305,
    o23x7734, o23x7188, o23x7381, o23x4846, o23x7293,
   o23x7505, o23x7744] q23x10f3_part_0116 q23x10f3_part_0117 q23x10f3_part_0118 q23x10f3_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0121 : Tree := (.leaf [o23x4084, o23x4514, o23x7734,
    o23x7278])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0122 : Tree := (.leaf [o23x7734,o23x7188,o23x4846,o23x7293])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0123 : Tree := (.leaf [o23x7734,o23x7188,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0124 : Tree := (.leaf [o23x4084,o23x4514,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0125 : Tree := (.split [o23x4547, o23x7470, o23x7260,
    o23x4134, o23x7381, o23x7659, o23x7192, o23x7505,
   o23x4300] q23x10f3_part_0121 q23x10f3_part_0122 q23x10f3_part_0123 q23x10f3_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0126 : Tree := (.split [o23x4217, o23x7256, o23x4273,
    o23x7312, o23x4219, o23x4389, o23x7217, o23x7226,
   o23x7277, o23x7291, o23x7259, o23x4191, o23x4223, o23x7219, o23x7398, o23x4224, o23x7653,
   o23x7300, o23x4430, o23x7745, o23x4192, o23x4120, o23x7282, o23x7303, o23x4244, o23x7263,
   o23x4254, o23x7380, o23x4833, o23x4074, o23x7405, o23x4228, o23x4686, o23x7793, o23x4922,
   o23x4146, o23x7601, o23x4050, o23x7739, o23x7791, o23x4242] q23x10f3_part_0110 q23x10f3_part_0115
    q23x10f3_part_0120 q23x10f3_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0127 : Tree := (.leaf [o23x4084, o23x4514, o23x4050,
    o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0128 : Tree := (.leaf [o23x4305,o23x4050,o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0129 : Tree := (.leaf [o23x4305,o23x7688,o23x7657])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0130 : Tree := (.leaf
    [o23x7611,o23x4084,o23x4514,o23x4305,o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0131 : Tree := (.split [o23x7226, o23x7218, o23x7277,
    o23x7259, o23x4224, o23x4192, o23x4228, o23x4686,
   o23x7744] q23x10f3_part_0127 q23x10f3_part_0128 q23x10f3_part_0129 q23x10f3_part_0130)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0132 : Tree := (.leaf [o23x7273])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0133 : Tree := (.leaf [o23x7188])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0134 : Tree := (.leaf [o23x7765])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0135 : Tree := (.leaf [o23x7765])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0136 : Tree := (.split [o23x7474, o23x4305, o23x7218,
    o23x7277, o23x4192, o23x7385, o23x7688, o23x4228,
   o23x4686, o23x7293, o23x7744, o23x7657, o23x4148] q23x10f3_part_0132 q23x10f3_part_0133
    q23x10f3_part_0134 q23x10f3_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0137 : Tree := (.leaf [o23x7218])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0138 : Tree := (.leaf [o23x7473,o23x7218])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0139 : Tree := (.leaf [o23x4548,o23x7473,o23x7643])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0140 : Tree := (.leaf [o23x7473,o23x7482,o23x7218])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0141 : Tree := (.split [o23x7474, o23x4468, o23x4305,
    o23x7530, o23x7282, o23x7385, o23x7765, o23x4228,
   o23x7293] q23x10f3_part_0137 q23x10f3_part_0138 q23x10f3_part_0139 q23x10f3_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0142 : Tree := (.leaf [o23x4084,
   o23x7226, o23x7277, o23x7259, o23x4686, o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0143 : Tree := (.leaf
    [o23x7277,o23x7385,o23x7688,o23x4228,o23x4686,o23x4148])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0144 : Tree := (.leaf [o23x4468,o23x7385])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0145 : Tree := (.leaf [o23x4084,o23x4300,o23x4148])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0146 : Tree := (.split [o23x7611, o23x7474, o23x4305,
    o23x7218, o23x7530, o23x7765, o23x7657] q23x10f3_part_0142 q23x10f3_part_0143 q23x10f3_part_0144
    q23x10f3_part_0145)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0147 : Tree := (.split [o23x4547, o23x7215, o23x7470,
    o23x4273, o23x7312, o23x4219, o23x4389, o23x7608,
   o23x7291, o23x7794, o23x4411, o23x4223, o23x7219, o23x7653, o23x7261, o23x4430, o23x7745,
   o23x4553, o23x4650, o23x7322, o23x7263, o23x4878, o23x4254, o23x7380, o23x4557, o23x7659,
   o23x7382, o23x4571, o23x4922, o23x4846, o23x7505, o23x4146, o23x7302, o23x4180, o23x7791]
    q23x10f3_part_0131 q23x10f3_part_0136 q23x10f3_part_0141 q23x10f3_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0148 : Tree := (.leaf [o23x3953, o23x4627, o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0149 : Tree := (.leaf
    [o23x4219,o23x7226,o23x7260,o23x7263,o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0150 : Tree := (.leaf [o23x4219,o23x4627])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0151 : Tree := (.leaf [o23x3953,o23x4418,o23x7529,o23x4627])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0152 : Tree := (.split [o23x4217, o23x7225, o23x7278,
    o23x7398, o23x4224, o23x7627, o23x7353,
   o23x4686, o23x4146, o23x7610, o23x4866] q23x10f3_part_0148 q23x10f3_part_0149 q23x10f3_part_0150
    q23x10f3_part_0151)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0153 : Tree := (.leaf [o23x7226, o23x7260, o23x7278,
    o23x7353, o23x7284, o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0154 : Tree := (.leaf
    [o23x7226,o23x7353,o23x7284,o23x4846,o23x7505])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0155 : Tree := (.leaf
    [o23x7226,o23x4411,o23x7284,o23x4846,o23x7505])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0156 : Tree := (.leaf [o23x4411,o23x7627,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0157 : Tree := (.split [o23x4217, o23x4273, o23x4219,
    o23x7794, o23x7398, o23x4224, o23x7263, o23x7382,
   o23x4686, o23x4146] q23x10f3_part_0153 q23x10f3_part_0154 q23x10f3_part_0155 q23x10f3_part_0156)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0158 : Tree := (.leaf [o23x4866])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0159 : Tree := (.leaf [o23x7505])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0160 : Tree := (.leaf [o23x7484,o23x7661])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0161 : Tree := (.leaf [o23x7484,o23x7661,o23x4866])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0162 : Tree := (.split [o23x7215, o23x4273, o23x7474,
    o23x4219, o23x4411, o23x7745, o23x7263, o23x7382,
   o23x4686, o23x4846, o23x4146] q23x10f3_part_0158 q23x10f3_part_0159 q23x10f3_part_0160
    q23x10f3_part_0161)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0163 : Tree := (.leaf [o23x4418, o23x7209, o23x7278,
    o23x7529, o23x7353])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0164 : Tree := (.leaf [o23x4217,o23x4411,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0165 : Tree := (.leaf
    [o23x4418,o23x4411,o23x7484,o23x7383,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0166 : Tree := (.leaf [o23x7423,o23x7529])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0167 : Tree := (.split [o23x4162, o23x7225, o23x4469,
    o23x4112, o23x7626, o23x7627, o23x4627, o23x7382,
   o23x4838, o23x4686, o23x4866] q23x10f3_part_0163 q23x10f3_part_0164 q23x10f3_part_0165
    q23x10f3_part_0166)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0168 : Tree := (.split [o23x4547, o23x7470, o23x7611,
    o23x4084, o23x4514, o23x7312, o23x4389, o23x7594,
   o23x7218, o23x7277, o23x7608, o23x7653, o23x7530, o23x4144, o23x7300, o23x4430, o23x7532,
   o23x7645, o23x4556, o23x7333, o23x7303, o23x4878, o23x4254, o23x4557, o23x4571, o23x4847,
   o23x4850, o23x4300, o23x7791, o23x7795, o23x7606, o23x7624, o23x4565, o23x4148, o23x4500,
   o23x7417] q23x10f3_part_0152 q23x10f3_part_0157 q23x10f3_part_0162 q23x10f3_part_0167)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0169 : Tree := (.split [o23x4268, o23x7311, o23x4287,
    o23x4221, o23x4407, o23x7241, o23x4212, o23x7279,
   o23x4269, o23x4410, o23x7329, o23x4294, o23x4823, o23x7597, o23x7639, o23x7386, o23x4825,
   o23x7316, o23x4276, o23x7324, o23x4412, o23x7265, o23x7266, o23x7631, o23x4454, o23x7411,
   o23x4392, o23x4101, o23x7617, o23x4830, o23x7609, o23x7623, o23x7301, o23x4562, o23x7321,
   o23x4563] q23x10f3_part_0105 q23x10f3_part_0126 q23x10f3_part_0147 q23x10f3_part_0168)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0170 : Tree := (.leaf [o23x4162, o23x4084, o23x7529,
    o23x4838, o23x4686])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0171 : Tree := (.leaf
    [o23x7257,o23x4084,o23x7513,o23x7383,o23x4838,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0172 : Tree := (.leaf
    [o23x7469,o23x7604,o23x4618,o23x4481,o23x7513,o23x7383])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0173 : Tree := (.leaf
    [o23x4162,o23x7604,o23x4618,o23x7529,o23x7465,o23x7513,o23x4576])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0174 : Tree := (.split [o23x7423,
   o23x7311, o23x7225, o23x4407, o23x4112, o23x7596, o23x4164, o23x4556, o23x4148]
    q23x10f3_part_0170 q23x10f3_part_0171 q23x10f3_part_0172 q23x10f3_part_0173)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0175 : Tree := (.leaf [o23x7469, o23x4084])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0176 : Tree := (.leaf
    [o23x4273,o23x4084,o23x7482,o23x4180,o23x4148])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0177 : Tree := (.leaf [o23x7469,o23x4273,o23x4468])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0178 : Tree := (.leaf [o23x7469,o23x4418])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0179 : Tree := (.split [o23x7257, o23x7311, o23x7312,
    o23x7604, o23x4407, o23x7279, o23x4112, o23x4430,
   o23x7597, o23x4556, o23x7263, o23x7515, o23x7382, o23x7383, o23x4830, o23x4146, o23x7518]
    q23x10f3_part_0175 q23x10f3_part_0176 q23x10f3_part_0177 q23x10f3_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0180 : Tree := (.leaf [o23x4418])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0181 : Tree := (.leaf [o23x7304,o23x7385])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0182 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0183 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0184 : Tree := (.split [o23x7469, o23x7604, o23x4618,
    o23x4468, o23x7482, o23x7645, o23x4481, o23x7513,
   o23x7515, o23x4560, o23x7518, o23x7774, o23x7540] q23x10f3_part_0180 q23x10f3_part_0181
    q23x10f3_part_0182 q23x10f3_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0185 : Tree := (.leaf [o23x7225, o23x4148])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0186 : Tree := (.leaf [o23x4560,o23x7774])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0187 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0188 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0189 : Tree := (.split [o23x7469, o23x7423, o23x7604,
    o23x4618, o23x7482, o23x4481, o23x7513, o23x7675,
   o23x7540] q23x10f3_part_0185 q23x10f3_part_0186 q23x10f3_part_0187 q23x10f3_part_0188)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0190 : Tree := (.split [o23x4547, o23x7611,
   o23x4514, o23x4287, o23x7594, o23x4221, o23x4426, o23x7298, o23x7292, o23x7422, o23x7653,
   o23x4294, o23x7532, o23x4824, o23x7639, o23x7386, o23x4337, o23x4276, o23x4627, o23x7266,
   o23x7631, o23x4846, o23x4847, o23x7797, o23x7301, o23x7661, o23x7606] q23x10f3_part_0174
    q23x10f3_part_0179 q23x10f3_part_0184 q23x10f3_part_0189)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0191 : Tree := (.leaf [o23x4084, o23x7312, o23x4112,
    o23x7661])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0192 : Tree := (.leaf [o23x7312,o23x7798,o23x7219])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0193 : Tree := (.leaf [o23x7798,o23x7643,o23x7661])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0194 : Tree := (.leaf [o23x7469,o23x7798])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0195 : Tree := (.split [o23x7257, o23x7611, o23x7311,
    o23x4287, o23x7594, o23x4221, o23x7292, o23x7745,
   o23x4294, o23x7631, o23x7797, o23x4180] q23x10f3_part_0191 q23x10f3_part_0192 q23x10f3_part_0193
    q23x10f3_part_0194)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0196 : Tree := (.leaf [o23x7215, o23x7312, o23x7643,
    o23x4228, o23x7302])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0197 : Tree := (.leaf
    [o23x7215,o23x7312,o23x7282,o23x7643,o23x4228,o23x7293,o23x7302])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0198 : Tree := (.leaf
    [o23x7215,o23x4768,o23x7643,o23x7503,o23x7293,o23x7302])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0199 : Tree := (.leaf [o23x7643,o23x7797,o23x4644])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0200 : Tree := (.split [o23x7257, o23x4548, o23x7473,
    o23x7311, o23x4287, o23x4334, o23x7262, o23x7631,
   o23x4180] q23x10f3_part_0196 q23x10f3_part_0197 q23x10f3_part_0198 q23x10f3_part_0199)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0201 : Tree := (.leaf [o23x7257, o23x7311, o23x7594,
    o23x7631, o23x7661])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0202 : Tree := (.leaf [o23x4178,o23x7257,o23x7311,o23x7503])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0203 : Tree := (.leaf [o23x7469])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0204 : Tree := (.leaf [o23x7469,o23x4481])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0205 : Tree := (.split [o23x4418, o23x7611, o23x7473,
    o23x4287, o23x4334, o23x7512, o23x7643, o23x4665,
   o23x7797, o23x4180, o23x7540] q23x10f3_part_0201 q23x10f3_part_0202 q23x10f3_part_0203
    q23x10f3_part_0204)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0206 : Tree := (.leaf [o23x7257,o23x4294])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0207 : Tree := (.leaf [o23x7257,o23x4294])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0208 : Tree := (.leaf [o23x4418])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0209 : Tree := (.leaf [o23x4418])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0210 : Tree := (.split
    [o23x7469,o23x7798,o23x4287,o23x7631,o23x7540,o23x4544] q23x10f3_part_0206 q23x10f3_part_0207
    q23x10f3_part_0208 q23x10f3_part_0209)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0211 : Tree := (.split [o23x4547, o23x4273, o23x4514,
    o23x7604, o23x4468, o23x7482, o23x4407, o23x7241,
   o23x7291, o23x7298, o23x4223, o23x7653, o23x7281, o23x4430, o23x4824, o23x7597, o23x7639,
   o23x7386, o23x4556, o23x7322, o23x7263, o23x7385, o23x4276, o23x7515, o23x7382, o23x7266,
   o23x7383, o23x7683, o23x4846, o23x4830, o23x4146, o23x7301, o23x7518, o23x4923, o23x7774]
    q23x10f3_part_0195 q23x10f3_part_0200 q23x10f3_part_0205 q23x10f3_part_0210)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0212 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0213 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0214 : Tree := (.split [o23x4268, o23x7470, o23x7474,
    o23x4389, o23x4469, o23x7608, o23x4579, o23x7307,
   o23x4385, o23x4411, o23x7329, o23x7530, o23x4144, o23x7335, o23x7407, o23x4433, o23x4878,
   o23x7714, o23x4534, o23x7404, o23x4254, o23x7649, o23x7779, o23x4557, o23x7484, o23x4279,
   o23x7659, o23x4558, o23x4571, o23x7485, o23x7646, o23x4841, o23x7651, o23x4613, o23x7796,
   o23x4300, o23x7613, o23x4843, o23x7624, o23x4565, o23x7332] q23x10f3_part_0190 q23x10f3_part_0211
    q23x10f3_part_0212 q23x10f3_part_0213)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0215 : Tree := (.leaf [o23x4015, o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0216 : Tree := (.leaf [o23x4217,o23x4371])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0217 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0218 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0219 : Tree := (.split [o23x4540, o23x4514, o23x4167,
   o23x4216, o23x7294] q23x10f3_part_0215 q23x10f3_part_0216 q23x10f3_part_0217 q23x10f3_part_0218)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0220 : Tree := (.leaf [o23x4540,o23x7294])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0221 : Tree := (.leaf [o23x4873,o23x4253])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0222 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0223 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0224 : Tree := (.split [o23x4162,o23x4514,o23x4216,o23x4371]
    q23x10f3_part_0220 q23x10f3_part_0221 q23x10f3_part_0222 q23x10f3_part_0223)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0225 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0226 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0227 : Tree := (.split [o23x4416, o23x4285, o23x4286,
    o23x4784, o23x7477, o23x4618, o23x7225,
   o23x7402, o23x7209, o23x7254, o23x7422, o23x4112, o23x7626, o23x7454, o23x4391, o23x7399,
   o23x7592, o23x7596, o23x4867, o23x7597, o23x4157, o23x4868, o23x4412, o23x7649, o23x7799,
   o23x7641, o23x4844, o23x4401, o23x7800, o23x4565] q23x10f3_part_0219 q23x10f3_part_0224
    q23x10f3_part_0225 q23x10f3_part_0226)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0228 : Tree := (.leaf [o23x4217, o23x4416])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0229 : Tree := (.leaf [o23x4217,o23x4407,o23x7277])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0230 : Tree := (.leaf [o23x4416,o23x4469,o23x7649])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0231 : Tree := (.leaf [o23x4540,o23x4416])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0232 : Tree := (.split [o23x4162, o23x7477, o23x4618,
    o23x7225, o23x7209, o23x4216, o23x4867,
   o23x4868, o23x4878, o23x7607, o23x7331] q23x10f3_part_0228 q23x10f3_part_0229 q23x10f3_part_0230
    q23x10f3_part_0231)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0233 : Tree := (.leaf [o23x7209, o23x7510, o23x4212,
   o23x4686])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0234 : Tree := (.leaf
    [o23x7209,o23x4212,o23x7653,o23x7465,o23x4686])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0235 : Tree := (.leaf [o23x7510,o23x7653,o23x7513])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0236 : Tree := (.leaf [o23x7209,o23x7510,o23x7716,o23x4544])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0237 : Tree := (.split [o23x4162, o23x4084, o23x4389,
    o23x4618, o23x7225, o23x4469, o23x4221, o23x4407,
   o23x4878, o23x7649, o23x7799, o23x4846, o23x7331] q23x10f3_part_0233 q23x10f3_part_0234
    q23x10f3_part_0235 q23x10f3_part_0236)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0238 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0239 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0240 : Tree := (.split [o23x4268, o23x7470, o23x7611,
    o23x4514, o23x7594, o23x7608, o23x4112, o23x7626,
   o23x4391, o23x4433, o23x7532, o23x7596, o23x7639, o23x7404, o23x4254, o23x7792, o23x7266,
   o23x7662, o23x4571, o23x4873, o23x4847, o23x4576, o23x4300, o23x7618, o23x7624, o23x4565,
   o23x4148] q23x10f3_part_0232 q23x10f3_part_0237 q23x10f3_part_0238 q23x10f3_part_0239)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0241 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0242 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0243 : Tree := (.split [o23x4547, o23x7423, o23x7311,
    o23x7230, o23x7630, o23x4426, o23x4579, o23x4411,
   o23x7412, o23x7529, o23x7530, o23x7531, o23x4625, o23x7645, o23x4164, o23x4390, o23x7635,
   o23x4808, o23x7659, o23x4862, o23x7631, o23x7636, o23x4653, o23x4864, o23x7420, o23x4292,
   o23x7616, o23x7629, o23x7660, o23x4456, o23x4848, o23x7661, o23x7539, o23x4866, o23x7332,
   o23x7541] q23x10f3_part_0227 q23x10f3_part_0240 q23x10f3_part_0241 q23x10f3_part_0242)
/-- Generated certificate helper. -/
noncomputable def q23x10f3_part_0244 : Tree := (.split [] q23x10f3_part_0084
    q23x10f3_part_0169 q23x10f3_part_0214 q23x10f3_part_0243)

/-- Generated certificate tree. -/
noncomputable def q23x10f3 : Tree := q23x10f3_part_0244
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
