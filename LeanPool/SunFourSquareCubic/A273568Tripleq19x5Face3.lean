/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x5 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x5f3` for the tripleq19x5face3 case. -/
noncomputable def q19x5f3_part_0000 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0001 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0002 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0003 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0004 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0005 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0006 : Tree := (.leaf [o19x4447])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0007 : Tree := (.leaf [o19x3194])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0008 : Tree := (.split [o19x2750, o19x2877, o19x4400,
    o19x2766, o19x4572, o19x4573, o19x2709, o19x4574] q19x5f3_part_0004 q19x5f3_part_0005
    q19x5f3_part_0006 q19x5f3_part_0007)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0009 : Tree := (.leaf [o19x3194])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0010 : Tree := (.leaf [o19x2693])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0011 : Tree := (.leaf [o19x2693])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0012 : Tree := (.leaf [o19x2693])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0013 : Tree := (.split [o19x4334, o19x4400, o19x4572,
    o19x4434, o19x4575, o19x4576, o19x4577, o19x4574,
   o19x4298] q19x5f3_part_0009 q19x5f3_part_0010 q19x5f3_part_0011 q19x5f3_part_0012)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0014 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0015 : Tree := (.leaf [o19x4572,o19x4574])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0016 : Tree := (.leaf [o19x4374,o19x3196,o19x4572,o19x4574])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0017 : Tree := (.leaf [o19x2976,o19x4374,o19x3196])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0018 : Tree := (.split
    [o19x2877,o19x4334,o19x4400,o19x2830,o19x3194,o19x4434,o19x4576] q19x5f3_part_0014
    q19x5f3_part_0015 q19x5f3_part_0016 q19x5f3_part_0017)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0019 : Tree := (.split [o19x4411, o19x4396, o19x4433,
    o19x2885, o19x4267, o19x4271, o19x2699, o19x4238,
   o19x4371, o19x2824, o19x4566, o19x4373, o19x2721, o19x4567, o19x4405, o19x4568, o19x3335,
   o19x4407, o19x2965, o19x3203, o19x4287, o19x2783, o19x4569, o19x2855, o19x4570, o19x4571]
    q19x5f3_part_0003 q19x5f3_part_0008 q19x5f3_part_0013 q19x5f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0020 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0021 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0022 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0023 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0024 : Tree := (.leaf [o19x4407,o19x4576,o19x2855])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0025 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0026 : Tree := (.split [o19x4396, o19x4433, o19x4334,
    o19x4400, o19x4271, o19x4238, o19x2824, o19x2721,
   o19x2976, o19x4374, o19x2830, o19x4580, o19x4434, o19x2783, o19x4571] q19x5f3_part_0022
    q19x5f3_part_0023 q19x5f3_part_0024 q19x5f3_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0027 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0028 : Tree := (.split [o19x4411, o19x2885, o19x4235,
    o19x4267, o19x2699, o19x4371, o19x4472, o19x4566,
   o19x4373, o19x4578, o19x2900, o19x3196, o19x3194, o19x3201, o19x4414, o19x4579, o19x4573,
   o19x3216, o19x3248, o19x3203, o19x3205, o19x4570] q19x5f3_part_0020 q19x5f3_part_0021
    q19x5f3_part_0026 q19x5f3_part_0027)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0029 : Tree := (.split [o19x2875, o19x4399, o19x2740,
    o19x4268, o19x4236, o19x2664, o19x4557, o19x2773,
   o19x2892, o19x2632, o19x4239, o19x2659, o19x4385, o19x3230, o19x3171, o19x4558, o19x4559,
   o19x3172, o19x2681, o19x4274, o19x2902, o19x4560, o19x4561, o19x4562, o19x2671, o19x4563,
   o19x2904, o19x4564, o19x3178, o19x4565, o19x3181, o19x3183, o19x3184] q19x5f3_part_0001
    q19x5f3_part_0002 q19x5f3_part_0019 q19x5f3_part_0028)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0030 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0031 : Tree := (.leaf [o19x2699,o19x2824,o19x4576])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0032 : Tree := (.leaf
    [o19x2792,o19x3218,o19x2824,o19x4421,o19x2855])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0033 : Tree := (.leaf
    [o19x2792,o19x3218,o19x4421,o19x2855,o19x4586])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0034 : Tree := (.split [o19x4464, o19x4254, o19x4267,
    o19x4236, o19x4391, o19x2948,
   o19x4371, o19x4397, o19x2976, o19x4422, o19x3172, o19x2681, o19x4454, o19x4562, o19x3238,
   o19x4565] q19x5f3_part_0030 q19x5f3_part_0031 q19x5f3_part_0032 q19x5f3_part_0033)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0035 : Tree := (.leaf [o19x2699,
   o19x4238, o19x4397, o19x3238, o19x2783])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0036 : Tree := (.leaf
    [o19x2699,o19x4238,o19x2721,o19x2783,o19x2855])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0037 : Tree := (.leaf
    [o19x2792,o19x3218,o19x2699,o19x4377,o19x2855])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0038 : Tree := (.leaf
    [o19x2792,o19x3218,o19x4397,o19x4416,o19x2855])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0039 : Tree := (.split [o19x4464, o19x2889, o19x4433,
    o19x4267, o19x4371, o19x2824, o19x2976, o19x4422,
   o19x3172, o19x2681, o19x4274, o19x3353, o19x4562, o19x4565, o19x4576] q19x5f3_part_0035
    q19x5f3_part_0036 q19x5f3_part_0037 q19x5f3_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0040 : Tree := (.leaf [o19x4315, o19x2976, o19x4422,
    o19x3353])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0041 : Tree := (.leaf [o19x4422,o19x3353,o19x4435])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0042 : Tree := (.leaf [o19x4315,o19x2840,o19x3353,o19x4341])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0043 : Tree := (.leaf [o19x4315,o19x2976,o19x4422])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0044 : Tree := (.split [o19x4464, o19x2889, o19x2792,
    o19x4391, o19x3218, o19x4401, o19x4371, o19x2824,
   o19x4397, o19x4421, o19x3172, o19x2681, o19x4274, o19x4377, o19x4587, o19x4416, o19x4588,
   o19x4589, o19x2855] q19x5f3_part_0040 q19x5f3_part_0041 q19x5f3_part_0042 q19x5f3_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0045 : Tree := (.leaf [o19x2627, o19x4254, o19x2681,
    o19x4591])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0046 : Tree := (.leaf
    [o19x2889,o19x4401,o19x4371,o19x3172,o19x4274])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0047 : Tree := (.leaf
    [o19x4315,o19x2889,o19x4371,o19x3172,o19x4377,o19x4592,o19x4593])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0048 : Tree := (.leaf [o19x2627,o19x4377,o19x4593,o19x4591])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0049 : Tree := (.split [o19x4464, o19x2792, o19x2948,
    o19x3218, o19x2824, o19x4397, o19x2942, o19x4590,
   o19x2976, o19x4421, o19x4422, o19x4454, o19x4587, o19x4416, o19x4589, o19x2855, o19x3239,
   o19x4586] q19x5f3_part_0045 q19x5f3_part_0046 q19x5f3_part_0047 q19x5f3_part_0048)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0050 : Tree := (.split [o19x4235,
   o19x4334, o19x2891, o19x2773, o19x2632, o19x2962, o19x2659, o19x4240, o19x4439, o19x3171,
   o19x4374, o19x3214, o19x3196, o19x4560, o19x3194, o19x3201, o19x4417, o19x4405, o19x2904,
   o19x4564, o19x4579, o19x3178, o19x4344, o19x3216, o19x3248, o19x3203, o19x4434, o19x3183,
   o19x4463, o19x4570] q19x5f3_part_0034 q19x5f3_part_0039 q19x5f3_part_0044 q19x5f3_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0051 : Tree := (.leaf [o19x2877,
   o19x2699, o19x4422])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0052 : Tree := (.leaf
    [o19x2693,o19x2699,o19x4422,o19x4377,o19x4568])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0053 : Tree := (.leaf [o19x2693,o19x3212,o19x4377])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0054 : Tree := (.leaf
    [o19x2792,o19x2699,o19x3212,o19x4422,o19x4377,o19x4574])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0055 : Tree := (.split [o19x2661, o19x2632, o19x4238,
    o19x2721, o19x4374,
   o19x3196, o19x4595, o19x3194, o19x4562, o19x4565, o19x2783, o19x3183] q19x5f3_part_0051
    q19x5f3_part_0052 q19x5f3_part_0053 q19x5f3_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0056 : Tree := (.leaf [o19x4271, o19x2699, o19x4238])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0057 : Tree := (.leaf [o19x4271,o19x2699,o19x4238])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0058 : Tree := (.leaf [o19x2750])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0059 : Tree := (.leaf [o19x4238])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0060 : Tree := (.split [o19x2693, o19x2661, o19x2721,
    o19x4284, o19x4377, o19x4572, o19x4562, o19x4568,
   o19x3327, o19x4596, o19x2783, o19x3183, o19x4574] q19x5f3_part_0056 q19x5f3_part_0057
    q19x5f3_part_0058 q19x5f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0061 : Tree := (.leaf [o19x2661, o19x4568, o19x4597])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0062 : Tree := (.leaf [o19x2661,o19x4568])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0063 : Tree := (.leaf [o19x2573,o19x3356,o19x2683])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0064 : Tree := (.leaf [o19x2841])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0065 : Tree := (.split [o19x2693, o19x2750, o19x4301,
    o19x2792, o19x2721, o19x4374, o19x4403, o19x4377,
   o19x4465] q19x5f3_part_0061 q19x5f3_part_0062 q19x5f3_part_0063 q19x5f3_part_0064)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0066 : Tree := (.leaf [o19x2661, o19x2721, o19x4417])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0067 : Tree := (.leaf [o19x2693,o19x2661,o19x2721])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0068 : Tree := (.leaf [o19x4598,o19x4435])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0069 : Tree := (.leaf [o19x4315,o19x4397,o19x4416,o19x4417])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0070 : Tree := (.split [o19x4301, o19x2792, o19x3212,
    o19x2962, o19x4374, o19x4403, o19x4377, o19x2840,
   o19x4341, o19x3350, o19x3183] q19x5f3_part_0066 q19x5f3_part_0067 q19x5f3_part_0068
    q19x5f3_part_0069)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0071 : Tree := (.split [o19x2889, o19x4433, o19x4334,
    o19x2891, o19x2628, o19x4371, o19x2824, o19x2659,
   o19x4240, o19x4439, o19x4594, o19x3172, o19x2681, o19x3214, o19x4560, o19x3353, o19x4405,
   o19x2904, o19x4420, o19x4564, o19x4579, o19x3178, o19x3203, o19x4434, o19x3184, o19x4576,
   o19x2855, o19x2685, o19x4570] q19x5f3_part_0055 q19x5f3_part_0060 q19x5f3_part_0065
    q19x5f3_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0072 : Tree := (.leaf [o19x4397, o19x4416,
   o19x4417])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0074 : Tree := (.leaf [o19x2816,o19x4416,o19x4417])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0075 : Tree := (.leaf [o19x2816,o19x4416,o19x4417])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0076 : Tree := (.split [o19x4315,
   o19x3212, o19x3172, o19x4600, o19x4564, o19x3178, o19x2848] q19x5f3_part_0072 q19x5f3_part_0073
    q19x5f3_part_0074 q19x5f3_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0078 : Tree := (.leaf [o19x2578,o19x2683])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0079 : Tree := (.leaf [o19x2816,o19x4315])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0080 : Tree := (.leaf [o19x2816,o19x4315])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0081 : Tree := (.split
    [o19x2693,o19x4372,o19x3172,o19x2681,o19x4560,o19x4598] q19x5f3_part_0077 q19x5f3_part_0078
    q19x5f3_part_0079 q19x5f3_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0082 : Tree := (.leaf [o19x3172,o19x4600])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0083 : Tree := (.leaf [o19x3172,o19x4600,o19x4598])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0084 : Tree := (.leaf [o19x4600,o19x3099])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0085 : Tree := (.leaf [o19x4416,o19x4417])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0086 : Tree := (.split
    [o19x2693,o19x2816,o19x4315,o19x4412,o19x4372] q19x5f3_part_0082 q19x5f3_part_0083
    q19x5f3_part_0084 q19x5f3_part_0085)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0087 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0088 : Tree := (.leaf [o19x4600])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0090 : Tree := (.leaf [o19x3218])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0091 : Tree := (.split
    [o19x2816,o19x4315,o19x4372,o19x4416,o19x4417] q19x5f3_part_0087 q19x5f3_part_0088
    q19x5f3_part_0089 q19x5f3_part_0090)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0092 : Tree := (.split [o19x2750, o19x2889, o19x4433,
    o19x4301, o19x2792, o19x2891, o19x4401, o19x4371,
   o19x2824, o19x2962, o19x2826, o19x4402, o19x3112, o19x4374, o19x4375, o19x4403, o19x2831,
   o19x4377, o19x2840, o19x2669, o19x2841, o19x4599, o19x3353, o19x3319, o19x4405, o19x2904,
   o19x4363, o19x3350, o19x3203, o19x4434, o19x4576, o19x2685, o19x4570] q19x5f3_part_0076
    q19x5f3_part_0081 q19x5f3_part_0086 q19x5f3_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0093 : Tree := (.leaf [o19x2859, o19x2627, o19x3330,
    o19x2948])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0094 : Tree := (.leaf
    [o19x2889,o19x4371,o19x2659,o19x4600,o19x2904])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0095 : Tree := (.leaf [o19x2859,o19x2627,o19x3330,o19x2840])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0096 : Tree := (.leaf [o19x2859,o19x2627,o19x3330,o19x2948])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0097 : Tree := (.split [o19x2632, o19x4319, o19x2829,
    o19x2976,
   o19x4422, o19x4454, o19x3196, o19x3194, o19x4579, o19x3178, o19x3248, o19x3183, o19x4463,
   o19x4604, o19x3239] q19x5f3_part_0093 q19x5f3_part_0094 q19x5f3_part_0095 q19x5f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0098 : Tree := (.leaf [o19x4391, o19x2632, o19x4319,
    o19x4422,
   o19x4600])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0099 : Tree := (.leaf
    [o19x4301,o19x2632,o19x3214,o19x4274,o19x3353])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0100 : Tree := (.leaf [o19x2816,o19x2750,o19x4301,o19x4600])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0101 : Tree := (.leaf
    [o19x2632,o19x4319,o19x4341,o19x3248,o19x4604])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0102 : Tree := (.split [o19x2889, o19x4401, o19x4371,
    o19x2659, o19x2840, o19x2904, o19x4579, o19x3178,
   o19x2851, o19x3183, o19x4463, o19x3229] q19x5f3_part_0098 q19x5f3_part_0099 q19x5f3_part_0100
    q19x5f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0103 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0104 : Tree := (.leaf [o19x4401,o19x2659])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0105 : Tree := (.leaf [o19x2859,o19x4401,o19x4372])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0106 : Tree := (.leaf [o19x2859,o19x4372])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0107 : Tree := (.split
    [o19x2915,o19x2816,o19x2750,o19x2889,o19x2840,o19x2851] q19x5f3_part_0103 q19x5f3_part_0104
    q19x5f3_part_0105 q19x5f3_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0108 : Tree := (.leaf
    [o19x2859,o19x2915,o19x2816,o19x2627,o19x3330,o19x2840,o19x3194,o19x4605])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0109 : Tree := (.split [o19x4315, o19x4464, o19x4235,
    o19x4334, o19x2792, o19x2891, o19x3218, o19x2824,
   o19x4397, o19x2962, o19x4590, o19x4374, o19x4601, o19x4421, o19x4377, o19x4416, o19x3201,
   o19x4417, o19x3350, o19x4592, o19x4602, o19x4329, o19x4588, o19x4603, o19x4344, o19x3203,
   o19x3204, o19x2855, o19x2685, o19x2856] q19x5f3_part_0097 q19x5f3_part_0102 q19x5f3_part_0107
    q19x5f3_part_0108)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0110 : Tree := (.split [o19x4392, o19x4411, o19x4399,
    o19x4396, o19x2885, o19x4400, o19x2892, o19x4373,
   o19x3230, o19x4558, o19x2899, o19x2830, o19x3208, o19x3237, o19x4581, o19x2640, o19x4414,
   o19x4580, o19x2846, o19x4413, o19x4582, o19x4407, o19x4343, o19x2965, o19x4583, o19x3190,
   o19x3181, o19x3210, o19x3211, o19x4584, o19x4585, o19x4571, o19x4408] q19x5f3_part_0050
    q19x5f3_part_0071 q19x5f3_part_0092 q19x5f3_part_0109)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0113 : Tree := (.leaf [o19x2790])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0114 : Tree := (.leaf [o19x2790])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0115 : Tree := (.split [o19x2601,
   o19x2563, o19x3255, o19x3168, o19x4612, o19x3068, o19x2787] q19x5f3_part_0111 q19x5f3_part_0112
    q19x5f3_part_0113 q19x5f3_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0116 : Tree := (.leaf [o19x2601, o19x2563,
   o19x2790, o19x2740, o19x4612])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0117 : Tree := (.leaf [o19x4392,o19x4399])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0118 : Tree := (.leaf [o19x4392,o19x4399])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0119 : Tree := (.leaf
    [o19x2563,o19x2790,o19x4612,o19x4240,o19x3262])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0120 : Tree := (.split [o19x4335, o19x4395, o19x4237,
    o19x4246, o19x4579, o19x4613] q19x5f3_part_0116 q19x5f3_part_0117 q19x5f3_part_0118
    q19x5f3_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0121 : Tree := (.leaf [o19x2563,
   o19x3262])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0122 : Tree := (.leaf [o19x4392])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0123 : Tree := (.leaf [o19x4392])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0124 : Tree := (.leaf [o19x2915,o19x4373,o19x2832,o19x3262])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0125 : Tree := (.split [o19x2790, o19x4335, o19x4395,
    o19x4240, o19x2965, o19x4350, o19x4613] q19x5f3_part_0121 q19x5f3_part_0122 q19x5f3_part_0123
    q19x5f3_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0126 : Tree := (.leaf [o19x3255,o19x3168,o19x4612])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0127 : Tree := (.leaf [o19x4612])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0128 : Tree := (.leaf [o19x4240,o19x2965])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0129 : Tree := (.leaf [o19x3255,o19x3168,o19x4612])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0130 : Tree := (.split [o19x2563,o19x2954,o19x2790,o19x3068]
    q19x5f3_part_0126 q19x5f3_part_0127 q19x5f3_part_0128 q19x5f3_part_0129)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0131 : Tree := (.split [o19x4469, o19x4411, o19x4289,
    o19x4254, o19x2771, o19x3240, o19x3218, o19x4360,
   o19x4610, o19x4374, o19x2969, o19x2950, o19x4292, o19x2615, o19x3286, o19x3244, o19x4276,
   o19x4565, o19x3216, o19x3249, o19x4480, o19x4611, o19x2786, o19x4586] q19x5f3_part_0115
    q19x5f3_part_0120 q19x5f3_part_0125 q19x5f3_part_0130)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0132 : Tree := (.leaf [o19x2621, o19x4289, o19x4611])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0133 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0134 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0135 : Tree := (.leaf [o19x2792,o19x3218,o19x4586])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0136 : Tree := (.leaf [o19x2621,o19x4237,o19x4615,o19x4593])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0137 : Tree := (.split [o19x4236, o19x4614, o19x2646,
    o19x2776, o19x3214, o19x4562, o19x4564, o19x4611] q19x5f3_part_0133 q19x5f3_part_0134
    q19x5f3_part_0135 q19x5f3_part_0136)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0138 : Tree := (.leaf [o19x4616, o19x4614, o19x2646,
    o19x4610, o19x3356, o19x4615])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0139 : Tree := (.leaf [o19x2681,o19x3214,o19x4564,o19x4434])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0140 : Tree := (.leaf [o19x3214,o19x3356,o19x4434])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0141 : Tree := (.leaf
    [o19x2859,o19x4616,o19x4610,o19x3356,o19x4480])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0142 : Tree := (.split [o19x2792, o19x2773, o19x3218,
    o19x2776, o19x4587, o19x4404, o19x4593, o19x4586] q19x5f3_part_0138 q19x5f3_part_0139
    q19x5f3_part_0140 q19x5f3_part_0141)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0143 : Tree := (.leaf [o19x2621])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0144 : Tree := (.leaf [o19x4469])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0145 : Tree := (.leaf [o19x2859,o19x4593])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0146 : Tree := (.leaf [o19x4469])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0147 : Tree := (.split [o19x2790, o19x4616, o19x4614,
    o19x2646, o19x2820, o19x3218, o19x4360, o19x4610,
   o19x3356, o19x4404, o19x4615] q19x5f3_part_0143 q19x5f3_part_0144 q19x5f3_part_0145
    q19x5f3_part_0146)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0148 : Tree := (.split [o19x4392, o19x4411, o19x4399,
    o19x4254, o19x4240, o19x4373, o19x3171, o19x4374,
   o19x3196, o19x4416, o19x3256, o19x4579, o19x4249, o19x2965, o19x4276, o19x3216, o19x3248,
   o19x4585] q19x5f3_part_0132 q19x5f3_part_0137 q19x5f3_part_0142 q19x5f3_part_0147)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0149 : Tree := (.leaf [o19x4469,
   o19x4360, o19x4615])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0150 : Tree := (.leaf [o19x4411,o19x4360])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0151 : Tree := (.leaf [o19x4411,o19x4617,o19x2846])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0152 : Tree := (.leaf [o19x4469,o19x4360])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0153 : Tree := (.split [o19x4254, o19x4616, o19x4362,
    o19x4311, o19x3248, o19x4480] q19x5f3_part_0149 q19x5f3_part_0150 q19x5f3_part_0151
    q19x5f3_part_0152)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0154 : Tree := (.leaf [o19x4254, o19x2862, o19x2969,
    o19x4579,
   o19x4480])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0155 : Tree := (.leaf [o19x4254,o19x2773,o19x3350,o19x4434])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0156 : Tree := (.leaf [o19x4315,o19x2862,o19x4371])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0157 : Tree := (.leaf
    [o19x4254,o19x2862,o19x2868,o19x2969,o19x3350])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0158 : Tree := (.split [o19x4411, o19x2829, o19x2846,
    o19x3248] q19x5f3_part_0154 q19x5f3_part_0155 q19x5f3_part_0156 q19x5f3_part_0157)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0159 : Tree := (.leaf [o19x2969,
   o19x3288])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0160 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0161 : Tree := (.leaf [o19x3330])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0162 : Tree := (.leaf [o19x2969,o19x3288])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0163 : Tree := (.split [o19x4411, o19x4315, o19x2862,
    o19x2868, o19x2828, o19x2829, o19x2846] q19x5f3_part_0159 q19x5f3_part_0160 q19x5f3_part_0161
    q19x5f3_part_0162)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0164 : Tree := (.leaf [o19x4360])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0165 : Tree := (.leaf [o19x2868,o19x2846])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0166 : Tree := (.leaf [o19x4315,o19x2846])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0167 : Tree := (.leaf [o19x4360,o19x2868])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0168 : Tree := (.split
    [o19x2862,o19x3242,o19x2829,o19x2969,o19x4362,o19x4617,o19x4480] q19x5f3_part_0164
    q19x5f3_part_0165 q19x5f3_part_0166 q19x5f3_part_0167)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0169 : Tree := (.split [o19x4392, o19x2859, o19x4399,
    o19x2792, o19x3218, o19x4304, o19x4319, o19x2826,
   o19x4373, o19x4374, o19x3196, o19x4587, o19x4404, o19x4416, o19x2965, o19x4461, o19x3181]
    q19x5f3_part_0153 q19x5f3_part_0158 q19x5f3_part_0163 q19x5f3_part_0168)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0170 : Tree := (.leaf [o19x4411, o19x3062, o19x4478])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0171 : Tree := (.leaf [o19x4411,o19x3062,o19x4478])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0172 : Tree := (.leaf [o19x4373,o19x4478])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0173 : Tree := (.leaf [o19x4411,o19x4478,o19x3310])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0174 : Tree := (.split [o19x4469, o19x2954, o19x2915,
   o19x4289, o19x3249] q19x5f3_part_0170 q19x5f3_part_0171 q19x5f3_part_0172 q19x5f3_part_0173)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0175 : Tree := (.leaf [o19x4411])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0176 : Tree := (.leaf [o19x4399])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0177 : Tree := (.leaf [o19x4399])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0178 : Tree := (.leaf [o19x2918])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0179 : Tree := (.split
    [o19x4392,o19x4469,o19x4289,o19x4373,o19x4478] q19x5f3_part_0175 q19x5f3_part_0176
    q19x5f3_part_0177 q19x5f3_part_0178)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0180 : Tree := (.leaf [o19x4289])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0181 : Tree := (.leaf [o19x4399])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0182 : Tree := (.leaf [o19x4399])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0183 : Tree := (.leaf [o19x4289])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0184 : Tree := (.split
    [o19x4392,o19x4469,o19x4373,o19x4478,o19x2918] q19x5f3_part_0180 q19x5f3_part_0181
    q19x5f3_part_0182 q19x5f3_part_0183)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0185 : Tree := (.leaf [o19x4315])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0186 : Tree := (.leaf [o19x2918])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0187 : Tree := (.leaf [o19x2952,o19x2918])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0188 : Tree := (.leaf [o19x4315])
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0189 : Tree := (.split
    [o19x4469,o19x2954,o19x2915,o19x4289,o19x4373,o19x4478,o19x3310] q19x5f3_part_0185
    q19x5f3_part_0186 q19x5f3_part_0187 q19x5f3_part_0188)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0190 : Tree := (.split [o19x2859, o19x4254, o19x4335,
    o19x2771, o19x3240, o19x4616, o19x2820, o19x3218,
   o19x4360, o19x4319, o19x2826, o19x4439, o19x4321, o19x4333, o19x4440, o19x2969, o19x4477,
   o19x4388, o19x4456, o19x4351, o19x2615, o19x4404, o19x4362, o19x4617, o19x4311, o19x4343,
   o19x2965, o19x4461, o19x4350, o19x4312, o19x4480] q19x5f3_part_0174 q19x5f3_part_0179
    q19x5f3_part_0184 q19x5f3_part_0189)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0191 : Tree := (.split [o19x2627, o19x4396, o19x4464,
    o19x4317, o19x2885, o19x4235, o19x4334, o19x2948,
   o19x2891, o19x2821, o19x2632, o19x2962, o19x2941, o19x2942, o19x2976, o19x4422, o19x2830,
   o19x4454, o19x4275, o19x4471, o19x4606, o19x4466, o19x3235, o19x4607, o19x3237, o19x4467,
   o19x3194, o19x3201, o19x4414, o19x2845, o19x4602, o19x3238, o19x3178, o19x4608, o19x3203,
   o19x4589, o19x4609, o19x4479, o19x4463, o19x3204, o19x3205, o19x4591, o19x4604, o19x3239]
    q19x5f3_part_0131 q19x5f3_part_0148 q19x5f3_part_0169 q19x5f3_part_0190)
/-- Generated certificate helper. -/
noncomputable def q19x5f3_part_0192 : Tree := (.split [] q19x5f3_part_0000 q19x5f3_part_0029
    q19x5f3_part_0110 q19x5f3_part_0191)

/-- Generated certificate tree. -/
noncomputable def q19x5f3 : Tree := q19x5f3_part_0192
theorem okq19x5f3 : (covered 19 dirs19 (2, 5, 5) (0, -1, 0) (1, 0, 1) q19x5f3 |||
  (sunMask% [
      "580006z462/238000000e001cz421/2z184/4z100/4z207/400000000062000000282000010000",
      "011z23/24c00000008493000091000008z23/1z11/4000004z28/208000000000220041000804z",
      "212/10200000002z27/1z30/8z42/1000080108z23/4z16/1z41/800004z43/4000088z14/1z11",
      "/91z10/44z68/410c0108z17/58000018z28/42z17/8z22/20488122z16/88z62/38z19/c01002",
      "z32/2z46/15000002100000024z230/108000b0006004z25/1z34/4081000000000408z16/2z86",
      "/12000002z11/22z15/8z49/8000a00000008z19/10004z10/2z303/8z39/8z42/1z49/4z13/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
