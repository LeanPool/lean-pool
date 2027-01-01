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


/-- Subdivision tree `q19x5f1` for the tripleq19x5face1 case. -/
noncomputable def q19x5f1_part_0000 : Tree := (.leaf [o19x4331, o19x2915])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0001 : Tree := (.leaf [o19x4331,o19x2915])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0002 : Tree := (.leaf [o19x4331,o19x2739,o19x2905,o19x2829])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0003 : Tree := (.leaf [o19x4332,o19x2915,o19x2971,o19x4333])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0004 : Tree := (.split [o19x4314, o19x2859, o19x2816,
    o19x4315, o19x2729,
    o19x2762, o19x4316, o19x4317, o19x3092, o19x4318, o19x4319, o19x4320, o19x2980, o19x2827,
    o19x4321, o19x4322, o19x3062, o19x4323, o19x4324, o19x4325, o19x2840, o19x3164, o19x4326,
    o19x4327, o19x4328, o19x4329, o19x2760, o19x4330] q19x5f1_part_0000 q19x5f1_part_0001
    q19x5f1_part_0002 q19x5f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0009 : Tree := (.split [o19x4314, o19x2859, o19x4319,
    o19x4321, o19x4322, o19x3062] q19x5f1_part_0005 q19x5f1_part_0006 q19x5f1_part_0007
    q19x5f1_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0014 : Tree := (.split [o19x4314,o19x2859,o19x4319]
    q19x5f1_part_0010 q19x5f1_part_0011 q19x5f1_part_0012 q19x5f1_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0015 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0016 : Tree := (.leaf [o19x4348,o19x4333,o19x2839])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0017 : Tree := (.leaf [o19x4348,o19x4333,o19x2839])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0018 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0019 : Tree := (.split
    [o19x4314,o19x4346,o19x2827,o19x4321,o19x4347,o19x3063,o19x3136] q19x5f1_part_0015
    q19x5f1_part_0016 q19x5f1_part_0017 q19x5f1_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0020 : Tree := (.leaf [o19x4314])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0021 : Tree := (.leaf [o19x2877,o19x2829,o19x4351])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0022 : Tree := (.leaf [o19x4314])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0023 : Tree := (.leaf [o19x2877,o19x2829,o19x4351])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0024 : Tree := (.split
    [o19x2859,o19x4319,o19x2826,o19x3052,o19x2969,o19x4349,o19x4350] q19x5f1_part_0020
    q19x5f1_part_0021 q19x5f1_part_0022 q19x5f1_part_0023)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0025 : Tree := (.split [o19x4331, o19x2915, o19x2816,
    o19x4315, o19x2762, o19x4317, o19x4334, o19x3344,
   o19x4335, o19x2862, o19x4336, o19x3092, o19x4320, o19x4337, o19x4338, o19x3244, o19x4339,
   o19x4340, o19x4341, o19x4342, o19x3349, o19x2952, o19x2846, o19x4343, o19x4344, o19x2918,
   o19x4345] q19x5f1_part_0009 q19x5f1_part_0014 q19x5f1_part_0019 q19x5f1_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0026 : Tree := (.leaf [o19x4315])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0027 : Tree := (.leaf [o19x4315])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0028 : Tree := (.leaf [o19x3288])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0029 : Tree := (.leaf [o19x4315])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0030 : Tree := (.split [o19x2739, o19x2729, o19x4316,
    o19x4320, o19x4322, o19x3316,
   o19x3164, o19x2760] q19x5f1_part_0026 q19x5f1_part_0027 q19x5f1_part_0028 q19x5f1_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0031 : Tree := (.leaf [o19x2729, o19x2982,
   o19x3062])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0032 : Tree := (.leaf [o19x2915,o19x2982])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0033 : Tree := (.leaf [o19x2982])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0034 : Tree := (.leaf [o19x2915])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0035 : Tree := (.split [o19x4315, o19x4335, o19x4355,
    o19x4356, o19x4357, o19x2918] q19x5f1_part_0031 q19x5f1_part_0032 q19x5f1_part_0033
    q19x5f1_part_0034)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0036 : Tree := (.leaf [o19x2739,
   o19x2729, o19x4359])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0037 : Tree := (.leaf [o19x3062,o19x2874])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0038 : Tree := (.leaf [o19x2739,o19x2729,o19x2760])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0039 : Tree := (.leaf [o19x2739,o19x4315,o19x2729,o19x2760])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0040 : Tree := (.split [o19x2861, o19x4358, o19x2982,
    o19x3316, o19x3104, o19x4357, o19x2918] q19x5f1_part_0036 q19x5f1_part_0037 q19x5f1_part_0038
    q19x5f1_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0041 : Tree := (.leaf [o19x2760])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0045 : Tree := (.split [o19x2915,o19x4315,o19x4316,o19x4322]
    q19x5f1_part_0041 q19x5f1_part_0042 q19x5f1_part_0043 q19x5f1_part_0044)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0046 : Tree := (.split [o19x4314, o19x2859, o19x4331,
    o19x2816, o19x2762, o19x3344, o19x4336, o19x2905,
   o19x3092, o19x4346, o19x3077, o19x2827, o19x4321, o19x4352, o19x3052, o19x2829, o19x4323,
   o19x4324, o19x4340, o19x2840, o19x2841, o19x4327, o19x4353, o19x4354, o19x3130, o19x3101,
   o19x4345, o19x3136] q19x5f1_part_0030 q19x5f1_part_0035 q19x5f1_part_0040 q19x5f1_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0047 : Tree := (.leaf [o19x2816])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0048 : Tree := (.leaf [o19x2816])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0049 : Tree := (.leaf [o19x2816])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0050 : Tree := (.leaf [o19x4366])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0051 : Tree := (.split [o19x4332, o19x2729, o19x4316,
    o19x3092, o19x4365, o19x3062, o19x4327,
   o19x4330] q19x5f1_part_0047 q19x5f1_part_0048 q19x5f1_part_0049 q19x5f1_part_0050)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0052 : Tree := (.leaf [o19x4316, o19x4322,
   o19x4367])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0053 : Tree := (.leaf [o19x4331,o19x4367])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0054 : Tree := (.leaf [o19x4331])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0055 : Tree := (.leaf [o19x4367])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0056 : Tree := (.split [o19x2816, o19x3344, o19x3002,
    o19x2821, o19x4340, o19x4345] q19x5f1_part_0052 q19x5f1_part_0053 q19x5f1_part_0054
    q19x5f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0057 : Tree := (.leaf [o19x4330])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0058 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0059 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0060 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0061 : Tree := (.split [o19x4331,o19x2816,o19x2729,o19x3062]
    q19x5f1_part_0057 q19x5f1_part_0058 q19x5f1_part_0059 q19x5f1_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0062 : Tree := (.leaf [o19x4332,
   o19x4316, o19x3036])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0063 : Tree := (.leaf [o19x4322,o19x4369])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0064 : Tree := (.leaf [o19x4332,o19x2816,o19x4316,o19x4330])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0065 : Tree := (.leaf [o19x4332,o19x4316,o19x4330])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0066 : Tree := (.split [o19x4334, o19x2977, o19x4365,
    o19x4367, o19x2951, o19x4368, o19x4345] q19x5f1_part_0062 q19x5f1_part_0063 q19x5f1_part_0064
    q19x5f1_part_0065)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0067 : Tree := (.split [o19x4314, o19x2859, o19x2915,
    o19x4315, o19x4317, o19x4335, o19x2862, o19x2971,
   o19x4360, o19x4319, o19x4320, o19x2826, o19x4321, o19x4333, o19x3242, o19x4325, o19x4361,
   o19x3293, o19x3225, o19x3164, o19x4362, o19x4363, o19x2952, o19x4328, o19x2918, o19x4350,
   o19x4364] q19x5f1_part_0051 q19x5f1_part_0056 q19x5f1_part_0061 q19x5f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0068 : Tree := (.split [o19x4299, o19x2954, o19x4300,
    o19x2790, o19x4301, o19x4302, o19x2791,
    o19x2792, o19x2793, o19x2794, o19x4303, o19x4304, o19x2870, o19x4305, o19x2800, o19x4306,
    o19x4307, o19x3313, o19x2986, o19x4308, o19x2910, o19x2801, o19x2807, o19x4309, o19x4310,
    o19x4311, o19x4312, o19x4313] q19x5f1_part_0004 q19x5f1_part_0025 q19x5f1_part_0046
    q19x5f1_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0069 : Tree := (.leaf [o19x4317, o19x4390, o19x3156,
    o19x2910, o19x4309])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0070 : Tree := (.leaf [o19x2910,o19x4309,o19x4350,o19x3136])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0071 : Tree := (.leaf
    [o19x2762,o19x4391,o19x2910,o19x4309,o19x3136])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0072 : Tree := (.leaf
    [o19x4317,o19x2887,o19x2910,o19x4309,o19x4350])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0073 : Tree := (.split [o19x4348, o19x2877, o19x3344,
    o19x3122, o19x4335, o19x4387, o19x4388, o19x4389,
   o19x2801, o19x4310] q19x5f1_part_0069 q19x5f1_part_0070 q19x5f1_part_0071 q19x5f1_part_0072)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0074 : Tree := (.leaf [o19x4392,o19x2902,o19x4393])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0075 : Tree := (.leaf [o19x4387, o19x4394, o19x4309,
    o19x4310])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0076 : Tree := (.leaf [o19x2875])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0077 : Tree := (.leaf [o19x2875])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0078 : Tree := (.leaf [o19x2877,o19x4387,o19x4395,o19x4310])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0079 : Tree := (.split [o19x2889, o19x4348, o19x3344,
    o19x3122, o19x4391, o19x2908, o19x4389, o19x2910,
   o19x2801, o19x2911, o19x3136] q19x5f1_part_0075 q19x5f1_part_0076 q19x5f1_part_0077
    q19x5f1_part_0078)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0080 : Tree := (.leaf [o19x3122, o19x3218, o19x2910,
    o19x2801])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0081 : Tree := (.leaf [o19x4392])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0082 : Tree := (.leaf [o19x4348,o19x3122,o19x4395,o19x2801])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0083 : Tree := (.leaf [o19x4392])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0084 : Tree := (.split [o19x4396, o19x2877, o19x4335,
    o19x4387, o19x2887, o19x4397, o19x4388, o19x4309,
   o19x4310, o19x4398, o19x4350] q19x5f1_part_0080 q19x5f1_part_0081 q19x5f1_part_0082
    q19x5f1_part_0083)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0085 : Tree := (.split [o19x4314, o19x2859, o19x4331,
    o19x2915, o19x4334, o19x4301,
   o19x4302, o19x2791, o19x2792, o19x2867, o19x4385, o19x2964, o19x4386, o19x2918, o19x4345]
    q19x5f1_part_0073 q19x5f1_part_0074 q19x5f1_part_0079 q19x5f1_part_0084)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0086 : Tree := (.leaf [o19x4331,
   o19x2915])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0087 : Tree := (.leaf [o19x2693,o19x4331])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0088 : Tree := (.leaf [o19x2693,o19x4331])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0089 : Tree := (.leaf [o19x4331,o19x2915])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0090 : Tree := (.split [o19x4314, o19x2859,
   o19x4348, o19x2877, o19x4409, o19x4410, o19x2942, o19x2964, o19x4386] q19x5f1_part_0086
    q19x5f1_part_0087 q19x5f1_part_0088 q19x5f1_part_0089)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0091 : Tree := (.leaf [o19x4348,o19x2877])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0092 : Tree := (.leaf [o19x4414,o19x3099])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0093 : Tree := (.leaf [o19x4348,o19x3099])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0094 : Tree := (.leaf [o19x2877,o19x4414])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0095 : Tree := (.split
    [o19x2693,o19x4411,o19x4412,o19x3207,o19x3353,o19x4413] q19x5f1_part_0091 q19x5f1_part_0092
    q19x5f1_part_0093 q19x5f1_part_0094)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0096 : Tree := (.leaf [o19x4314,
   o19x4386])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0098 : Tree := (.leaf [o19x4314])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0099 : Tree := (.leaf [o19x4314,o19x4386])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0100 : Tree := (.split [o19x2693, o19x4331, o19x4348,
    o19x3353, o19x3099, o19x4415, o19x3355] q19x5f1_part_0096 q19x5f1_part_0097 q19x5f1_part_0098
    q19x5f1_part_0099)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0101 : Tree := (.leaf [o19x2859,
   o19x2964])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0103 : Tree := (.leaf [o19x2859,o19x2964])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0104 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0105 : Tree := (.split [o19x4411, o19x2915, o19x2877,
    o19x4416, o19x4417, o19x4414, o19x4413] q19x5f1_part_0101 q19x5f1_part_0102 q19x5f1_part_0103
    q19x5f1_part_0104)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0106 : Tree := (.split [o19x4392, o19x4399, o19x2750,
    o19x4396, o19x2889, o19x4400, o19x2891, o19x2892,
   o19x4401, o19x4402, o19x3112, o19x2899, o19x4403, o19x2669, o19x4404, o19x4405, o19x2904,
   o19x3350, o19x4406, o19x4407, o19x3190, o19x2685, o19x4408] q19x5f1_part_0090 q19x5f1_part_0095
    q19x5f1_part_0100 q19x5f1_part_0105)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0107 : Tree := (.leaf [o19x2791,
   o19x4394, o19x2801])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0108 : Tree := (.leaf [o19x4394,o19x3353])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0109 : Tree := (.leaf [o19x2693,o19x2791,o19x4394])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0110 : Tree := (.leaf [o19x2693])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0111 : Tree := (.leaf [o19x2693])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0112 : Tree := (.leaf [o19x2693])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0113 : Tree := (.leaf [o19x2693])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0114 : Tree := (.split [o19x2859,o19x4386] q19x5f1_part_0110
    q19x5f1_part_0111 q19x5f1_part_0112 q19x5f1_part_0113)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0115 : Tree := (.split [o19x2875, o19x4314, o19x4331,
    o19x2750, o19x2889, o19x4348, o19x4418, o19x2892,
   o19x2905, o19x4401, o19x4410, o19x2908, o19x3053, o19x3323, o19x2910, o19x2911, o19x2964,
   o19x4404, o19x4419, o19x2904, o19x4420, o19x3350, o19x3130, o19x4415] q19x5f1_part_0107
    q19x5f1_part_0108 q19x5f1_part_0109 q19x5f1_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0116 : Tree := (.leaf [o19x4302,
   o19x3218, o19x4310])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0117 : Tree := (.leaf [o19x3218,o19x4413])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0118 : Tree := (.leaf [o19x4331])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0119 : Tree := (.leaf [o19x4411])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0120 : Tree := (.leaf [o19x4331])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0121 : Tree := (.leaf [o19x4411])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0122 : Tree := (.split [o19x4314,o19x2964] q19x5f1_part_0118
    q19x5f1_part_0119 q19x5f1_part_0120 q19x5f1_part_0121)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0123 : Tree := (.leaf [o19x4411,o19x4302,o19x3218])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0124 : Tree := (.split [o19x4392, o19x2859, o19x2915,
    o19x4399, o19x4396, o19x2877, o19x4400, o19x3330,
   o19x4409, o19x2891, o19x4397, o19x2942, o19x4421, o19x4422, o19x4404, o19x4362, o19x4416,
   o19x3350, o19x4309, o19x4386, o19x4398, o19x2882, o19x4407, o19x2965] q19x5f1_part_0116
    q19x5f1_part_0117 q19x5f1_part_0122 q19x5f1_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0125 : Tree := (.split [o19x2816, o19x4315, o19x4355,
    o19x2820, o19x2821, o19x4370, o19x4371, o19x2824,
   o19x2962, o19x4319, o19x2826, o19x2827, o19x4372, o19x4373, o19x4333, o19x2828, o19x2829,
   o19x4374, o19x2800, o19x4375, o19x4376, o19x2830, o19x4306, o19x2831, o19x2832, o19x4377,
   o19x2833, o19x4378, o19x4351, o19x2839, o19x2840, o19x4379, o19x2841, o19x4380, o19x4341,
   o19x4381, o19x4382, o19x4363, o19x2845, o19x4328, o19x2846, o19x2848, o19x2853, o19x4383,
   o19x4384, o19x2856] q19x5f1_part_0085 q19x5f1_part_0106 q19x5f1_part_0115 q19x5f1_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0126 : Tree := (.leaf [o19x2859,
   o19x2739, o19x4302, o19x2760])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0127 : Tree := (.leaf
    [o19x4348,o19x4302,o19x4333,o19x4306,o19x3349,o19x2874])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0128 : Tree := (.leaf [o19x4348,o19x4432,o19x3039,o19x2746])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0129 : Tree := (.leaf
    [o19x2859,o19x4302,o19x4305,o19x4323,o19x2874])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0130 : Tree := (.split [o19x2954, o19x4304, o19x4321,
    o19x3063, o19x4312, o19x3071, o19x4431] q19x5f1_part_0126 q19x5f1_part_0127 q19x5f1_part_0128
    q19x5f1_part_0129)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0131 : Tree := (.leaf [o19x2954])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0132 : Tree := (.leaf
    [o19x4263,o19x2826,o19x2828,o19x3116,o19x3084,o19x4436])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0133 : Tree := (.leaf
    [o19x2697,o19x4263,o19x2826,o19x2828,o19x3116,o19x3080,o19x3084])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0134 : Tree := (.leaf [o19x2954,o19x4302,o19x4305])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0135 : Tree := (.split [o19x2889, o19x4433, o19x3032,
    o19x4348, o19x4333, o19x4306, o19x3356, o19x4420,
   o19x2874, o19x4434, o19x4435, o19x2746] q19x5f1_part_0131 q19x5f1_part_0132 q19x5f1_part_0133
    q19x5f1_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0136 : Tree := (.leaf [o19x2697, o19x4263])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0137 : Tree := (.leaf
    [o19x2697,o19x4263,o19x4433,o19x4437,o19x3116,o19x3084])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0138 : Tree := (.leaf [o19x2711,o19x2697,o19x4263,o19x4433])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0139 : Tree := (.leaf [o19x2697,o19x4263,o19x4433])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0140 : Tree := (.split [o19x2954, o19x2889, o19x3032,
    o19x4348, o19x4333, o19x4420, o19x3349, o19x3080,
   o19x4435, o19x2746] q19x5f1_part_0136 q19x5f1_part_0137 q19x5f1_part_0138 q19x5f1_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0141 : Tree := (.leaf [o19x2790])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0142 : Tree := (.leaf [o19x4315,o19x4391,o19x3356,o19x2746])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0143 : Tree := (.leaf [o19x3032])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0144 : Tree := (.leaf [o19x4315,o19x2790,o19x3356])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0145 : Tree := (.split [o19x2954, o19x4348, o19x4302,
    o19x4304, o19x4321, o19x4333, o19x4305, o19x4306,
   o19x3349, o19x2874, o19x4312, o19x4431] q19x5f1_part_0141 q19x5f1_part_0142 q19x5f1_part_0143
    q19x5f1_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0146 : Tree := (.split [o19x4299,
   o19x2816, o19x2791, o19x2792, o19x3344, o19x3162, o19x3330, o19x4394, o19x4356, o19x4303,
   o19x4429, o19x4430, o19x3077, o19x4352, o19x3316, o19x3052, o19x4347, o19x4340, o19x3319,
   o19x2807, o19x4357, o19x4354, o19x4309, o19x3351, o19x2852, o19x2853, o19x3136] q19x5f1_part_0130
    q19x5f1_part_0135 q19x5f1_part_0140 q19x5f1_part_0145)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0147 : Tree := (.leaf [o19x4299, o19x4263, o19x2874])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0148 : Tree := (.leaf [o19x2875,o19x2750,o19x4263,o19x2874])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0149 : Tree := (.leaf [o19x2875,o19x4263])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0150 : Tree := (.leaf [o19x4315,o19x2750,o19x4305,o19x4386])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0151 : Tree := (.split [o19x4429, o19x3077, o19x4352,
    o19x3052, o19x4444, o19x4340,
   o19x4309, o19x3084, o19x4383] q19x5f1_part_0147 q19x5f1_part_0148 q19x5f1_part_0149
    q19x5f1_part_0150)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0152 : Tree := (.leaf [o19x4315,o19x4347])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0153 : Tree := (.leaf [o19x4315,o19x4418])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0154 : Tree := (.leaf [o19x4347,o19x4366])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0155 : Tree := (.leaf [o19x4315,o19x4418])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0156 : Tree := (.split
    [o19x2875,o19x2750,o19x4263,o19x4437,o19x3080,o19x4434] q19x5f1_part_0152 q19x5f1_part_0153
    q19x5f1_part_0154 q19x5f1_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0157 : Tree := (.leaf [o19x3077])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0159 : Tree := (.leaf [o19x3077])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0160 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0161 : Tree := (.split
    [o19x2875,o19x2750,o19x4263,o19x4352,o19x4347,o19x3080,o19x4309] q19x5f1_part_0157
    q19x5f1_part_0158 q19x5f1_part_0159 q19x5f1_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0162 : Tree := (.leaf [o19x4347])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0163 : Tree := (.leaf [o19x4418])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0164 : Tree := (.leaf [o19x4437])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0165 : Tree := (.leaf [o19x2915])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0166 : Tree := (.split
    [o19x2875,o19x4315,o19x2750,o19x4385,o19x4340,o19x4366] q19x5f1_part_0162 q19x5f1_part_0163
    q19x5f1_part_0164 q19x5f1_part_0165)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0167 : Tree := (.split [o19x2816, o19x2889, o19x4433,
    o19x3032, o19x4348, o19x2791, o19x3344, o19x4394,
   o19x4401, o19x4438, o19x2826, o19x4439, o19x4372, o19x4333, o19x2828, o19x4440, o19x4306,
   o19x3148, o19x3116, o19x4441, o19x4442, o19x4420, o19x3349, o19x3351, o19x2852, o19x2746,
   o19x3136, o19x4443] q19x5f1_part_0151 q19x5f1_part_0156 q19x5f1_part_0161 q19x5f1_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0168 : Tree := (.leaf [o19x4280])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0169 : Tree := (.leaf [o19x4280,o19x4444])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0170 : Tree := (.leaf [o19x4280,o19x4444])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0171 : Tree := (.leaf [o19x4280])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0172 : Tree := (.split [o19x2711, o19x4299, o19x2816,
    o19x2697, o19x3162, o19x4448] q19x5f1_part_0168 q19x5f1_part_0169 q19x5f1_part_0170
    q19x5f1_part_0171)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0173 : Tree := (.leaf [o19x2711, o19x4299, o19x2816,
    o19x2697])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0174 : Tree := (.leaf [o19x2875,o19x2711,o19x2750,o19x4439])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0175 : Tree := (.leaf [o19x2875,o19x2711,o19x2697])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0176 : Tree := (.leaf [o19x2875,o19x2711,o19x2816])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0177 : Tree := (.split [o19x4280, o19x4449, o19x2828,
    o19x4440, o19x4377, o19x4448, o19x4444, o19x4450] q19x5f1_part_0173 q19x5f1_part_0174
    q19x5f1_part_0175 q19x5f1_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0178 : Tree := (.leaf
    [o19x2711,o19x4299,o19x2816,o19x2697,o19x4280,o19x3162,o19x2828,o19x4444])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0179 : Tree := (.leaf [o19x2697])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0181 : Tree := (.leaf [o19x2711,o19x2697])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0182 : Tree := (.leaf [o19x2874])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0183 : Tree := (.split
    [o19x4299,o19x2816,o19x2792,o19x3162,o19x4429,o19x2828,o19x4444] q19x5f1_part_0179
    q19x5f1_part_0180 q19x5f1_part_0181 q19x5f1_part_0182)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0184 : Tree := (.split [o19x4263, o19x2889, o19x4433,
    o19x3032, o19x4348, o19x3344, o19x4394, o19x4437,
   o19x4401, o19x4445, o19x4438, o19x4410, o19x2826, o19x3077, o19x3138, o19x4333, o19x4352,
   o19x3052, o19x4347, o19x3153, o19x3148, o19x3116, o19x4441, o19x4340, o19x4446, o19x4420,
   o19x3349, o19x3080, o19x4309, o19x3084, o19x3351, o19x3150, o19x4447, o19x2852, o19x2746,
   o19x3135, o19x3136] q19x5f1_part_0172 q19x5f1_part_0177 q19x5f1_part_0178 q19x5f1_part_0183)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0185 : Tree := (.leaf [o19x2954, o19x2790, o19x4335,
    o19x4321, o19x4352, o19x2853])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0186 : Tree := (.leaf
    [o19x2790,o19x4335,o19x4391,o19x3170,o19x2853])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0187 : Tree := (.leaf
    [o19x2954,o19x3330,o19x4391,o19x4321,o19x4352,o19x2853,o19x2746])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0188 : Tree := (.leaf [o19x2954,o19x2790,o19x4335])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0189 : Tree := (.split [o19x4299, o19x2915,
   o19x3162, o19x4303, o19x3077, o19x3316, o19x4347, o19x4308, o19x3089, o19x2846, o19x3351,
   o19x3136] q19x5f1_part_0185 q19x5f1_part_0186 q19x5f1_part_0187 q19x5f1_part_0188)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0190 : Tree := (.leaf [o19x3316, o19x4347,
   o19x4390, o19x4310, o19x4452])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0191 : Tree := (.leaf [o19x2750,o19x2911,o19x4453])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0192 : Tree := (.leaf [o19x3032,o19x4347,o19x3116])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0193 : Tree := (.leaf [o19x4387,o19x4388,o19x4310,o19x3304])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0194 : Tree := (.split [o19x4265, o19x2915, o19x2889,
    o19x4302, o19x4391, o19x3170, o19x4394, o19x4319,
   o19x2846, o19x3351, o19x2853, o19x4366, o19x4383, o19x3136] q19x5f1_part_0190 q19x5f1_part_0191
    q19x5f1_part_0192 q19x5f1_part_0193)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0195 : Tree := (.leaf [o19x4299, o19x3032, o19x3162,
   o19x4352, o19x3052])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0196 : Tree := (.leaf
    [o19x4265,o19x2915,o19x4302,o19x3052,o19x4444])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0197 : Tree := (.leaf
    [o19x4299,o19x3032,o19x3162,o19x4352,o19x3052,o19x3116,o19x4444,o19x3084])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0198 : Tree := (.leaf [o19x4299,o19x2915])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0199 : Tree := (.split [o19x2889, o19x4433, o19x3170,
    o19x4394, o19x4303, o19x3077, o19x3316, o19x4347,
   o19x4441, o19x3351, o19x2746, o19x4366, o19x3136] q19x5f1_part_0195 q19x5f1_part_0196
    q19x5f1_part_0197 q19x5f1_part_0198)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0200 : Tree := (.leaf [o19x4299, o19x2954, o19x4308])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0201 : Tree := (.leaf [o19x2859,o19x2853,o19x4383,o19x3136])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0202 : Tree := (.leaf [o19x4299,o19x4394,o19x3351,o19x3136])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0203 : Tree := (.leaf [o19x2859,o19x3156])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0204 : Tree := (.split [o19x2915, o19x2790, o19x4302,
    o19x4335, o19x4387, o19x4391, o19x4319, o19x4385,
   o19x4388, o19x4390, o19x4310, o19x2846] q19x5f1_part_0200 q19x5f1_part_0201 q19x5f1_part_0202
    q19x5f1_part_0203)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0205 : Tree := (.split [o19x2816, o19x4315, o19x4348,
    o19x2791, o19x2792, o19x3344, o19x2821, o19x4429,
   o19x2867, o19x3092, o19x2869, o19x4451, o19x4372, o19x4333, o19x2828, o19x4305, o19x4306,
   o19x4340, o19x4420, o19x3349, o19x2807, o19x4309, o19x4386] q19x5f1_part_0189 q19x5f1_part_0194
    q19x5f1_part_0199 q19x5f1_part_0204)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0206 : Tree := (.split [o19x4314, o19x4331, o19x2762,
    o19x2861, o19x4301, o19x2862, o19x4355, o19x2794,
   o19x4336, o19x4346, o19x2827, o19x2829, o19x3323, o19x3146, o19x2832, o19x4389, o19x3144,
   o19x3057, o19x2839, o19x4423, o19x2910, o19x2801, o19x4341, o19x3350, o19x4424, o19x4425,
   o19x4426, o19x3130, o19x3101, o19x4427, o19x4345, o19x4313, o19x4428] q19x5f1_part_0146
    q19x5f1_part_0167 q19x5f1_part_0184 q19x5f1_part_0205)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0207 : Tree := (.leaf [o19x4314,
   o19x4332, o19x2791, o19x4330])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0208 : Tree := (.leaf
    [o19x2877,o19x2791,o19x2829,o19x2800,o19x4343,o19x4369])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0209 : Tree := (.leaf
    [o19x4314,o19x2791,o19x2870,o19x4325,o19x4369])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0210 : Tree := (.leaf [o19x2877,o19x3255,o19x4295,o19x4463])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0211 : Tree := (.split [o19x4299, o19x2794, o19x3052,
    o19x4349, o19x4313, o19x4462, o19x2813] q19x5f1_part_0207 q19x5f1_part_0208 q19x5f1_part_0209
    q19x5f1_part_0210)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0212 : Tree := (.leaf [o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0213 : Tree := (.leaf
    [o19x2627,o19x2962,o19x4373,o19x4466,o19x4467,o19x3204])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0214 : Tree := (.leaf [o19x4299,o19x2791,o19x2870])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0215 : Tree := (.leaf
    [o19x4289,o19x2627,o19x4346,o19x4373,o19x4466,o19x4468,o19x4467])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0216 : Tree := (.split [o19x4396, o19x4464, o19x2885,
    o19x2877, o19x2829, o19x2800, o19x4465, o19x4343,
   o19x2965, o19x4369, o19x3203, o19x2974, o19x4463] q19x5f1_part_0212 q19x5f1_part_0213
    q19x5f1_part_0214 q19x5f1_part_0215)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0217 : Tree := (.leaf [o19x4300])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0218 : Tree := (.leaf [o19x2816,o19x2887,o19x4465,o19x4463])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0219 : Tree := (.leaf [o19x2816,o19x4300,o19x4465])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0220 : Tree := (.leaf [o19x4464])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0221 : Tree := (.split [o19x4299, o19x2877, o19x2791,
    o19x2794, o19x2870, o19x3052, o19x2829, o19x2800,
   o19x4343, o19x4369, o19x4313, o19x2813] q19x5f1_part_0217 q19x5f1_part_0218 q19x5f1_part_0219
    q19x5f1_part_0220)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0222 : Tree := (.leaf [o19x4289, o19x2627])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0223 : Tree := (.leaf
    [o19x4289,o19x2627,o19x2885,o19x2632,o19x4466,o19x4467])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0224 : Tree := (.leaf [o19x4289,o19x2627,o19x2885])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0225 : Tree := (.leaf [o19x4469,o19x4289,o19x2627,o19x2885])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0226 : Tree := (.split [o19x4299, o19x4396, o19x4464,
    o19x2877, o19x2829, o19x4468, o19x4343, o19x2965,
   o19x2974, o19x4463] q19x5f1_part_0222 q19x5f1_part_0223 q19x5f1_part_0224 q19x5f1_part_0225)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0227 : Tree := (.split [o19x2954,
   o19x4315, o19x4301, o19x4302, o19x4335, o19x4459, o19x2793, o19x3002, o19x2949, o19x4418,
   o19x3218, o19x3212, o19x4360, o19x4365, o19x4321, o19x3242, o19x2969, o19x2951, o19x3225,
   o19x2910, o19x3201, o19x2952, o19x4460, o19x4311, o19x4461, o19x4350, o19x4383] q19x5f1_part_0211
    q19x5f1_part_0216 q19x5f1_part_0221 q19x5f1_part_0226)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0228 : Tree := (.leaf [o19x2954, o19x2627, o19x4369])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0229 : Tree := (.leaf [o19x4392,o19x4399,o19x2627,o19x4369])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0230 : Tree := (.leaf [o19x2816,o19x4399,o19x2870,o19x2964])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0231 : Tree := (.leaf [o19x4392,o19x2627])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0232 : Tree := (.split [o19x2949, o19x4360, o19x4321,
    o19x3242, o19x4471, o19x2910,
   o19x4467, o19x2952, o19x2853] q19x5f1_part_0228 q19x5f1_part_0229 q19x5f1_part_0230
    q19x5f1_part_0231)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0233 : Tree := (.leaf [o19x2816,o19x2969])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0234 : Tree := (.leaf [o19x2816,o19x3330])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0235 : Tree := (.leaf [o19x2816,o19x3330])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0236 : Tree := (.leaf [o19x2969,o19x3288])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0237 : Tree := (.split
    [o19x4392,o19x4399,o19x2627,o19x2632,o19x3237,o19x3203] q19x5f1_part_0233 q19x5f1_part_0234
    q19x5f1_part_0235 q19x5f1_part_0236)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0238 : Tree := (.leaf [o19x2969])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0239 : Tree := (.leaf [o19x3330])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0240 : Tree := (.leaf [o19x4331])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0241 : Tree := (.leaf [o19x2632])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0242 : Tree := (.split
    [o19x4392,o19x2816,o19x4399,o19x2867,o19x4379,o19x3288] q19x5f1_part_0238 q19x5f1_part_0239
    q19x5f1_part_0240 q19x5f1_part_0241)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0243 : Tree := (.leaf [o19x4360])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0244 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0246 : Tree := (.leaf [o19x4360])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0247 : Tree := (.split
    [o19x4392,o19x4399,o19x2627,o19x3242,o19x2969,o19x2910,o19x3237] q19x5f1_part_0243
    q19x5f1_part_0244 q19x5f1_part_0245 q19x5f1_part_0246)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0248 : Tree := (.split [o19x4315, o19x4396, o19x4464,
    o19x2885, o19x2877, o19x4302, o19x4335, o19x2891,
   o19x3218, o19x2962, o19x2868, o19x2941, o19x4470, o19x4373, o19x2829, o19x4305, o19x2800,
   o19x4275, o19x4466, o19x2944, o19x2945, o19x3201, o19x4343, o19x2965, o19x4461, o19x4350,
   o19x4463, o19x2924] q19x5f1_part_0232 q19x5f1_part_0237 q19x5f1_part_0242 q19x5f1_part_0247)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0249 : Tree := (.leaf [o19x4299, o19x4300, o19x3344,
    o19x3052, o19x3242, o19x4383])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0250 : Tree := (.leaf
    [o19x4300,o19x3344,o19x4474,o19x2887,o19x4383])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0251 : Tree := (.leaf [o19x4299,o19x4300,o19x3344])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0252 : Tree := (.leaf
    [o19x4299,o19x4418,o19x2887,o19x4321,o19x3242,o19x4463,o19x4383])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0253 : Tree := (.split [o19x2954, o19x4331,
   o19x4459, o19x2793, o19x4360, o19x4365, o19x2969, o19x2986, o19x4341, o19x3201, o19x4473,
   o19x4350] q19x5f1_part_0249 q19x5f1_part_0250 q19x5f1_part_0251 q19x5f1_part_0252)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0254 : Tree := (.leaf [o19x4365, o19x2969,
   o19x3156, o19x2801, o19x3026])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0255 : Tree := (.leaf [o19x4399,o19x3246,o19x4398])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0256 : Tree := (.leaf [o19x3122,o19x4389,o19x2801,o19x4475])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0257 : Tree := (.leaf [o19x4464,o19x2969,o19x4466])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0258 : Tree := (.split [o19x2660, o19x4331, o19x4396,
    o19x2791, o19x4474, o19x2887, o19x3218, o19x2827,
   o19x4341, o19x3201, o19x2853, o19x4350, o19x4383, o19x3288] q19x5f1_part_0254 q19x5f1_part_0255
    q19x5f1_part_0256 q19x5f1_part_0257)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0259 : Tree := (.leaf [o19x4299, o19x2954, o19x2986])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0260 : Tree := (.leaf [o19x4314,o19x2853,o19x4350,o19x4383])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0261 : Tree := (.leaf [o19x4314,o19x4390])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0262 : Tree := (.leaf [o19x2954,o19x3218,o19x3201,o19x4350])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0263 : Tree := (.split [o19x4331, o19x4300, o19x2791,
    o19x3344, o19x3122, o19x2887, o19x2867, o19x2827,
   o19x3156, o19x4389, o19x2801, o19x4341] q19x5f1_part_0259 q19x5f1_part_0260 q19x5f1_part_0261
    q19x5f1_part_0262)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0264 : Tree := (.leaf [o19x2954, o19x4464, o19x4459,
   o19x4321, o19x3242])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0265 : Tree := (.leaf
    [o19x2660,o19x4331,o19x2791,o19x4321,o19x4471])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0266 : Tree := (.leaf [o19x2954,o19x4331])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0267 : Tree := (.leaf
    [o19x2954,o19x4464,o19x4459,o19x4321,o19x3242,o19x4471,o19x4466,o19x4467])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0268 : Tree := (.split [o19x4396, o19x2885, o19x2793,
    o19x4474, o19x3218, o19x4360, o19x4365, o19x2969,
   o19x2945, o19x3201, o19x4350, o19x4463, o19x3288] q19x5f1_part_0264 q19x5f1_part_0265
    q19x5f1_part_0266 q19x5f1_part_0267)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0269 : Tree := (.split [o19x2816, o19x4315, o19x2877,
    o19x4301, o19x4302, o19x4335, o19x4355, o19x2949,
   o19x4472, o19x2962, o19x4385, o19x4320, o19x2870, o19x4373, o19x2829, o19x4305, o19x2800,
   o19x2910, o19x2964, o19x2952, o19x4311, o19x4343, o19x2965] q19x5f1_part_0253 q19x5f1_part_0258
    q19x5f1_part_0263 q19x5f1_part_0268)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0270 : Tree := (.leaf [o19x2771])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0271 : Tree := (.leaf [o19x2771,o19x4471])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0272 : Tree := (.leaf [o19x2771])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0273 : Tree := (.leaf [o19x2771,o19x4471])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0274 : Tree := (.split [o19x4469, o19x2954, o19x4289,
    o19x4315, o19x4459, o19x3285] q19x5f1_part_0270 q19x5f1_part_0271 q19x5f1_part_0272
    q19x5f1_part_0273)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0275 : Tree := (.leaf [o19x4469, o19x2954, o19x4289])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0276 : Tree := (.leaf [o19x4392,o19x4469,o19x4399,o19x2868])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0277 : Tree := (.leaf [o19x4392,o19x4469,o19x4315])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0278 : Tree := (.leaf [o19x4392,o19x4469,o19x4289])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0279 : Tree := (.split [o19x2771, o19x3240, o19x4470,
    o19x4373, o19x2830, o19x4471, o19x3285, o19x3205] q19x5f1_part_0275 q19x5f1_part_0276
    q19x5f1_part_0277 q19x5f1_part_0278)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0280 : Tree := (.leaf [o19x4289])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0281 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0282 : Tree := (.leaf [o19x4369])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0283 : Tree := (.leaf [o19x4469,o19x4289])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0284 : Tree := (.split
    [o19x2954,o19x4315,o19x4301,o19x4459,o19x2949,o19x4373,o19x4471] q19x5f1_part_0280
    q19x5f1_part_0281 q19x5f1_part_0282 q19x5f1_part_0283)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0285 : Tree := (.leaf
    [o19x4469,o19x2954,o19x4289,o19x4315,o19x2771,o19x4459,o19x4373,o19x4471])
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0286 : Tree := (.split [o19x2627, o19x4396, o19x4464,
    o19x2885, o19x2877, o19x4335, o19x2948, o19x2891,
   o19x3218, o19x2632, o19x4360, o19x4346, o19x4476, o19x4320, o19x2942, o19x4321, o19x3242,
   o19x2829, o19x2969, o19x4477, o19x4275, o19x4466, o19x2945, o19x2910, o19x4468, o19x4467,
   o19x3201, o19x2952, o19x4478, o19x4343, o19x2965, o19x4461, o19x3181, o19x4479, o19x4350,
   o19x4463, o19x4480] q19x5f1_part_0274 q19x5f1_part_0279 q19x5f1_part_0284 q19x5f1_part_0285)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0287 : Tree := (.split [o19x2859, o19x2915, o19x4317,
    o19x4334, o19x2792, o19x2862, o19x2821, o19x4336,
   o19x4304, o19x4319, o19x2826, o19x4333, o19x4422, o19x4376, o19x4454, o19x4388, o19x4455,
   o19x4456, o19x4351, o19x2931, o19x4404, o19x4362, o19x2933, o19x4457, o19x4458, o19x4309,
   o19x4310, o19x2846, o19x2918, o19x4312, o19x4364, o19x3310, o19x2939] q19x5f1_part_0227
    q19x5f1_part_0248 q19x5f1_part_0269 q19x5f1_part_0286)
/-- Generated certificate helper. -/
noncomputable def q19x5f1_part_0288 : Tree := (.split [] q19x5f1_part_0068 q19x5f1_part_0125
    q19x5f1_part_0206 q19x5f1_part_0287)

/-- Generated certificate tree. -/
noncomputable def q19x5f1 : Tree := q19x5f1_part_0288
theorem okq19x5f1 : (covered 19 dirs19 (2, 5, 5) (-1, 0, 0) (0, 1, 1) q19x5f1 |||
  (sunMask% [
      "1000000008z12/6z12/4z20/2z28/40000000821000000108z12/2200010000000002z151/4100",
      "0000208z11/82044400088000002z98/83z12/6z18/4z111/24z39/22z15/1z101/20048004z18",
      "/8z18/4009002801000822088000000001z161/11008022201z10/40000001z29/4z16/4z107/9",
      "8z13/600000001z34/1z38/48z31/3z236/4z236/1z111/2e08000000039000030048008z10/4z",
      "31/2z31/1z35/4z49/1z22/1z67/1z38/4001z11/804z19/200004z200/21z28/1004z231/4z41",
      "/4z104/4904800004z33/2z26/102210221z19/200000004z11/4180818z46/22z20/200000004",
      "z97/2084z10/108z17/9z74/5z13/4z27/1020002z32/2044z11/88z20/84000001z65/84z20/4",
      "z11/2z12/4z65/1z38/8z32/8804z11/20100000000404z77/44002z70/4c2z21/6z22/12108z1",
      "9/108400000002000000004z74/10040000000200000000400048z22/4z32/2z14/8z46/402000",
      "00001z69/9004z11/40100000010800000001z36/4z13/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
