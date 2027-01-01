/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x5 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x5f4` for the tripleq17x5face4 case. -/
noncomputable def q17x5f4Part0000 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0001 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0002 : Tree := (.leaf [o17x2512, o17x4098,
   o17x2794, o17x2994])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0003 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0004 : Tree := (.leaf
    [o17x2757,o17x4216,o17x4203,o17x2462,o17x2966])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0005 : Tree := (.leaf [o17x4098,o17x3926])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0006 : Tree := (.leaf
    [o17x2594,o17x2757,o17x4203,o17x2462,o17x2966])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0007 : Tree := (.split [o17x2399,o17x2994,o17x2871,o17x4215]
    q17x5f4Part0003 q17x5f4Part0004 q17x5f4Part0005 q17x5f4Part0006)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0008 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0009 : Tree := (.leaf [o17x2399])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0010 : Tree := (.leaf [o17x2399,o17x2833])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0011 : Tree := (.leaf [o17x3940,o17x2833])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0012 : Tree := (.split [o17x3937, o17x2545, o17x4098,
    o17x2594, o17x4100, o17x3948, o17x3926, o17x3927] q17x5f4Part0008 q17x5f4Part0009
    q17x5f4Part0010 q17x5f4Part0011)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0013 : Tree := (.leaf [o17x2545,o17x3926])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0014 : Tree := (.leaf [o17x4203,o17x2966])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0015 : Tree := (.leaf [o17x2545,o17x3940,o17x3926,o17x3927])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0016 : Tree := (.leaf [o17x2545,o17x3940,o17x4203])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0017 : Tree := (.split
    [o17x4098,o17x2594,o17x2994,o17x2757,o17x2871] q17x5f4Part0013 q17x5f4Part0014
    q17x5f4Part0015 q17x5f4Part0016)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0018 : Tree := (.split [o17x3915, o17x4069, o17x2816,
    o17x3939, o17x4106, o17x2795, o17x4070, o17x4212,
   o17x4071, o17x3944, o17x4107, o17x2514, o17x4213, o17x3895, o17x2818, o17x2782, o17x2523,
   o17x2491, o17x2405, o17x2809, o17x2773, o17x4101, o17x2836, o17x3921, o17x2890, o17x2409,
   o17x2449, o17x4214, o17x4108, o17x4112, o17x2576, o17x4103] q17x5f4Part0002 q17x5f4Part0007
    q17x5f4Part0012 q17x5f4Part0017)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0019 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0020 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0021 : Tree := (.leaf [o17x2594,o17x4212,o17x3944,o17x2912])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0022 : Tree := (.leaf [o17x2377,o17x2594,o17x3944])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0023 : Tree := (.split [o17x3915, o17x2816, o17x2401,
    o17x4107, o17x4146, o17x3895, o17x2782, o17x2523, o17x2405,
   o17x2462, o17x4217, o17x2449, o17x4214, o17x4108] q17x5f4Part0019 q17x5f4Part0020
    q17x5f4Part0021 q17x5f4Part0022)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0024 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0025 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0027 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0028 : Tree := (.split [o17x2377, o17x2342, o17x3915,
    o17x4079, o17x4107, o17x4146, o17x2912, o17x2405,
   o17x2462, o17x4217, o17x4077, o17x2449] q17x5f4Part0024 q17x5f4Part0025 q17x5f4Part0026
    q17x5f4Part0027)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0029 : Tree := (.leaf [o17x2871, o17x2449])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0030 : Tree := (.leaf [o17x2377,o17x2912,o17x2462,o17x2449])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0031 : Tree := (.leaf [o17x2871,o17x3940,o17x2855,o17x2449])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0032 : Tree := (.leaf
    [o17x2377,o17x2717,o17x2871,o17x3940,o17x2855])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0033 : Tree := (.split [o17x2594, o17x3915, o17x2816,
    o17x3944, o17x4107, o17x4213, o17x2818, o17x3948,
   o17x2782, o17x2523, o17x4134, o17x4218] q17x5f4Part0029 q17x5f4Part0030 q17x5f4Part0031
    q17x5f4Part0032)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0034 : Tree := (.leaf [o17x4146, o17x2405, o17x2462,
    o17x4217, o17x2449])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0035 : Tree := (.leaf [o17x3903,o17x2405,o17x2462,o17x4217])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0036 : Tree := (.leaf [o17x3903,o17x2594,o17x3940])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0037 : Tree := (.leaf [o17x3903,o17x3940,o17x2668,o17x2462])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0038 : Tree := (.split [o17x2377, o17x2342, o17x3915,
    o17x2816, o17x2912, o17x4077, o17x2946, o17x4043] q17x5f4Part0034 q17x5f4Part0035
    q17x5f4Part0036 q17x5f4Part0037)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0039 : Tree := (.split [o17x4069, o17x3939, o17x2994,
    o17x2757, o17x2795, o17x3870, o17x4070, o17x4216,
   o17x2938, o17x4203, o17x4071, o17x2514, o17x4204, o17x2966, o17x4074, o17x3921, o17x3003,
   o17x4121, o17x2409, o17x4112, o17x2999, o17x2576, o17x4215, o17x3909, o17x4177] q17x5f4Part0023
    q17x5f4Part0028 q17x5f4Part0033 q17x5f4Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0040 : Tree := (.split [o17x4082, o17x2397, o17x3981,
    o17x3874, o17x2839, o17x3994, o17x2799,
    o17x4207, o17x3945, o17x4208, o17x3965, o17x2834, o17x4194, o17x4209, o17x4210, o17x2989,
    o17x2814, o17x4211, o17x2835] q17x5f4Part0000 q17x5f4Part0001 q17x5f4Part0018
    q17x5f4Part0039)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0041 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0042 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0043 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0044 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0045 : Tree := (.leaf [o17x4107, o17x3965])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0046 : Tree := (.leaf [o17x4083,o17x2431])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0047 : Tree := (.leaf [o17x3965,o17x3921])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0048 : Tree := (.leaf [o17x4083])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0049 : Tree := (.split [o17x3903, o17x3915, o17x4069,
    o17x4076, o17x2462, o17x2742, o17x4094, o17x2946] q17x5f4Part0045 q17x5f4Part0046
    q17x5f4Part0047 q17x5f4Part0048)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0050 : Tree := (.leaf
    [o17x3903,o17x2412,o17x4083,o17x4076,o17x4217,o17x4094])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0051 : Tree := (.split [o17x4082, o17x2397, o17x3981,
    o17x3939, o17x2994, o17x4079, o17x4070, o17x3945,
   o17x4078, o17x3947, o17x4208, o17x4224, o17x4074, o17x4077, o17x4225, o17x3909, o17x2835]
    q17x5f4Part0043 q17x5f4Part0044 q17x5f4Part0049 q17x5f4Part0050)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0052 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0053 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0054 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0055 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0057 : Tree := (.leaf [o17x4072,o17x4096])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0058 : Tree := (.split [o17x3981,o17x3947,o17x2426,o17x4226]
    q17x5f4Part0054 q17x5f4Part0055 q17x5f4Part0056 q17x5f4Part0057)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0059 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0060 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0061 : Tree := (.leaf [o17x3981,o17x3947])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0062 : Tree := (.leaf [o17x2683,o17x2712])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0063 : Tree := (.split [o17x2403,o17x2440,o17x4096]
    q17x5f4Part0059 q17x5f4Part0060 q17x5f4Part0061 q17x5f4Part0062)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0064 : Tree := (.split [o17x4082, o17x3903, o17x2412,
    o17x4083, o17x4076, o17x4070, o17x2582, o17x4185,
   o17x4204, o17x3999, o17x4224, o17x4044, o17x3966, o17x4074, o17x4217, o17x4094, o17x4175]
    q17x5f4Part0052 q17x5f4Part0053 q17x5f4Part0058 q17x5f4Part0063)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0065 : Tree := (.split [o17x2377, o17x2342, o17x4219,
    o17x3874, o17x2757, o17x2795, o17x3870, o17x2839,
   o17x2926, o17x2938, o17x4203, o17x2772, o17x2799, o17x2912, o17x4220, o17x4221, o17x2588,
   o17x4186, o17x2428, o17x2804, o17x2812, o17x4093, o17x4222, o17x4223, o17x2365, o17x3004,
   o17x2451, o17x4209, o17x4215, o17x4177, o17x3910, o17x3911] q17x5f4Part0041 q17x5f4Part0042
    q17x5f4Part0051 q17x5f4Part0064)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0066 : Tree := (.leaf [o17x2799])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0067 : Tree := (.leaf [o17x2799])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0069 : Tree := (.leaf [o17x3913])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0070 : Tree := (.split [o17x2545, o17x4098, o17x2794,
    o17x2833, o17x2584, o17x2607] q17x5f4Part0066 q17x5f4Part0067 q17x5f4Part0068
    q17x5f4Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0071 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0072 : Tree := (.leaf [o17x4082,o17x2994])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0073 : Tree := (.leaf [o17x3913,o17x2607])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0074 : Tree := (.leaf [o17x4082,o17x3913])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0075 : Tree := (.split
    [o17x2545,o17x4098,o17x2871,o17x2799,o17x2584,o17x2769] q17x5f4Part0071 q17x5f4Part0072
    q17x5f4Part0073 q17x5f4Part0074)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0076 : Tree := (.leaf [o17x2584])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0077 : Tree := (.leaf [o17x2584])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0078 : Tree := (.leaf [o17x4144])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0079 : Tree := (.leaf [o17x3938])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0080 : Tree := (.split
    [o17x2762,o17x2545,o17x4098,o17x2794,o17x2607] q17x5f4Part0076 q17x5f4Part0077
    q17x5f4Part0078 q17x5f4Part0079)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0081 : Tree := (.leaf [o17x4098,o17x2584,o17x2607])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0082 : Tree := (.leaf [o17x2717,o17x4216,o17x2584])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0083 : Tree := (.leaf [o17x2717,o17x2607])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0084 : Tree := (.leaf [o17x2717,o17x4216])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0085 : Tree := (.split [o17x3913,o17x2762,o17x3938,o17x3943]
    q17x5f4Part0081 q17x5f4Part0082 q17x5f4Part0083 q17x5f4Part0084)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0086 : Tree := (.split [o17x3937, o17x2658, o17x2397,
    o17x4069, o17x2816,
   o17x4106, o17x2795, o17x2758, o17x2781, o17x3942, o17x4071, o17x2877, o17x4107, o17x2514,
   o17x4213, o17x4078, o17x2818, o17x3946, o17x2878, o17x4134, o17x4115, o17x3918, o17x2809,
   o17x3919, o17x2526, o17x4093, o17x4121, o17x4232, o17x4194, o17x2409, o17x4108] q17x5f4Part0070
    q17x5f4Part0075 q17x5f4Part0080 q17x5f4Part0085)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0087 : Tree := (.leaf [o17x4082, o17x2658, o17x3913,
    o17x2994, o17x3942, o17x2877, o17x2514, o17x2855,
   o17x4103])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0088 : Tree := (.leaf [o17x2594, o17x2855])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0089 : Tree := (.leaf [o17x2342])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0090 : Tree := (.leaf [o17x3937,o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0091 : Tree := (.leaf [o17x2928])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0092 : Tree := (.split [o17x4082, o17x3903, o17x3874,
    o17x2994, o17x3942, o17x4224, o17x4074, o17x3909,
   o17x2835] q17x5f4Part0088 q17x5f4Part0089 q17x5f4Part0090 q17x5f4Part0091)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0093 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0094 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0096 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0097 : Tree := (.split
    [o17x3937,o17x2658,o17x3913,o17x3942,o17x2664,o17x4121] q17x5f4Part0093 q17x5f4Part0094
    q17x5f4Part0095 q17x5f4Part0096)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0098 : Tree := (.leaf [o17x4082,o17x3937,o17x2658,o17x3913])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0099 : Tree := (.split [o17x2762, o17x2717, o17x3938,
    o17x2397, o17x3981, o17x4069, o17x2816, o17x2757,
   o17x2795, o17x4216, o17x4203, o17x4071, o17x4110, o17x4078, o17x4204, o17x2878, o17x2737,
   o17x2668, o17x3017, o17x2526, o17x2985, o17x4093, o17x2992, o17x2995, o17x2946, o17x2409]
    q17x5f4Part0087 q17x5f4Part0092 q17x5f4Part0097 q17x5f4Part0098)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0100 : Tree := (.leaf [o17x4098])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0101 : Tree := (.leaf [o17x4098,o17x2526])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0102 : Tree := (.leaf [o17x2626])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0103 : Tree := (.leaf [o17x2717,o17x2601])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0104 : Tree := (.split [o17x2545, o17x2397] q17x5f4Part0100
    q17x5f4Part0101 q17x5f4Part0102 q17x5f4Part0103)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0105 : Tree := (.leaf [o17x2545])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0106 : Tree := (.leaf [o17x2526])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0109 : Tree := (.split [o17x2717,o17x2397,o17x2601,o17x4093]
    q17x5f4Part0105 q17x5f4Part0106 q17x5f4Part0107 q17x5f4Part0108)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0110 : Tree := (.leaf [o17x3916])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0112 : Tree := (.leaf [o17x3916])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0113 : Tree := (.leaf [o17x3916])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0114 : Tree := (.split
    [o17x2717,o17x2626,o17x4107,o17x2601,o17x3954,o17x3961] q17x5f4Part0110 q17x5f4Part0111
    q17x5f4Part0112 q17x5f4Part0113)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0115 : Tree := (.leaf [o17x2397,o17x3961])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0116 : Tree := (.leaf [o17x2397])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0117 : Tree := (.leaf [o17x2626,o17x3954,o17x3961])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0118 : Tree := (.leaf [o17x2626])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0119 : Tree := (.split [o17x2601,o17x2737,o17x2992,o17x4038]
    q17x5f4Part0115 q17x5f4Part0116 q17x5f4Part0117 q17x5f4Part0118)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0120 : Tree := (.split [o17x3937, o17x2658, o17x3913,
    o17x2762, o17x3938, o17x4069, o17x2794, o17x2816,
   o17x2758, o17x2781, o17x3942, o17x3943, o17x2772, o17x2877, o17x2564, o17x3996, o17x3946,
   o17x2878, o17x3918, o17x3919, o17x2607, o17x3993, o17x3956] q17x5f4Part0104 q17x5f4Part0109
    q17x5f4Part0114 q17x5f4Part0119)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0121 : Tree := (.leaf [o17x2526, o17x4093, o17x4121])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0122 : Tree := (.leaf [o17x2526,o17x4093,o17x3003,o17x4038])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0123 : Tree := (.leaf [o17x4093,o17x4038])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0124 : Tree := (.leaf [o17x4038])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0125 : Tree := (.split [o17x2397, o17x2816] q17x5f4Part0121
    q17x5f4Part0122 q17x5f4Part0123 q17x5f4Part0124)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0126 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0127 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0128 : Tree := (.leaf [o17x2816,o17x4038])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0129 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0130 : Tree := (.split [o17x2397,o17x2526,o17x3003,o17x4094]
    q17x5f4Part0126 q17x5f4Part0127 q17x5f4Part0128 q17x5f4Part0129)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0131 : Tree := (.leaf [o17x2397])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0132 : Tree := (.leaf [o17x2397,o17x4094])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0133 : Tree := (.leaf [o17x2794,o17x2877])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0134 : Tree := (.leaf [o17x3991])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0135 : Tree := (.split
    [o17x3995,o17x3996,o17x2541,o17x4038,o17x2677,o17x3956] q17x5f4Part0131 q17x5f4Part0132
    q17x5f4Part0133 q17x5f4Part0134)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0136 : Tree := (.leaf [o17x2397,o17x2541])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0137 : Tree := (.leaf [o17x4076,o17x4000,o17x3003])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0138 : Tree := (.leaf [o17x4000,o17x2541])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0139 : Tree := (.leaf [o17x4076,o17x4000,o17x2541,o17x3003])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0140 : Tree := (.split
    [o17x3963,o17x3991,o17x3999,o17x4038,o17x2677,o17x3998] q17x5f4Part0136 q17x5f4Part0137
    q17x5f4Part0138 q17x5f4Part0139)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0141 : Tree := (.split [o17x3937, o17x2658, o17x3913,
    o17x2762, o17x2717, o17x3938, o17x3981, o17x4069,
   o17x2758, o17x3942, o17x2772, o17x2664, o17x2601, o17x3946, o17x3917, o17x2878, o17x2737,
   o17x3918, o17x3919, o17x2607, o17x2992, o17x2995, o17x2998, o17x3993, o17x2678] q17x5f4Part0125
    q17x5f4Part0130 q17x5f4Part0135 q17x5f4Part0140)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0142 : Tree := (.split [o17x3960, o17x4219, o17x3915,
    o17x3939, o17x4070, o17x3940, o17x2630, o17x4206,
   o17x3994, o17x3944, o17x4150, o17x4227, o17x2980, o17x3947, o17x3948, o17x4220, o17x2954,
   o17x4097, o17x2832, o17x3019, o17x2836, o17x3921, o17x3013, o17x2605, o17x2608, o17x4117,
   o17x3925, o17x4191, o17x2755, o17x3955, o17x4077, o17x4228, o17x4229, o17x4230, o17x3997,
   o17x4231, o17x2860, o17x4048] q17x5f4Part0086 q17x5f4Part0099 q17x5f4Part0120
    q17x5f4Part0141)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0143 : Tree := (.leaf [o17x2342, o17x3921, o17x4177])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0144 : Tree := (.leaf [o17x2342,o17x4092,o17x4236,o17x4177])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0145 : Tree := (.leaf [o17x2658,o17x3942])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0146 : Tree := (.leaf [o17x2342,o17x2632,o17x4092])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0147 : Tree := (.split [o17x2397, o17x3994,
   o17x4048] q17x5f4Part0143 q17x5f4Part0144 q17x5f4Part0145 q17x5f4Part0146)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0148 : Tree := (.leaf [o17x2397,o17x2404])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0149 : Tree := (.leaf [o17x2397,o17x4083])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0150 : Tree := (.leaf [o17x2397,o17x2632])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0151 : Tree := (.leaf [o17x4192])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0152 : Tree := (.split
    [o17x2342,o17x2412,o17x3999,o17x4236,o17x4225] q17x5f4Part0148 q17x5f4Part0149
    q17x5f4Part0150 q17x5f4Part0151)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0153 : Tree := (.leaf [o17x2397])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0154 : Tree := (.leaf [o17x2397])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0155 : Tree := (.leaf [o17x2397])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0156 : Tree := (.leaf [o17x3937,o17x2839])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0157 : Tree := (.split
    [o17x2658,o17x3942,o17x3994,o17x3946,o17x3999,o17x2878] q17x5f4Part0153 q17x5f4Part0154
    q17x5f4Part0155 q17x5f4Part0156)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0158 : Tree := (.leaf
    [o17x2658,o17x2412,o17x2839,o17x2632,o17x2677])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0159 : Tree := (.split [o17x4082, o17x4156, o17x3903,
    o17x2595, o17x4069, o17x3874, o17x2660, o17x2757,
   o17x2795, o17x4216, o17x4203, o17x4071, o17x2980, o17x4204, o17x2737, o17x2928, o17x2668,
   o17x3019, o17x4235, o17x3935, o17x3909, o17x4051, o17x3910] q17x5f4Part0147 q17x5f4Part0152
    q17x5f4Part0157 q17x5f4Part0158)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0160 : Tree := (.leaf [o17x3870])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0161 : Tree := (.leaf [o17x3870])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0162 : Tree := (.leaf [o17x2595])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0163 : Tree := (.leaf [o17x4198])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0164 : Tree := (.split [o17x2342, o17x4069, o17x2795,
    o17x4203,
   o17x2428, o17x4192, o17x3004, o17x4051] q17x5f4Part0160 q17x5f4Part0161 q17x5f4Part0162
    q17x5f4Part0163)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0165 : Tree := (.leaf [o17x3947, o17x2428,
   o17x3004])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0166 : Tree := (.leaf [o17x2683,o17x4193,o17x2712,o17x3935])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0167 : Tree := (.leaf [o17x4069,o17x2428,o17x4193])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0168 : Tree := (.leaf [o17x4069,o17x4193,o17x2712])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0169 : Tree := (.split [o17x2342, o17x4083, o17x2795,
    o17x4086, o17x4096, o17x4198] q17x5f4Part0165 q17x5f4Part0166 q17x5f4Part0167
    q17x5f4Part0168)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0170 : Tree := (.leaf [o17x2342,
   o17x2428])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0171 : Tree := (.leaf [o17x2342,o17x2428])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0172 : Tree := (.leaf [o17x2658,o17x2428])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0173 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0174 : Tree := (.split [o17x2595, o17x4069, o17x2795,
    o17x3988, o17x4193, o17x2677, o17x4051] q17x5f4Part0170 q17x5f4Part0171 q17x5f4Part0172
    q17x5f4Part0173)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0175 : Tree := (.leaf
    [o17x2342,o17x2594,o17x4184,o17x4203,o17x3946,o17x2831,o17x4193,o17x4238])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0176 : Tree := (.split [o17x4082, o17x4156, o17x3903,
    o17x2412, o17x3874, o17x2839, o17x2926, o17x4071,
   o17x2799, o17x4080, o17x4204, o17x3999, o17x4151, o17x2737, o17x2928, o17x4237, o17x2588,
   o17x4226, o17x4194, o17x3910, o17x2937] q17x5f4Part0164 q17x5f4Part0169 q17x5f4Part0174
    q17x5f4Part0175)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0177 : Tree := (.leaf [o17x4082, o17x3937, o17x3903,
    o17x4204])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0178 : Tree := (.leaf
    [o17x4082,o17x3903,o17x2412,o17x2926,o17x4204])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0179 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0180 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0181 : Tree := (.leaf [o17x4038,o17x2672])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0182 : Tree := (.leaf [o17x4026,o17x2672])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0183 : Tree := (.split
    [o17x3937,o17x3913,o17x3960,o17x3903,o17x3963,o17x3994] q17x5f4Part0179 q17x5f4Part0180
    q17x5f4Part0181 q17x5f4Part0182)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0184 : Tree := (.leaf
    [o17x4082,o17x3903,o17x2412,o17x3963,o17x4216,o17x4204])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0185 : Tree := (.split [o17x2658, o17x3938, o17x3915,
    o17x4069, o17x3939, o17x2757, o17x2758, o17x2730,
   o17x2630, o17x3942, o17x4203, o17x4071, o17x3944, o17x2664, o17x4227, o17x2980, o17x3946,
   o17x3999, o17x3948, o17x2878, o17x2737, o17x2668, o17x3918, o17x2607, o17x3951, o17x3959,
   o17x3972, o17x3993, o17x3955, o17x2932, o17x2677, o17x2678, o17x3909, o17x2860] q17x5f4Part0177
    q17x5f4Part0178 q17x5f4Part0183 q17x5f4Part0184)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0186 : Tree := (.leaf [o17x3963])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0187 : Tree := (.leaf [o17x3963])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0188 : Tree := (.leaf [o17x3963])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0189 : Tree := (.leaf [o17x3963])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0190 : Tree := (.split [o17x2595, o17x3874] q17x5f4Part0186
    q17x5f4Part0187 q17x5f4Part0188 q17x5f4Part0189)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0191 : Tree := (.leaf [o17x2595])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0192 : Tree := (.leaf [o17x3874])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0193 : Tree := (.leaf [o17x2595])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0194 : Tree := (.leaf [o17x2595])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0195 : Tree := (.split [o17x3963,o17x2734,o17x2799]
    q17x5f4Part0191 q17x5f4Part0192 q17x5f4Part0193 q17x5f4Part0194)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0196 : Tree := (.leaf [o17x2595,o17x3963,o17x2757,o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0197 : Tree := (.leaf [o17x2595,o17x3963,o17x2757,o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0198 : Tree := (.split [o17x4082, o17x2658, o17x3903,
    o17x3938, o17x2412, o17x2628, o17x3988, o17x2926,
   o17x2632, o17x4203, o17x4071, o17x4080, o17x2980, o17x3946, o17x4204, o17x2737, o17x2588,
   o17x4033, o17x2677] q17x5f4Part0190 q17x5f4Part0195 q17x5f4Part0196 q17x5f4Part0197)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0199 : Tree := (.split [o17x2762, o17x2717, o17x3981,
    o17x4076, o17x4197, o17x4079, o17x4070, o17x2759,
   o17x4078, o17x2778, o17x4233, o17x4224, o17x4044, o17x3016, o17x2809, o17x4074, o17x2836,
   o17x3017, o17x4187, o17x4017, o17x2776, o17x2958, o17x3003, o17x2998, o17x4094, o17x4191,
   o17x4095, o17x4077, o17x2946, o17x4234, o17x2823, o17x4196, o17x3998, o17x2949, o17x4043]
    q17x5f4Part0159 q17x5f4Part0176 q17x5f4Part0185 q17x5f4Part0198)
/-- Generated certificate helper. -/
noncomputable def q17x5f4Part0200 : Tree := (.split [] q17x5f4Part0040 q17x5f4Part0065
    q17x5f4Part0142 q17x5f4Part0199)

/-- Generated certificate tree. -/
noncomputable def q17x5f4 : Tree := q17x5f4Part0200
theorem okq17x5f4 : (covered 17 dirs17 (2, 5, 5) (0, 0, 1) (1, 1, 0) q17x5f4 |||
  (sunMask% [
      "210001z568/440004z13/8z37/404028z32/2020840000008z88/3z13/4z37/201002z109/4000",
      "08z70/1z504/1z10/1z47/1000000200000003z121/80000001014801c8z25/400004084000000",
      "08z18/4z124/8z419/808z19/4z552/1z458/2z40/11z16/800000100000000"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
