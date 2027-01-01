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


/-- Subdivision tree `q17x5f1` for the tripleq17x5face1 case. -/
noncomputable def q17x5f1Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0004 : Tree := (.split [o17x3958, o17x2717] q17x5f1Part0000
    q17x5f1Part0001 q17x5f1Part0002 q17x5f1Part0003)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0009 : Tree := (.split [o17x3958,o17x2717] q17x5f1Part0005
    q17x5f1Part0006 q17x5f1Part0007 q17x5f1Part0008)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0010 : Tree := (.leaf [o17x3959])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0011 : Tree := (.leaf [o17x2717])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0013 : Tree := (.leaf [o17x2717])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0014 : Tree := (.split [o17x3958,o17x2545] q17x5f1Part0010
    q17x5f1Part0011 q17x5f1Part0012 q17x5f1Part0013)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0015 : Tree := (.leaf [o17x3961])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0016 : Tree := (.leaf [o17x3958])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0017 : Tree := (.leaf [o17x3958])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0019 : Tree := (.split [o17x3960,o17x2717] q17x5f1Part0015
    q17x5f1Part0016 q17x5f1Part0017 q17x5f1Part0018)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0020 : Tree := (.split [o17x3937,
    o17x2658, o17x2626, o17x3938, o17x2794, o17x3939, o17x2758, o17x3940, o17x2730, o17x2630,
    o17x2781, o17x3941, o17x3942, o17x3943, o17x2877, o17x3944, o17x3945, o17x2541, o17x2980,
    o17x3946, o17x3947, o17x3948, o17x2878, o17x2542, o17x3949, o17x2966, o17x3950, o17x3951,
    o17x3952, o17x3953, o17x3954, o17x3955, o17x3956, o17x3957] q17x5f1Part0004 q17x5f1Part0009
    q17x5f1Part0014 q17x5f1Part0019)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0021 : Tree := (.leaf [o17x3937, o17x2658, o17x3975,
    o17x2757,
   o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0022 : Tree := (.leaf [o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0024 : Tree := (.leaf [o17x3940])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0025 : Tree := (.leaf [o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0026 : Tree := (.split [o17x3937,o17x2658,o17x2627,o17x3976]
    q17x5f1Part0022 q17x5f1Part0023 q17x5f1Part0024 q17x5f1Part0025)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0027 : Tree := (.leaf [o17x2658, o17x2757])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0028 : Tree := (.leaf [o17x3976,o17x3978,o17x2996])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0029 : Tree := (.leaf [o17x2779,o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0030 : Tree := (.leaf [o17x2658,o17x2757])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0031 : Tree := (.split [o17x3937, o17x3975, o17x3940,
    o17x3941, o17x2664, o17x2878, o17x2643, o17x2645,
   o17x3977] q17x5f1Part0027 q17x5f1Part0028 q17x5f1Part0029 q17x5f1Part0030)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0032 : Tree := (.leaf [o17x3937, o17x3975])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0033 : Tree := (.leaf [o17x2627,o17x3052,o17x3980])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0034 : Tree := (.leaf [o17x3937,o17x3975])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0035 : Tree := (.leaf [o17x3981,o17x3940])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0036 : Tree := (.split [o17x2658, o17x2757, o17x2758,
    o17x2772, o17x3979, o17x3946, o17x2643, o17x2724,
   o17x2645] q17x5f1Part0032 q17x5f1Part0033 q17x5f1Part0034 q17x5f1Part0035)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0037 : Tree := (.split [o17x3958, o17x2717, o17x2626,
    o17x3938, o17x3962, o17x2660, o17x2661, o17x3963,
   o17x3945, o17x2541, o17x3964, o17x2738, o17x2782, o17x3965, o17x3949, o17x3966, o17x2966,
   o17x2856, o17x3967, o17x2741, o17x3968, o17x3969, o17x3970, o17x3971, o17x3951, o17x3972,
   o17x2672, o17x3973, o17x3954, o17x3974] q17x5f1Part0021 q17x5f1Part0026 q17x5f1Part0031
    q17x5f1Part0036)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0038 : Tree := (.leaf [o17x3938, o17x3939])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0039 : Tree := (.leaf [o17x3938,o17x3939])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0040 : Tree := (.leaf [o17x3987])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0041 : Tree := (.leaf [o17x3938,o17x3939,o17x3951])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0042 : Tree := (.split [o17x2545,
   o17x2781, o17x2634, o17x2778, o17x3986] q17x5f1Part0038 q17x5f1Part0039 q17x5f1Part0040
    q17x5f1Part0041)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0043 : Tree := (.leaf [o17x2781,o17x2634])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0044 : Tree := (.leaf [o17x2717])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0045 : Tree := (.leaf [o17x2664])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0046 : Tree := (.leaf [o17x2717])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0047 : Tree := (.split
    [o17x3938,o17x3988,o17x3959,o17x2672,o17x2870] q17x5f1Part0043 q17x5f1Part0044
    q17x5f1Part0045 q17x5f1Part0046)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0048 : Tree := (.leaf [o17x2545,o17x2935])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0049 : Tree := (.leaf [o17x2628,o17x2935,o17x3959,o17x2672])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0050 : Tree := (.leaf [o17x2545,o17x2935,o17x3959,o17x2672])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0051 : Tree := (.leaf [o17x2545,o17x3938,o17x3970,o17x3959])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0052 : Tree := (.split
    [o17x2781,o17x3989,o17x3987,o17x3986,o17x2870] q17x5f1Part0048 q17x5f1Part0049
    q17x5f1Part0050 q17x5f1Part0051)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0054 : Tree := (.leaf [o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0055 : Tree := (.leaf [o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0056 : Tree := (.leaf [o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0057 : Tree := (.split [o17x2717,o17x3938,o17x3939]
    q17x5f1Part0053 q17x5f1Part0054 q17x5f1Part0055 q17x5f1Part0056)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0058 : Tree := (.split [o17x3937, o17x2658, o17x3958,
    o17x2626, o17x2779, o17x2794, o17x3975, o17x2758,
   o17x3940, o17x3941, o17x3942, o17x2965, o17x2877, o17x3979, o17x3945, o17x3982, o17x2541,
   o17x2950, o17x2980, o17x3946, o17x3983, o17x3947, o17x3948, o17x2878, o17x2542, o17x3027,
   o17x2770, o17x3952, o17x3954, o17x3961, o17x3956, o17x3984, o17x3985] q17x5f1Part0042
    q17x5f1Part0047 q17x5f1Part0052 q17x5f1Part0057)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0059 : Tree := (.leaf [o17x2626, o17x2794])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0060 : Tree := (.leaf [o17x2626,o17x2794])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0061 : Tree := (.leaf [o17x2626,o17x2794,o17x3954])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0062 : Tree := (.leaf [o17x2998])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0063 : Tree := (.split [o17x3960,
   o17x3994, o17x3995, o17x3996, o17x3997] q17x5f1Part0059 q17x5f1Part0060 q17x5f1Part0061
    q17x5f1Part0062)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0064 : Tree := (.leaf [o17x3994,o17x3995])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0065 : Tree := (.leaf [o17x3958])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0066 : Tree := (.leaf [o17x3958])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0067 : Tree := (.leaf [o17x3979])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0068 : Tree := (.split
    [o17x2626,o17x2871,o17x3970,o17x3961,o17x3998] q17x5f1Part0064 q17x5f1Part0065
    q17x5f1Part0066 q17x5f1Part0067)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0070 : Tree := (.leaf [o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0071 : Tree := (.leaf [o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0072 : Tree := (.leaf [o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0073 : Tree := (.split [o17x3958,o17x2626,o17x2794]
    q17x5f1Part0069 q17x5f1Part0070 q17x5f1Part0071 q17x5f1Part0072)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0074 : Tree := (.leaf [o17x3960,o17x4000])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0075 : Tree := (.leaf [o17x4001,o17x4000,o17x3970,o17x3961])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0076 : Tree := (.leaf [o17x3960,o17x2626,o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0077 : Tree := (.leaf [o17x3960,o17x4000,o17x3970,o17x3961])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0078 : Tree := (.split
    [o17x3994,o17x3999,o17x2998,o17x3997,o17x3998] q17x5f1Part0074 q17x5f1Part0075
    q17x5f1Part0076 q17x5f1Part0077)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0079 : Tree := (.split [o17x3937, o17x2658, o17x2717,
    o17x3938, o17x3981, o17x3939, o17x2757, o17x2758,
   o17x3940, o17x2730, o17x3990, o17x2772, o17x3944, o17x3945, o17x3991, o17x2664, o17x2541,
   o17x2736, o17x2980, o17x3946, o17x3947, o17x3948, o17x2878, o17x2737, o17x2542, o17x3992,
   o17x3951, o17x3959, o17x3993, o17x3955, o17x2677, o17x2712, o17x3957] q17x5f1Part0063
    q17x5f1Part0068 q17x5f1Part0073 q17x5f1Part0078)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0080 : Tree := (.split [o17x3913, o17x2762, o17x3914,
    o17x2594, o17x3915, o17x3916, o17x2601,
    o17x3917, o17x2602, o17x3918, o17x3919, o17x3920, o17x2773, o17x3054, o17x2832, o17x2969,
    o17x3921, o17x3922, o17x3923, o17x2605, o17x2606, o17x2607, o17x3924, o17x2612, o17x3925,
    o17x3926, o17x3927, o17x3928, o17x3929, o17x3930, o17x3931, o17x3932, o17x2618, o17x2619,
    o17x3933, o17x3934, o17x2944, o17x3935, o17x2620, o17x3936, o17x2621] q17x5f1Part0020
    q17x5f1Part0037 q17x5f1Part0058 q17x5f1Part0079)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0081 : Tree := (.leaf [o17x3917, o17x2602])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0085 : Tree := (.split [o17x2990,
   o17x2991, o17x2724, o17x4017, o17x3977, o17x4018] q17x5f1Part0081 q17x5f1Part0082
    q17x5f1Part0083 q17x5f1Part0084)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0086 : Tree := (.leaf [o17x4019])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0087 : Tree := (.leaf [o17x2878,o17x4017])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0088 : Tree := (.leaf [o17x2679])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0089 : Tree := (.leaf [o17x2679])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0090 : Tree := (.leaf [o17x2683,o17x2724,o17x4017])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0091 : Tree := (.split
    [o17x4020,o17x3040,o17x4021,o17x3977,o17x4018] q17x5f1Part0087 q17x5f1Part0088
    q17x5f1Part0089 q17x5f1Part0090)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0092 : Tree := (.leaf [o17x3946,o17x4018])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0093 : Tree := (.leaf [o17x4019])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0094 : Tree := (.leaf [o17x4023,o17x3977,o17x4018])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0095 : Tree := (.leaf [o17x4019])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0096 : Tree := (.split
    [o17x2719,o17x4022,o17x2724,o17x4017,o17x2691] q17x5f1Part0092 q17x5f1Part0093
    q17x5f1Part0094 q17x5f1Part0095)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0097 : Tree := (.split [o17x3937, o17x2658, o17x3958,
    o17x2717, o17x3962, o17x2660,
   o17x2661, o17x3963, o17x3979, o17x3916, o17x2664, o17x2601, o17x2721, o17x4016, o17x3951,
   o17x3959, o17x3952, o17x3954, o17x2674, o17x3961, o17x2677, o17x3984] q17x5f1Part0085
    q17x5f1Part0086 q17x5f1Part0091 q17x5f1Part0096)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0098 : Tree := (.leaf [o17x3937, o17x2658, o17x3032])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0099 : Tree := (.leaf [o17x4030,o17x2560,o17x4031])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0100 : Tree := (.leaf [o17x3958,o17x2560,o17x2478])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0101 : Tree := (.leaf [o17x2717,o17x4030,o17x4031])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0102 : Tree := (.split [o17x4019, o17x4024, o17x2558,
    o17x2700, o17x4025, o17x2680, o17x4026, o17x4027,
   o17x2702, o17x2733, o17x4028, o17x4029, o17x3037] q17x5f1Part0098 q17x5f1Part0099
    q17x5f1Part0100 q17x5f1Part0101)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0104 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0106 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0107 : Tree := (.split [o17x3044,
   o17x3951] q17x5f1Part0103 q17x5f1Part0104 q17x5f1Part0105 q17x5f1Part0106)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0108 : Tree := (.leaf [o17x4024,o17x4027])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0109 : Tree := (.leaf [o17x3879])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0110 : Tree := (.leaf [o17x4024])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0111 : Tree := (.leaf [o17x3879])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0112 : Tree := (.leaf [o17x4024])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0113 : Tree := (.split [o17x4027,o17x3044] q17x5f1Part0109
    q17x5f1Part0110 q17x5f1Part0111 q17x5f1Part0112)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0114 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0115 : Tree := (.split [o17x2679, o17x3937, o17x3958,
    o17x2558, o17x2680, o17x2701, o17x2935, o17x4032,
   o17x2702, o17x2664, o17x3032, o17x2706, o17x3977, o17x3954, o17x2562] q17x5f1Part0107
    q17x5f1Part0108 q17x5f1Part0113 q17x5f1Part0114)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0117 : Tree := (.leaf [o17x3937])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0118 : Tree := (.leaf [o17x3937])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0120 : Tree := (.split [o17x4036,
   o17x3954] q17x5f1Part0116 q17x5f1Part0117 q17x5f1Part0118 q17x5f1Part0119)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0121 : Tree := (.leaf [o17x2558,o17x2680])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0122 : Tree := (.leaf [o17x3937])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0123 : Tree := (.leaf [o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0124 : Tree := (.leaf [o17x2558])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0125 : Tree := (.leaf [o17x2558])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0126 : Tree := (.leaf [o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0127 : Tree := (.split [o17x2680,o17x4036] q17x5f1Part0123
    q17x5f1Part0124 q17x5f1Part0125 q17x5f1Part0126)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0128 : Tree := (.split [o17x4019, o17x2658, o17x2717,
    o17x4024, o17x4000, o17x2701, o17x4026, o17x4027,
   o17x4032, o17x3979, o17x2724, o17x3951, o17x4033, o17x4034, o17x4035] q17x5f1Part0120
    q17x5f1Part0121 q17x5f1Part0122 q17x5f1Part0127)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0129 : Tree := (.split [o17x2626, o17x3938, o17x2627,
    o17x3976, o17x4001, o17x2628, o17x4002, o17x2629,
   o17x2630, o17x2632, o17x4003, o17x3943, o17x4004, o17x3995, o17x2634, o17x2636, o17x4005,
   o17x2639, o17x4006, o17x2641, o17x4007, o17x2643, o17x4008, o17x2645, o17x4009, o17x2646,
   o17x2647, o17x4010, o17x2651, o17x4011, o17x4012, o17x3041, o17x4013, o17x4014, o17x2911,
   o17x2656, o17x4015] q17x5f1Part0097 q17x5f1Part0102 q17x5f1Part0115 q17x5f1Part0128)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0130 : Tree := (.leaf [o17x2658, o17x2545])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0131 : Tree := (.leaf [o17x2628,o17x4045,o17x4015])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0132 : Tree := (.leaf [o17x4045,o17x2818])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0133 : Tree := (.leaf [o17x2658,o17x2628])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0134 : Tree := (.split [o17x2762, o17x2484, o17x2980,
    o17x4044, o17x2607, o17x2745,
   o17x2828, o17x3986] q17x5f1Part0130 q17x5f1Part0131 q17x5f1Part0132 q17x5f1Part0133)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0135 : Tree := (.leaf [o17x3922,
   o17x4048])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0136 : Tree := (.leaf [o17x3879])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0137 : Tree := (.leaf [o17x3879])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0138 : Tree := (.leaf [o17x3988,o17x4048])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0139 : Tree := (.split [o17x2484, o17x4001, o17x2628,
    o17x2534, o17x4045, o17x2702, o17x2910, o17x2601,
   o17x2639, o17x4016, o17x4046, o17x2645, o17x2677, o17x4047, o17x4015] q17x5f1Part0135
    q17x5f1Part0136 q17x5f1Part0137 q17x5f1Part0138)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0140 : Tree := (.leaf [o17x2488, o17x4044])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0141 : Tree := (.leaf [o17x2488,o17x4052])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0142 : Tree := (.leaf [o17x2512,o17x2488])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0143 : Tree := (.leaf [o17x2488,o17x3922])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0144 : Tree := (.split [o17x2762, o17x2484, o17x4001,
    o17x2628, o17x4045, o17x2702, o17x2980, o17x4049,
   o17x4050, o17x4051, o17x4048, o17x4015] q17x5f1Part0140 q17x5f1Part0141 q17x5f1Part0142
    q17x5f1Part0143)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0145 : Tree := (.leaf [o17x2594, o17x3945, o17x2980,
    o17x3965, o17x3986])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0146 : Tree := (.leaf
    [o17x3938,o17x2484,o17x3988,o17x3978,o17x3945,o17x4050,o17x4047])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0147 : Tree := (.leaf
    [o17x2484,o17x2980,o17x4044,o17x4050,o17x2645,o17x3986])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0148 : Tree := (.leaf
    [o17x3938,o17x2594,o17x3945,o17x2980,o17x3965,o17x2645,o17x4014])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0149 : Tree := (.split [o17x2762, o17x2628, o17x4045,
    o17x2601, o17x3947, o17x3922, o17x2607, o17x4048] q17x5f1Part0145 q17x5f1Part0146
    q17x5f1Part0147 q17x5f1Part0148)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0150 : Tree := (.split [o17x3913, o17x2626, o17x2779,
   o17x3915, o17x2816, o17x3975, o17x2758, o17x3940, o17x2833, o17x3941, o17x2935, o17x3942,
   o17x3053, o17x2950, o17x3946, o17x3948, o17x2602, o17x4040, o17x3021, o17x2858, o17x2606,
   o17x3925, o17x3954, o17x3961, o17x4041, o17x2921, o17x2870, o17x4042, o17x3956, o17x3984,
   o17x2621, o17x4043] q17x5f1Part0134 q17x5f1Part0139 q17x5f1Part0144 q17x5f1Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0151 : Tree := (.leaf [o17x3913, o17x3882, o17x3879,
    o17x2645])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0152 : Tree := (.leaf [o17x2679,o17x3879,o17x2645])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0153 : Tree := (.leaf [o17x2679,o17x3879])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0154 : Tree := (.leaf [o17x3882,o17x3879,o17x4060,o17x2645])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0155 : Tree := (.split [o17x2816, o17x3940, o17x4052,
    o17x4057, o17x4058, o17x3916, o17x2858,
   o17x4059, o17x4042, o17x3984] q17x5f1Part0151 q17x5f1Part0152 q17x5f1Part0153
    q17x5f1Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0156 : Tree := (.leaf [o17x3938])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0157 : Tree := (.leaf [o17x3938])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0158 : Tree := (.leaf [o17x4061])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0159 : Tree := (.leaf [o17x3938,o17x4003])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0160 : Tree := (.split
    [o17x2679,o17x2558,o17x3879,o17x4052,o17x4060,o17x4032,o17x2684] q17x5f1Part0156
    q17x5f1Part0157 q17x5f1Part0158 q17x5f1Part0159)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0161 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0162 : Tree := (.leaf [o17x4062])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0163 : Tree := (.leaf [o17x4062])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0165 : Tree := (.split
    [o17x2679,o17x2558,o17x3879,o17x4052,o17x4060,o17x4057,o17x4061,o17x4042] q17x5f1Part0161
    q17x5f1Part0162 q17x5f1Part0163 q17x5f1Part0164)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0166 : Tree := (.leaf [o17x2816,
   o17x4058])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0167 : Tree := (.leaf [o17x4052,o17x4032,o17x4003])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0168 : Tree := (.leaf [o17x3879,o17x4052])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0169 : Tree := (.leaf [o17x2717,o17x4058])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0170 : Tree := (.split [o17x2679, o17x3938, o17x2558,
    o17x4060, o17x2645, o17x2651, o17x2562] q17x5f1Part0166 q17x5f1Part0167 q17x5f1Part0168
    q17x5f1Part0169)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0171 : Tree := (.split [o17x2626, o17x2627, o17x2533,
    o17x3963, o17x4001, o17x2628, o17x2534, o17x2701,
   o17x2935, o17x2702, o17x4053, o17x4054, o17x3053, o17x2950, o17x4049, o17x2919, o17x2549,
   o17x3044, o17x3040, o17x4008, o17x4011, o17x4055, o17x3954, o17x4013, o17x4056, o17x2677,
   o17x2870] q17x5f1Part0155 q17x5f1Part0160 q17x5f1Part0165 q17x5f1Part0170)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0172 : Tree := (.leaf [o17x2512, o17x3913, o17x2626,
   o17x2488, o17x2779, o17x3915, o17x2628, o17x2919])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0173 : Tree := (.leaf [o17x2512,
   o17x3913, o17x2779])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0174 : Tree := (.leaf [o17x2679,o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0175 : Tree := (.leaf [o17x2679,o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0176 : Tree := (.leaf [o17x2679,o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0177 : Tree := (.split [o17x3915, o17x3963, o17x2628,
    o17x2950, o17x2919, o17x3045, o17x4065] q17x5f1Part0173 q17x5f1Part0174 q17x5f1Part0175
    q17x5f1Part0176)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0178 : Tree := (.leaf
    [o17x2512,o17x3913,o17x2626,o17x2488,o17x2779,o17x3915,o17x2628,o17x2919])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0179 : Tree := (.leaf [o17x4041])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0180 : Tree := (.leaf [o17x4055])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0181 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0182 : Tree := (.leaf [o17x4055])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0183 : Tree := (.split
    [o17x3913,o17x2779,o17x3915,o17x3963,o17x2628,o17x2950,o17x2919] q17x5f1Part0179
    q17x5f1Part0180 q17x5f1Part0181 q17x5f1Part0182)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0184 : Tree := (.split [o17x3879, o17x2816, o17x2484,
    o17x4001, o17x3975, o17x2534, o17x3940, o17x2833,
   o17x4052, o17x3941, o17x4045, o17x2935, o17x3942, o17x4057, o17x2702, o17x2470, o17x3053,
   o17x2910, o17x4049, o17x2876, o17x3040, o17x4016, o17x2862, o17x4063, o17x3954, o17x2846,
   o17x4064, o17x4056, o17x2870, o17x4042, o17x3984] q17x5f1Part0172 q17x5f1Part0177
    q17x5f1Part0178 q17x5f1Part0183)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0185 : Tree := (.leaf [o17x2762, o17x2779, o17x2660,
    o17x2758, o17x3945, o17x3947, o17x3965])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0186 : Tree := (.leaf
    [o17x3976,o17x2660,o17x4016,o17x4007,o17x2674])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0187 : Tree := (.leaf
    [o17x2762,o17x2779,o17x2484,o17x4016,o17x4007])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0188 : Tree := (.leaf
    [o17x2762,o17x3976,o17x2660,o17x3945,o17x3965,o17x3966])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0189 : Tree := (.split [o17x3913, o17x2717,
   o17x3915, o17x2816, o17x3975, o17x3988, o17x3940, o17x2858, o17x3925, o17x3934, o17x4042,
   o17x4048] q17x5f1Part0185 q17x5f1Part0186 q17x5f1Part0187 q17x5f1Part0188)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0190 : Tree := (.leaf [o17x2816, o17x3940, o17x3951,
    o17x3925, o17x4066, o17x4042])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0191 : Tree := (.leaf [o17x2558,o17x2534,o17x3951,o17x4066])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0192 : Tree := (.leaf
    [o17x2816,o17x2534,o17x3940,o17x4066,o17x4042])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0193 : Tree := (.leaf [o17x3951,o17x2674])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0194 : Tree := (.split [o17x3882, o17x2717, o17x2627,
    o17x3976, o17x2533, o17x2660, o17x2701, o17x2935,
   o17x2702, o17x4018] q17x5f1Part0190 q17x5f1Part0191 q17x5f1Part0192 q17x5f1Part0193)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0195 : Tree := (.leaf [o17x3913, o17x2779, o17x3988])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0196 : Tree := (.leaf
    [o17x3882,o17x2717,o17x2919,o17x4059,o17x4055])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0197 : Tree := (.leaf
    [o17x3913,o17x2484,o17x2919,o17x4059,o17x4055])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0198 : Tree := (.leaf [o17x3913,o17x2717,o17x3988,o17x4059])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0199 : Tree := (.split [o17x2627, o17x2533, o17x3915,
    o17x2816, o17x4001, o17x2534, o17x3940, o17x2935,
   o17x2702, o17x4054, o17x2602, o17x2549, o17x2858, o17x3925, o17x4066, o17x4042, o17x4047]
    q17x5f1Part0195 q17x5f1Part0196 q17x5f1Part0197 q17x5f1Part0198)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0200 : Tree := (.leaf [o17x3913, o17x2762,
   o17x3940, o17x3945, o17x3966, o17x3925])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0201 : Tree := (.leaf [o17x2658,o17x2636])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0202 : Tree := (.leaf
    [o17x3913,o17x3915,o17x3940,o17x4007,o17x3925])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0203 : Tree := (.leaf [o17x2658,o17x2636,o17x3945])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0204 : Tree := (.split [o17x2717, o17x2594, o17x2627,
    o17x3976, o17x2660, o17x2541, o17x3917, o17x4016,
   o17x2856, o17x2858, o17x3923, o17x3951, o17x4010, o17x2674] q17x5f1Part0200 q17x5f1Part0201
    q17x5f1Part0202 q17x5f1Part0203)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0205 : Tree := (.split [o17x2626, o17x3938, o17x3963,
    o17x2628, o17x3978, o17x4045, o17x4058, o17x3916,
   o17x3053, o17x2950, o17x2601, o17x2990, o17x2991, o17x3021, o17x2639, o17x2566, o17x2643,
   o17x4008, o17x2645, o17x4017, o17x3926, o17x2651, o17x4011, o17x3927, o17x3954, o17x3961,
   o17x3041, o17x4014, o17x2677, o17x2870, o17x3984, o17x4043] q17x5f1Part0189 q17x5f1Part0194
    q17x5f1Part0199 q17x5f1Part0204)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0206 : Tree := (.split [o17x3937, o17x3958, o17x2794,
    o17x2661, o17x4002, o17x2877, o17x2633, o17x3979,
   o17x3982, o17x2664, o17x3983, o17x3964, o17x2878, o17x3989, o17x3919, o17x3968, o17x3969,
   o17x4037, o17x3970, o17x2770, o17x3032, o17x3959, o17x3952, o17x3977, o17x4038, o17x2672,
   o17x3049, o17x3026, o17x3974, o17x4039, o17x3932] q17x5f1Part0150 q17x5f1Part0171
    q17x5f1Part0184 q17x5f1Part0205)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0207 : Tree := (.leaf [o17x3937, o17x3960])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0208 : Tree := (.leaf [o17x4001,o17x2662,o17x2656])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0209 : Tree := (.leaf [o17x3937,o17x4001])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0210 : Tree := (.leaf [o17x2662,o17x4078])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0211 : Tree := (.split [o17x3913, o17x4076, o17x3948,
    o17x2855, o17x3925, o17x4038,
   o17x4077, o17x3997] q17x5f1Part0207 q17x5f1Part0208 q17x5f1Part0209 q17x5f1Part0210)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0212 : Tree := (.leaf [o17x3054,
   o17x2873])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0213 : Tree := (.leaf [o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0214 : Tree := (.leaf [o17x2871,o17x2873])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0215 : Tree := (.leaf [o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0216 : Tree := (.split [o17x4076, o17x4001, o17x2628,
    o17x4079, o17x2662, o17x4026, o17x4080, o17x3916,
   o17x2721, o17x4006, o17x3003, o17x4011, o17x3984, o17x2999, o17x2656] q17x5f1Part0212
    q17x5f1Part0213 q17x5f1Part0214 q17x5f1Part0215)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0217 : Tree := (.leaf [o17x3914, o17x2541, o17x3948,
    o17x2782, o17x3997])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0218 : Tree := (.leaf
    [o17x2626,o17x4076,o17x2871,o17x3052,o17x2541,o17x4081,o17x2999])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0219 : Tree := (.leaf
    [o17x2626,o17x3914,o17x2541,o17x3948,o17x2782,o17x2647,o17x4011])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0220 : Tree := (.leaf
    [o17x4076,o17x3948,o17x2855,o17x4081,o17x4011,o17x3997])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0221 : Tree := (.split [o17x3913, o17x4001, o17x2662,
    o17x3916, o17x2542, o17x3054, o17x3925, o17x2873] q17x5f1Part0217 q17x5f1Part0218
    q17x5f1Part0219 q17x5f1Part0220)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0222 : Tree := (.leaf [o17x3903, o17x2855])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0223 : Tree := (.leaf [o17x3903,o17x2926])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0224 : Tree := (.leaf [o17x3903,o17x3054])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0225 : Tree := (.leaf [o17x4082,o17x3903])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0226 : Tree := (.split [o17x3913, o17x4076, o17x4001,
    o17x2628, o17x2662, o17x4026, o17x3948, o17x2928,
   o17x4081, o17x2860, o17x2873, o17x2656] q17x5f1Part0222 q17x5f1Part0223 q17x5f1Part0224
    q17x5f1Part0225)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0227 : Tree := (.split [o17x2762, o17x3938, o17x3981,
   o17x2595, o17x4069, o17x2757, o17x2758, o17x4070, o17x3940, o17x2730, o17x4000, o17x4071,
   o17x4072, o17x3991, o17x2980, o17x3917, o17x2878, o17x2668, o17x4073, o17x4074, o17x2607,
   o17x3951, o17x3959, o17x2958, o17x4075, o17x3928, o17x2677, o17x3935, o17x3998, o17x2949,
   o17x3957, o17x2622] q17x5f1Part0211 q17x5f1Part0216 q17x5f1Part0221 q17x5f1Part0226)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0228 : Tree := (.leaf [o17x2762, o17x2456, o17x2412,
    o17x4011])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0229 : Tree := (.leaf [o17x4019,o17x2412,o17x4011])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0230 : Tree := (.leaf [o17x2456,o17x2412,o17x2976,o17x2643])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0231 : Tree := (.leaf [o17x4019,o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0232 : Tree := (.split [o17x4069, o17x2758, o17x2759,
    o17x2926, o17x2693, o17x2601, o17x4074,
   o17x2760, o17x2677, o17x2949] q17x5f1Part0228 q17x5f1Part0229 q17x5f1Part0230
    q17x5f1Part0231)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0233 : Tree := (.leaf [o17x2626])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0234 : Tree := (.leaf [o17x2626])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0235 : Tree := (.leaf [o17x2626,o17x2629])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0236 : Tree := (.leaf [o17x4087])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0237 : Tree := (.split
    [o17x4019,o17x4024,o17x2412,o17x2976,o17x2701,o17x2926,o17x4086] q17x5f1Part0233
    q17x5f1Part0234 q17x5f1Part0235 q17x5f1Part0236)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0238 : Tree := (.leaf [o17x4069,
   o17x2693])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0239 : Tree := (.leaf [o17x2629,o17x2701,o17x2926])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0240 : Tree := (.leaf [o17x3958,o17x2693])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0241 : Tree := (.leaf [o17x2412,o17x2926])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0242 : Tree := (.split [o17x4019, o17x2626, o17x4024,
    o17x2976, o17x2643, o17x4008, o17x4035] q17x5f1Part0238 q17x5f1Part0239 q17x5f1Part0240
    q17x5f1Part0241)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0244 : Tree := (.leaf [o17x2701])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0246 : Tree := (.leaf [o17x2938])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0247 : Tree := (.split
    [o17x4019,o17x4024,o17x2412,o17x2976,o17x2759,o17x2926,o17x4087,o17x2949] q17x5f1Part0243
    q17x5f1Part0244 q17x5f1Part0245 q17x5f1Part0246)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0248 : Tree := (.split [o17x3938, o17x3976, o17x4083,
    o17x2661, o17x4001, o17x2628, o17x4079, o17x4000,
   o17x4026, o17x4032, o17x2734, o17x2753, o17x4072, o17x3991, o17x4084, o17x4085, o17x2928,
   o17x4036, o17x4022, o17x2645, o17x2754, o17x2646, o17x3951, o17x2651, o17x2432, o17x3984,
   o17x3998] q17x5f1Part0232 q17x5f1Part0237 q17x5f1Part0242 q17x5f1Part0247)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0249 : Tree := (.leaf [o17x3913, o17x3981, o17x3962,
    o17x3940, o17x2541, o17x2542, o17x2782])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0250 : Tree := (.leaf
    [o17x2627,o17x3962,o17x2721,o17x2641,o17x3952])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0251 : Tree := (.leaf
    [o17x3913,o17x2627,o17x3962,o17x2541,o17x2782,o17x2856])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0252 : Tree := (.leaf
    [o17x3913,o17x3981,o17x4076,o17x2721,o17x2641])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0253 : Tree := (.split [o17x2762, o17x3958,
   o17x2595, o17x4069, o17x2757, o17x2871, o17x2758, o17x4074, o17x2607, o17x2620, o17x2949,
   o17x2873] q17x5f1Part0249 q17x5f1Part0250 q17x5f1Part0251 q17x5f1Part0252)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0254 : Tree := (.leaf [o17x4069, o17x2758, o17x2607,
    o17x4091, o17x3954, o17x2949])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0255 : Tree := (.leaf [o17x4024,o17x4079,o17x4091,o17x3954])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0256 : Tree := (.leaf [o17x3952,o17x3954])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0257 : Tree := (.leaf
    [o17x4069,o17x4079,o17x2758,o17x4091,o17x2949])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0258 : Tree := (.split [o17x2456, o17x3958, o17x2627,
    o17x3976, o17x4083, o17x3962, o17x4000, o17x4026,
   o17x4032, o17x4017] q17x5f1Part0254 q17x5f1Part0255 q17x5f1Part0256 q17x5f1Part0257)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0259 : Tree := (.leaf [o17x3913, o17x2762,
   o17x2758, o17x2541, o17x2856, o17x2607])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0260 : Tree := (.leaf [o17x3937,o17x4005])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0261 : Tree := (.leaf [o17x3937,o17x4005,o17x2541])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0262 : Tree := (.leaf
    [o17x2762,o17x2595,o17x2758,o17x2641,o17x2607])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0263 : Tree := (.split [o17x3958, o17x3914, o17x2627,
    o17x3976, o17x3962, o17x3945, o17x2602, o17x2721,
   o17x3966, o17x4074, o17x2832, o17x3952, o17x3954, o17x2911] q17x5f1Part0259 q17x5f1Part0260
    q17x5f1Part0261 q17x5f1Part0262)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0264 : Tree := (.leaf [o17x2762, o17x3981, o17x2871])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0265 : Tree := (.leaf
    [o17x2456,o17x3958,o17x4084,o17x2754,o17x2760])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0266 : Tree := (.leaf [o17x2762,o17x3958,o17x2871,o17x2760])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0267 : Tree := (.leaf
    [o17x2762,o17x4076,o17x4084,o17x2754,o17x2760])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0268 : Tree := (.split [o17x3976, o17x4083, o17x2595,
    o17x4069, o17x2628, o17x4079, o17x2758, o17x4000,
   o17x4026, o17x2753, o17x3917, o17x4085, o17x4074, o17x2607, o17x4091, o17x2999, o17x2949]
    q17x5f1Part0264 q17x5f1Part0265 q17x5f1Part0266 q17x5f1Part0267)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0269 : Tree := (.split [o17x2626, o17x3938, o17x2661,
    o17x4001, o17x2662, o17x3052, o17x2693, o17x4072,
   o17x3991, o17x3916, o17x2601, o17x4088, o17x4089, o17x4073, o17x4090, o17x4006, o17x2605,
   o17x2643, o17x3924, o17x4008, o17x2645, o17x4009, o17x2647, o17x3951, o17x3959, o17x2651,
   o17x4012, o17x4018, o17x2677, o17x3984, o17x3998, o17x2622] q17x5f1Part0253 q17x5f1Part0258
    q17x5f1Part0263 q17x5f1Part0268)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0270 : Tree := (.leaf [o17x4082, o17x2762, o17x3903,
   o17x3938, o17x3981, o17x2595, o17x4001, o17x4084])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0271 : Tree := (.leaf [o17x4082,
   o17x2762, o17x3981])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0272 : Tree := (.leaf [o17x4019,o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0273 : Tree := (.leaf [o17x4019,o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0274 : Tree := (.leaf [o17x4019,o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0275 : Tree := (.split [o17x2595, o17x2661, o17x4001,
    o17x3991, o17x4084, o17x4096, o17x4097] q17x5f1Part0271 q17x5f1Part0272 q17x5f1Part0273
    q17x5f1Part0274)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0276 : Tree := (.leaf [o17x2958])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0277 : Tree := (.leaf [o17x2754])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0278 : Tree := (.leaf [o17x2754])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0279 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0280 : Tree := (.split
    [o17x2762,o17x3981,o17x2595,o17x2661,o17x4001,o17x3991,o17x4084] q17x5f1Part0276
    q17x5f1Part0277 q17x5f1Part0278 q17x5f1Part0279)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0281 : Tree := (.leaf
    [o17x4082,o17x2762,o17x3903,o17x3938,o17x3981,o17x2595,o17x4001,o17x4084])
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0282 : Tree := (.split [o17x2412, o17x4069, o17x4076,
    o17x2628, o17x2757, o17x4079, o17x2758, o17x4070,
   o17x2662, o17x2730, o17x4000, o17x2759, o17x4026, o17x2926, o17x4071, o17x2753, o17x4080,
   o17x4072, o17x2928, o17x4092, o17x2721, o17x4022, o17x4093, o17x3951, o17x4094, o17x4095,
   o17x2432, o17x2917, o17x2677, o17x3998, o17x2949] q17x5f1Part0270 q17x5f1Part0275
    q17x5f1Part0280 q17x5f1Part0281)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0283 : Tree := (.split [o17x2658, o17x2717, o17x3939,
    o17x3963, o17x2632, o17x3944, o17x4004, o17x3979,
   o17x2664, o17x2736, o17x3946, o17x2978, o17x2737, o17x2738, o17x3918, o17x3967, o17x2741,
   o17x2742, o17x3970, o17x4067, o17x2724, o17x2745, o17x4068, o17x3972, o17x3993, o17x2672,
   o17x4033, o17x2674, o17x3961, o17x2619, o17x2974] q17x5f1Part0227 q17x5f1Part0248
    q17x5f1Part0269 q17x5f1Part0282)
/-- Generated certificate helper. -/
noncomputable def q17x5f1Part0284 : Tree := (.split [] q17x5f1Part0080 q17x5f1Part0129
    q17x5f1Part0206 q17x5f1Part0283)

/-- Generated certificate tree. -/
noncomputable def q17x5f1 : Tree := q17x5f1Part0284
theorem okq17x5f1 : (covered 17 dirs17 (2, 5, 5) (-1, 0, 0) (0, 1, 1) q17x5f1 |||
  (sunMask% [
      "808005z38/1z106/8z74/8z29/800000004z21/2z23/2z60/4z43/2z10/8z109/2z75/8z72/840",
      "00000az115/2z24/80000002z23/80001z14/4z25/1z88/1z430/3200241z195/1z38/40040000",
      "0008z33/8z37/120000000044z13/24000100000022800001z14/28000002000008z39/1010000",
      "0008z25/380000002z18/18100000000042z12/9z10/4200001z42/20404000108080001z102/2",
      "0110000808804z98/808z19/4z173/2z98/8z39/8z93/2z14/801z128/1z104/1z87/104z12/1z",
      "127/2z56/8z11/804z125/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
