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
noncomputable def q17x5f1_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0004 : Tree := (.split [o17x3958, o17x2717] q17x5f1_part_0000
    q17x5f1_part_0001 q17x5f1_part_0002 q17x5f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0009 : Tree := (.split [o17x3958,o17x2717] q17x5f1_part_0005
    q17x5f1_part_0006 q17x5f1_part_0007 q17x5f1_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0010 : Tree := (.leaf [o17x3959])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0011 : Tree := (.leaf [o17x2717])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0013 : Tree := (.leaf [o17x2717])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0014 : Tree := (.split [o17x3958,o17x2545] q17x5f1_part_0010
    q17x5f1_part_0011 q17x5f1_part_0012 q17x5f1_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0015 : Tree := (.leaf [o17x3961])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0016 : Tree := (.leaf [o17x3958])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0017 : Tree := (.leaf [o17x3958])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0019 : Tree := (.split [o17x3960,o17x2717] q17x5f1_part_0015
    q17x5f1_part_0016 q17x5f1_part_0017 q17x5f1_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0020 : Tree := (.split [o17x3937,
    o17x2658, o17x2626, o17x3938, o17x2794, o17x3939, o17x2758, o17x3940, o17x2730, o17x2630,
    o17x2781, o17x3941, o17x3942, o17x3943, o17x2877, o17x3944, o17x3945, o17x2541, o17x2980,
    o17x3946, o17x3947, o17x3948, o17x2878, o17x2542, o17x3949, o17x2966, o17x3950, o17x3951,
    o17x3952, o17x3953, o17x3954, o17x3955, o17x3956, o17x3957] q17x5f1_part_0004 q17x5f1_part_0009
    q17x5f1_part_0014 q17x5f1_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0021 : Tree := (.leaf [o17x3937, o17x2658, o17x3975,
    o17x2757,
   o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0022 : Tree := (.leaf [o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0024 : Tree := (.leaf [o17x3940])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0025 : Tree := (.leaf [o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0026 : Tree := (.split [o17x3937,o17x2658,o17x2627,o17x3976]
    q17x5f1_part_0022 q17x5f1_part_0023 q17x5f1_part_0024 q17x5f1_part_0025)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0027 : Tree := (.leaf [o17x2658, o17x2757])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0028 : Tree := (.leaf [o17x3976,o17x3978,o17x2996])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0029 : Tree := (.leaf [o17x2779,o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0030 : Tree := (.leaf [o17x2658,o17x2757])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0031 : Tree := (.split [o17x3937, o17x3975, o17x3940,
    o17x3941, o17x2664, o17x2878, o17x2643, o17x2645,
   o17x3977] q17x5f1_part_0027 q17x5f1_part_0028 q17x5f1_part_0029 q17x5f1_part_0030)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0032 : Tree := (.leaf [o17x3937, o17x3975])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0033 : Tree := (.leaf [o17x2627,o17x3052,o17x3980])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0034 : Tree := (.leaf [o17x3937,o17x3975])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0035 : Tree := (.leaf [o17x3981,o17x3940])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0036 : Tree := (.split [o17x2658, o17x2757, o17x2758,
    o17x2772, o17x3979, o17x3946, o17x2643, o17x2724,
   o17x2645] q17x5f1_part_0032 q17x5f1_part_0033 q17x5f1_part_0034 q17x5f1_part_0035)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0037 : Tree := (.split [o17x3958, o17x2717, o17x2626,
    o17x3938, o17x3962, o17x2660, o17x2661, o17x3963,
   o17x3945, o17x2541, o17x3964, o17x2738, o17x2782, o17x3965, o17x3949, o17x3966, o17x2966,
   o17x2856, o17x3967, o17x2741, o17x3968, o17x3969, o17x3970, o17x3971, o17x3951, o17x3972,
   o17x2672, o17x3973, o17x3954, o17x3974] q17x5f1_part_0021 q17x5f1_part_0026 q17x5f1_part_0031
    q17x5f1_part_0036)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0038 : Tree := (.leaf [o17x3938, o17x3939])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0039 : Tree := (.leaf [o17x3938,o17x3939])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0040 : Tree := (.leaf [o17x3987])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0041 : Tree := (.leaf [o17x3938,o17x3939,o17x3951])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0042 : Tree := (.split [o17x2545,
   o17x2781, o17x2634, o17x2778, o17x3986] q17x5f1_part_0038 q17x5f1_part_0039 q17x5f1_part_0040
    q17x5f1_part_0041)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0043 : Tree := (.leaf [o17x2781,o17x2634])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0044 : Tree := (.leaf [o17x2717])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0045 : Tree := (.leaf [o17x2664])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0046 : Tree := (.leaf [o17x2717])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0047 : Tree := (.split
    [o17x3938,o17x3988,o17x3959,o17x2672,o17x2870] q17x5f1_part_0043 q17x5f1_part_0044
    q17x5f1_part_0045 q17x5f1_part_0046)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0048 : Tree := (.leaf [o17x2545,o17x2935])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0049 : Tree := (.leaf [o17x2628,o17x2935,o17x3959,o17x2672])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0050 : Tree := (.leaf [o17x2545,o17x2935,o17x3959,o17x2672])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0051 : Tree := (.leaf [o17x2545,o17x3938,o17x3970,o17x3959])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0052 : Tree := (.split
    [o17x2781,o17x3989,o17x3987,o17x3986,o17x2870] q17x5f1_part_0048 q17x5f1_part_0049
    q17x5f1_part_0050 q17x5f1_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0054 : Tree := (.leaf [o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0055 : Tree := (.leaf [o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0056 : Tree := (.leaf [o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0057 : Tree := (.split [o17x2717,o17x3938,o17x3939]
    q17x5f1_part_0053 q17x5f1_part_0054 q17x5f1_part_0055 q17x5f1_part_0056)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0058 : Tree := (.split [o17x3937, o17x2658, o17x3958,
    o17x2626, o17x2779, o17x2794, o17x3975, o17x2758,
   o17x3940, o17x3941, o17x3942, o17x2965, o17x2877, o17x3979, o17x3945, o17x3982, o17x2541,
   o17x2950, o17x2980, o17x3946, o17x3983, o17x3947, o17x3948, o17x2878, o17x2542, o17x3027,
   o17x2770, o17x3952, o17x3954, o17x3961, o17x3956, o17x3984, o17x3985] q17x5f1_part_0042
    q17x5f1_part_0047 q17x5f1_part_0052 q17x5f1_part_0057)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0059 : Tree := (.leaf [o17x2626, o17x2794])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0060 : Tree := (.leaf [o17x2626,o17x2794])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0061 : Tree := (.leaf [o17x2626,o17x2794,o17x3954])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0062 : Tree := (.leaf [o17x2998])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0063 : Tree := (.split [o17x3960,
   o17x3994, o17x3995, o17x3996, o17x3997] q17x5f1_part_0059 q17x5f1_part_0060 q17x5f1_part_0061
    q17x5f1_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0064 : Tree := (.leaf [o17x3994,o17x3995])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0065 : Tree := (.leaf [o17x3958])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0066 : Tree := (.leaf [o17x3958])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0067 : Tree := (.leaf [o17x3979])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0068 : Tree := (.split
    [o17x2626,o17x2871,o17x3970,o17x3961,o17x3998] q17x5f1_part_0064 q17x5f1_part_0065
    q17x5f1_part_0066 q17x5f1_part_0067)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0070 : Tree := (.leaf [o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0071 : Tree := (.leaf [o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0072 : Tree := (.leaf [o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0073 : Tree := (.split [o17x3958,o17x2626,o17x2794]
    q17x5f1_part_0069 q17x5f1_part_0070 q17x5f1_part_0071 q17x5f1_part_0072)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0074 : Tree := (.leaf [o17x3960,o17x4000])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0075 : Tree := (.leaf [o17x4001,o17x4000,o17x3970,o17x3961])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0076 : Tree := (.leaf [o17x3960,o17x2626,o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0077 : Tree := (.leaf [o17x3960,o17x4000,o17x3970,o17x3961])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0078 : Tree := (.split
    [o17x3994,o17x3999,o17x2998,o17x3997,o17x3998] q17x5f1_part_0074 q17x5f1_part_0075
    q17x5f1_part_0076 q17x5f1_part_0077)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0079 : Tree := (.split [o17x3937, o17x2658, o17x2717,
    o17x3938, o17x3981, o17x3939, o17x2757, o17x2758,
   o17x3940, o17x2730, o17x3990, o17x2772, o17x3944, o17x3945, o17x3991, o17x2664, o17x2541,
   o17x2736, o17x2980, o17x3946, o17x3947, o17x3948, o17x2878, o17x2737, o17x2542, o17x3992,
   o17x3951, o17x3959, o17x3993, o17x3955, o17x2677, o17x2712, o17x3957] q17x5f1_part_0063
    q17x5f1_part_0068 q17x5f1_part_0073 q17x5f1_part_0078)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0080 : Tree := (.split [o17x3913, o17x2762, o17x3914,
    o17x2594, o17x3915, o17x3916, o17x2601,
    o17x3917, o17x2602, o17x3918, o17x3919, o17x3920, o17x2773, o17x3054, o17x2832, o17x2969,
    o17x3921, o17x3922, o17x3923, o17x2605, o17x2606, o17x2607, o17x3924, o17x2612, o17x3925,
    o17x3926, o17x3927, o17x3928, o17x3929, o17x3930, o17x3931, o17x3932, o17x2618, o17x2619,
    o17x3933, o17x3934, o17x2944, o17x3935, o17x2620, o17x3936, o17x2621] q17x5f1_part_0020
    q17x5f1_part_0037 q17x5f1_part_0058 q17x5f1_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0081 : Tree := (.leaf [o17x3917, o17x2602])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0085 : Tree := (.split [o17x2990,
   o17x2991, o17x2724, o17x4017, o17x3977, o17x4018] q17x5f1_part_0081 q17x5f1_part_0082
    q17x5f1_part_0083 q17x5f1_part_0084)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0086 : Tree := (.leaf [o17x4019])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0087 : Tree := (.leaf [o17x2878,o17x4017])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0088 : Tree := (.leaf [o17x2679])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0089 : Tree := (.leaf [o17x2679])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0090 : Tree := (.leaf [o17x2683,o17x2724,o17x4017])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0091 : Tree := (.split
    [o17x4020,o17x3040,o17x4021,o17x3977,o17x4018] q17x5f1_part_0087 q17x5f1_part_0088
    q17x5f1_part_0089 q17x5f1_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0092 : Tree := (.leaf [o17x3946,o17x4018])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0093 : Tree := (.leaf [o17x4019])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0094 : Tree := (.leaf [o17x4023,o17x3977,o17x4018])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0095 : Tree := (.leaf [o17x4019])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0096 : Tree := (.split
    [o17x2719,o17x4022,o17x2724,o17x4017,o17x2691] q17x5f1_part_0092 q17x5f1_part_0093
    q17x5f1_part_0094 q17x5f1_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0097 : Tree := (.split [o17x3937, o17x2658, o17x3958,
    o17x2717, o17x3962, o17x2660,
   o17x2661, o17x3963, o17x3979, o17x3916, o17x2664, o17x2601, o17x2721, o17x4016, o17x3951,
   o17x3959, o17x3952, o17x3954, o17x2674, o17x3961, o17x2677, o17x3984] q17x5f1_part_0085
    q17x5f1_part_0086 q17x5f1_part_0091 q17x5f1_part_0096)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0098 : Tree := (.leaf [o17x3937, o17x2658, o17x3032])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0099 : Tree := (.leaf [o17x4030,o17x2560,o17x4031])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0100 : Tree := (.leaf [o17x3958,o17x2560,o17x2478])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0101 : Tree := (.leaf [o17x2717,o17x4030,o17x4031])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0102 : Tree := (.split [o17x4019, o17x4024, o17x2558,
    o17x2700, o17x4025, o17x2680, o17x4026, o17x4027,
   o17x2702, o17x2733, o17x4028, o17x4029, o17x3037] q17x5f1_part_0098 q17x5f1_part_0099
    q17x5f1_part_0100 q17x5f1_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0104 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0106 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0107 : Tree := (.split [o17x3044,
   o17x3951] q17x5f1_part_0103 q17x5f1_part_0104 q17x5f1_part_0105 q17x5f1_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0108 : Tree := (.leaf [o17x4024,o17x4027])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0109 : Tree := (.leaf [o17x3879])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0110 : Tree := (.leaf [o17x4024])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0111 : Tree := (.leaf [o17x3879])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0112 : Tree := (.leaf [o17x4024])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0113 : Tree := (.split [o17x4027,o17x3044] q17x5f1_part_0109
    q17x5f1_part_0110 q17x5f1_part_0111 q17x5f1_part_0112)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0114 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0115 : Tree := (.split [o17x2679, o17x3937, o17x3958,
    o17x2558, o17x2680, o17x2701, o17x2935, o17x4032,
   o17x2702, o17x2664, o17x3032, o17x2706, o17x3977, o17x3954, o17x2562] q17x5f1_part_0107
    q17x5f1_part_0108 q17x5f1_part_0113 q17x5f1_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0117 : Tree := (.leaf [o17x3937])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0118 : Tree := (.leaf [o17x3937])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0120 : Tree := (.split [o17x4036,
   o17x3954] q17x5f1_part_0116 q17x5f1_part_0117 q17x5f1_part_0118 q17x5f1_part_0119)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0121 : Tree := (.leaf [o17x2558,o17x2680])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0122 : Tree := (.leaf [o17x3937])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0123 : Tree := (.leaf [o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0124 : Tree := (.leaf [o17x2558])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0125 : Tree := (.leaf [o17x2558])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0126 : Tree := (.leaf [o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0127 : Tree := (.split [o17x2680,o17x4036] q17x5f1_part_0123
    q17x5f1_part_0124 q17x5f1_part_0125 q17x5f1_part_0126)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0128 : Tree := (.split [o17x4019, o17x2658, o17x2717,
    o17x4024, o17x4000, o17x2701, o17x4026, o17x4027,
   o17x4032, o17x3979, o17x2724, o17x3951, o17x4033, o17x4034, o17x4035] q17x5f1_part_0120
    q17x5f1_part_0121 q17x5f1_part_0122 q17x5f1_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0129 : Tree := (.split [o17x2626, o17x3938, o17x2627,
    o17x3976, o17x4001, o17x2628, o17x4002, o17x2629,
   o17x2630, o17x2632, o17x4003, o17x3943, o17x4004, o17x3995, o17x2634, o17x2636, o17x4005,
   o17x2639, o17x4006, o17x2641, o17x4007, o17x2643, o17x4008, o17x2645, o17x4009, o17x2646,
   o17x2647, o17x4010, o17x2651, o17x4011, o17x4012, o17x3041, o17x4013, o17x4014, o17x2911,
   o17x2656, o17x4015] q17x5f1_part_0097 q17x5f1_part_0102 q17x5f1_part_0115 q17x5f1_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0130 : Tree := (.leaf [o17x2658, o17x2545])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0131 : Tree := (.leaf [o17x2628,o17x4045,o17x4015])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0132 : Tree := (.leaf [o17x4045,o17x2818])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0133 : Tree := (.leaf [o17x2658,o17x2628])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0134 : Tree := (.split [o17x2762, o17x2484, o17x2980,
    o17x4044, o17x2607, o17x2745,
   o17x2828, o17x3986] q17x5f1_part_0130 q17x5f1_part_0131 q17x5f1_part_0132 q17x5f1_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0135 : Tree := (.leaf [o17x3922,
   o17x4048])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0136 : Tree := (.leaf [o17x3879])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0137 : Tree := (.leaf [o17x3879])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0138 : Tree := (.leaf [o17x3988,o17x4048])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0139 : Tree := (.split [o17x2484, o17x4001, o17x2628,
    o17x2534, o17x4045, o17x2702, o17x2910, o17x2601,
   o17x2639, o17x4016, o17x4046, o17x2645, o17x2677, o17x4047, o17x4015] q17x5f1_part_0135
    q17x5f1_part_0136 q17x5f1_part_0137 q17x5f1_part_0138)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0140 : Tree := (.leaf [o17x2488, o17x4044])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0141 : Tree := (.leaf [o17x2488,o17x4052])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0142 : Tree := (.leaf [o17x2512,o17x2488])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0143 : Tree := (.leaf [o17x2488,o17x3922])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0144 : Tree := (.split [o17x2762, o17x2484, o17x4001,
    o17x2628, o17x4045, o17x2702, o17x2980, o17x4049,
   o17x4050, o17x4051, o17x4048, o17x4015] q17x5f1_part_0140 q17x5f1_part_0141 q17x5f1_part_0142
    q17x5f1_part_0143)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0145 : Tree := (.leaf [o17x2594, o17x3945, o17x2980,
    o17x3965, o17x3986])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0146 : Tree := (.leaf
    [o17x3938,o17x2484,o17x3988,o17x3978,o17x3945,o17x4050,o17x4047])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0147 : Tree := (.leaf
    [o17x2484,o17x2980,o17x4044,o17x4050,o17x2645,o17x3986])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0148 : Tree := (.leaf
    [o17x3938,o17x2594,o17x3945,o17x2980,o17x3965,o17x2645,o17x4014])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0149 : Tree := (.split [o17x2762, o17x2628, o17x4045,
    o17x2601, o17x3947, o17x3922, o17x2607, o17x4048] q17x5f1_part_0145 q17x5f1_part_0146
    q17x5f1_part_0147 q17x5f1_part_0148)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0150 : Tree := (.split [o17x3913, o17x2626, o17x2779,
   o17x3915, o17x2816, o17x3975, o17x2758, o17x3940, o17x2833, o17x3941, o17x2935, o17x3942,
   o17x3053, o17x2950, o17x3946, o17x3948, o17x2602, o17x4040, o17x3021, o17x2858, o17x2606,
   o17x3925, o17x3954, o17x3961, o17x4041, o17x2921, o17x2870, o17x4042, o17x3956, o17x3984,
   o17x2621, o17x4043] q17x5f1_part_0134 q17x5f1_part_0139 q17x5f1_part_0144 q17x5f1_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0151 : Tree := (.leaf [o17x3913, o17x3882, o17x3879,
    o17x2645])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0152 : Tree := (.leaf [o17x2679,o17x3879,o17x2645])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0153 : Tree := (.leaf [o17x2679,o17x3879])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0154 : Tree := (.leaf [o17x3882,o17x3879,o17x4060,o17x2645])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0155 : Tree := (.split [o17x2816, o17x3940, o17x4052,
    o17x4057, o17x4058, o17x3916, o17x2858,
   o17x4059, o17x4042, o17x3984] q17x5f1_part_0151 q17x5f1_part_0152 q17x5f1_part_0153
    q17x5f1_part_0154)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0156 : Tree := (.leaf [o17x3938])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0157 : Tree := (.leaf [o17x3938])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0158 : Tree := (.leaf [o17x4061])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0159 : Tree := (.leaf [o17x3938,o17x4003])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0160 : Tree := (.split
    [o17x2679,o17x2558,o17x3879,o17x4052,o17x4060,o17x4032,o17x2684] q17x5f1_part_0156
    q17x5f1_part_0157 q17x5f1_part_0158 q17x5f1_part_0159)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0161 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0162 : Tree := (.leaf [o17x4062])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0163 : Tree := (.leaf [o17x4062])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0165 : Tree := (.split
    [o17x2679,o17x2558,o17x3879,o17x4052,o17x4060,o17x4057,o17x4061,o17x4042] q17x5f1_part_0161
    q17x5f1_part_0162 q17x5f1_part_0163 q17x5f1_part_0164)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0166 : Tree := (.leaf [o17x2816,
   o17x4058])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0167 : Tree := (.leaf [o17x4052,o17x4032,o17x4003])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0168 : Tree := (.leaf [o17x3879,o17x4052])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0169 : Tree := (.leaf [o17x2717,o17x4058])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0170 : Tree := (.split [o17x2679, o17x3938, o17x2558,
    o17x4060, o17x2645, o17x2651, o17x2562] q17x5f1_part_0166 q17x5f1_part_0167 q17x5f1_part_0168
    q17x5f1_part_0169)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0171 : Tree := (.split [o17x2626, o17x2627, o17x2533,
    o17x3963, o17x4001, o17x2628, o17x2534, o17x2701,
   o17x2935, o17x2702, o17x4053, o17x4054, o17x3053, o17x2950, o17x4049, o17x2919, o17x2549,
   o17x3044, o17x3040, o17x4008, o17x4011, o17x4055, o17x3954, o17x4013, o17x4056, o17x2677,
   o17x2870] q17x5f1_part_0155 q17x5f1_part_0160 q17x5f1_part_0165 q17x5f1_part_0170)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0172 : Tree := (.leaf [o17x2512, o17x3913, o17x2626,
   o17x2488, o17x2779, o17x3915, o17x2628, o17x2919])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0173 : Tree := (.leaf [o17x2512,
   o17x3913, o17x2779])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0174 : Tree := (.leaf [o17x2679,o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0175 : Tree := (.leaf [o17x2679,o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0176 : Tree := (.leaf [o17x2679,o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0177 : Tree := (.split [o17x3915, o17x3963, o17x2628,
    o17x2950, o17x2919, o17x3045, o17x4065] q17x5f1_part_0173 q17x5f1_part_0174 q17x5f1_part_0175
    q17x5f1_part_0176)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0178 : Tree := (.leaf
    [o17x2512,o17x3913,o17x2626,o17x2488,o17x2779,o17x3915,o17x2628,o17x2919])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0179 : Tree := (.leaf [o17x4041])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0180 : Tree := (.leaf [o17x4055])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0181 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0182 : Tree := (.leaf [o17x4055])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0183 : Tree := (.split
    [o17x3913,o17x2779,o17x3915,o17x3963,o17x2628,o17x2950,o17x2919] q17x5f1_part_0179
    q17x5f1_part_0180 q17x5f1_part_0181 q17x5f1_part_0182)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0184 : Tree := (.split [o17x3879, o17x2816, o17x2484,
    o17x4001, o17x3975, o17x2534, o17x3940, o17x2833,
   o17x4052, o17x3941, o17x4045, o17x2935, o17x3942, o17x4057, o17x2702, o17x2470, o17x3053,
   o17x2910, o17x4049, o17x2876, o17x3040, o17x4016, o17x2862, o17x4063, o17x3954, o17x2846,
   o17x4064, o17x4056, o17x2870, o17x4042, o17x3984] q17x5f1_part_0172 q17x5f1_part_0177
    q17x5f1_part_0178 q17x5f1_part_0183)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0185 : Tree := (.leaf [o17x2762, o17x2779, o17x2660,
    o17x2758, o17x3945, o17x3947, o17x3965])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0186 : Tree := (.leaf
    [o17x3976,o17x2660,o17x4016,o17x4007,o17x2674])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0187 : Tree := (.leaf
    [o17x2762,o17x2779,o17x2484,o17x4016,o17x4007])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0188 : Tree := (.leaf
    [o17x2762,o17x3976,o17x2660,o17x3945,o17x3965,o17x3966])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0189 : Tree := (.split [o17x3913, o17x2717,
   o17x3915, o17x2816, o17x3975, o17x3988, o17x3940, o17x2858, o17x3925, o17x3934, o17x4042,
   o17x4048] q17x5f1_part_0185 q17x5f1_part_0186 q17x5f1_part_0187 q17x5f1_part_0188)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0190 : Tree := (.leaf [o17x2816, o17x3940, o17x3951,
    o17x3925, o17x4066, o17x4042])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0191 : Tree := (.leaf [o17x2558,o17x2534,o17x3951,o17x4066])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0192 : Tree := (.leaf
    [o17x2816,o17x2534,o17x3940,o17x4066,o17x4042])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0193 : Tree := (.leaf [o17x3951,o17x2674])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0194 : Tree := (.split [o17x3882, o17x2717, o17x2627,
    o17x3976, o17x2533, o17x2660, o17x2701, o17x2935,
   o17x2702, o17x4018] q17x5f1_part_0190 q17x5f1_part_0191 q17x5f1_part_0192 q17x5f1_part_0193)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0195 : Tree := (.leaf [o17x3913, o17x2779, o17x3988])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0196 : Tree := (.leaf
    [o17x3882,o17x2717,o17x2919,o17x4059,o17x4055])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0197 : Tree := (.leaf
    [o17x3913,o17x2484,o17x2919,o17x4059,o17x4055])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0198 : Tree := (.leaf [o17x3913,o17x2717,o17x3988,o17x4059])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0199 : Tree := (.split [o17x2627, o17x2533, o17x3915,
    o17x2816, o17x4001, o17x2534, o17x3940, o17x2935,
   o17x2702, o17x4054, o17x2602, o17x2549, o17x2858, o17x3925, o17x4066, o17x4042, o17x4047]
    q17x5f1_part_0195 q17x5f1_part_0196 q17x5f1_part_0197 q17x5f1_part_0198)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0200 : Tree := (.leaf [o17x3913, o17x2762,
   o17x3940, o17x3945, o17x3966, o17x3925])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0201 : Tree := (.leaf [o17x2658,o17x2636])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0202 : Tree := (.leaf
    [o17x3913,o17x3915,o17x3940,o17x4007,o17x3925])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0203 : Tree := (.leaf [o17x2658,o17x2636,o17x3945])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0204 : Tree := (.split [o17x2717, o17x2594, o17x2627,
    o17x3976, o17x2660, o17x2541, o17x3917, o17x4016,
   o17x2856, o17x2858, o17x3923, o17x3951, o17x4010, o17x2674] q17x5f1_part_0200 q17x5f1_part_0201
    q17x5f1_part_0202 q17x5f1_part_0203)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0205 : Tree := (.split [o17x2626, o17x3938, o17x3963,
    o17x2628, o17x3978, o17x4045, o17x4058, o17x3916,
   o17x3053, o17x2950, o17x2601, o17x2990, o17x2991, o17x3021, o17x2639, o17x2566, o17x2643,
   o17x4008, o17x2645, o17x4017, o17x3926, o17x2651, o17x4011, o17x3927, o17x3954, o17x3961,
   o17x3041, o17x4014, o17x2677, o17x2870, o17x3984, o17x4043] q17x5f1_part_0189 q17x5f1_part_0194
    q17x5f1_part_0199 q17x5f1_part_0204)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0206 : Tree := (.split [o17x3937, o17x3958, o17x2794,
    o17x2661, o17x4002, o17x2877, o17x2633, o17x3979,
   o17x3982, o17x2664, o17x3983, o17x3964, o17x2878, o17x3989, o17x3919, o17x3968, o17x3969,
   o17x4037, o17x3970, o17x2770, o17x3032, o17x3959, o17x3952, o17x3977, o17x4038, o17x2672,
   o17x3049, o17x3026, o17x3974, o17x4039, o17x3932] q17x5f1_part_0150 q17x5f1_part_0171
    q17x5f1_part_0184 q17x5f1_part_0205)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0207 : Tree := (.leaf [o17x3937, o17x3960])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0208 : Tree := (.leaf [o17x4001,o17x2662,o17x2656])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0209 : Tree := (.leaf [o17x3937,o17x4001])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0210 : Tree := (.leaf [o17x2662,o17x4078])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0211 : Tree := (.split [o17x3913, o17x4076, o17x3948,
    o17x2855, o17x3925, o17x4038,
   o17x4077, o17x3997] q17x5f1_part_0207 q17x5f1_part_0208 q17x5f1_part_0209 q17x5f1_part_0210)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0212 : Tree := (.leaf [o17x3054,
   o17x2873])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0213 : Tree := (.leaf [o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0214 : Tree := (.leaf [o17x2871,o17x2873])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0215 : Tree := (.leaf [o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0216 : Tree := (.split [o17x4076, o17x4001, o17x2628,
    o17x4079, o17x2662, o17x4026, o17x4080, o17x3916,
   o17x2721, o17x4006, o17x3003, o17x4011, o17x3984, o17x2999, o17x2656] q17x5f1_part_0212
    q17x5f1_part_0213 q17x5f1_part_0214 q17x5f1_part_0215)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0217 : Tree := (.leaf [o17x3914, o17x2541, o17x3948,
    o17x2782, o17x3997])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0218 : Tree := (.leaf
    [o17x2626,o17x4076,o17x2871,o17x3052,o17x2541,o17x4081,o17x2999])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0219 : Tree := (.leaf
    [o17x2626,o17x3914,o17x2541,o17x3948,o17x2782,o17x2647,o17x4011])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0220 : Tree := (.leaf
    [o17x4076,o17x3948,o17x2855,o17x4081,o17x4011,o17x3997])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0221 : Tree := (.split [o17x3913, o17x4001, o17x2662,
    o17x3916, o17x2542, o17x3054, o17x3925, o17x2873] q17x5f1_part_0217 q17x5f1_part_0218
    q17x5f1_part_0219 q17x5f1_part_0220)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0222 : Tree := (.leaf [o17x3903, o17x2855])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0223 : Tree := (.leaf [o17x3903,o17x2926])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0224 : Tree := (.leaf [o17x3903,o17x3054])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0225 : Tree := (.leaf [o17x4082,o17x3903])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0226 : Tree := (.split [o17x3913, o17x4076, o17x4001,
    o17x2628, o17x2662, o17x4026, o17x3948, o17x2928,
   o17x4081, o17x2860, o17x2873, o17x2656] q17x5f1_part_0222 q17x5f1_part_0223 q17x5f1_part_0224
    q17x5f1_part_0225)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0227 : Tree := (.split [o17x2762, o17x3938, o17x3981,
   o17x2595, o17x4069, o17x2757, o17x2758, o17x4070, o17x3940, o17x2730, o17x4000, o17x4071,
   o17x4072, o17x3991, o17x2980, o17x3917, o17x2878, o17x2668, o17x4073, o17x4074, o17x2607,
   o17x3951, o17x3959, o17x2958, o17x4075, o17x3928, o17x2677, o17x3935, o17x3998, o17x2949,
   o17x3957, o17x2622] q17x5f1_part_0211 q17x5f1_part_0216 q17x5f1_part_0221 q17x5f1_part_0226)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0228 : Tree := (.leaf [o17x2762, o17x2456, o17x2412,
    o17x4011])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0229 : Tree := (.leaf [o17x4019,o17x2412,o17x4011])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0230 : Tree := (.leaf [o17x2456,o17x2412,o17x2976,o17x2643])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0231 : Tree := (.leaf [o17x4019,o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0232 : Tree := (.split [o17x4069, o17x2758, o17x2759,
    o17x2926, o17x2693, o17x2601, o17x4074,
   o17x2760, o17x2677, o17x2949] q17x5f1_part_0228 q17x5f1_part_0229 q17x5f1_part_0230
    q17x5f1_part_0231)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0233 : Tree := (.leaf [o17x2626])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0234 : Tree := (.leaf [o17x2626])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0235 : Tree := (.leaf [o17x2626,o17x2629])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0236 : Tree := (.leaf [o17x4087])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0237 : Tree := (.split
    [o17x4019,o17x4024,o17x2412,o17x2976,o17x2701,o17x2926,o17x4086] q17x5f1_part_0233
    q17x5f1_part_0234 q17x5f1_part_0235 q17x5f1_part_0236)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0238 : Tree := (.leaf [o17x4069,
   o17x2693])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0239 : Tree := (.leaf [o17x2629,o17x2701,o17x2926])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0240 : Tree := (.leaf [o17x3958,o17x2693])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0241 : Tree := (.leaf [o17x2412,o17x2926])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0242 : Tree := (.split [o17x4019, o17x2626, o17x4024,
    o17x2976, o17x2643, o17x4008, o17x4035] q17x5f1_part_0238 q17x5f1_part_0239 q17x5f1_part_0240
    q17x5f1_part_0241)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0244 : Tree := (.leaf [o17x2701])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0246 : Tree := (.leaf [o17x2938])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0247 : Tree := (.split
    [o17x4019,o17x4024,o17x2412,o17x2976,o17x2759,o17x2926,o17x4087,o17x2949] q17x5f1_part_0243
    q17x5f1_part_0244 q17x5f1_part_0245 q17x5f1_part_0246)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0248 : Tree := (.split [o17x3938, o17x3976, o17x4083,
    o17x2661, o17x4001, o17x2628, o17x4079, o17x4000,
   o17x4026, o17x4032, o17x2734, o17x2753, o17x4072, o17x3991, o17x4084, o17x4085, o17x2928,
   o17x4036, o17x4022, o17x2645, o17x2754, o17x2646, o17x3951, o17x2651, o17x2432, o17x3984,
   o17x3998] q17x5f1_part_0232 q17x5f1_part_0237 q17x5f1_part_0242 q17x5f1_part_0247)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0249 : Tree := (.leaf [o17x3913, o17x3981, o17x3962,
    o17x3940, o17x2541, o17x2542, o17x2782])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0250 : Tree := (.leaf
    [o17x2627,o17x3962,o17x2721,o17x2641,o17x3952])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0251 : Tree := (.leaf
    [o17x3913,o17x2627,o17x3962,o17x2541,o17x2782,o17x2856])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0252 : Tree := (.leaf
    [o17x3913,o17x3981,o17x4076,o17x2721,o17x2641])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0253 : Tree := (.split [o17x2762, o17x3958,
   o17x2595, o17x4069, o17x2757, o17x2871, o17x2758, o17x4074, o17x2607, o17x2620, o17x2949,
   o17x2873] q17x5f1_part_0249 q17x5f1_part_0250 q17x5f1_part_0251 q17x5f1_part_0252)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0254 : Tree := (.leaf [o17x4069, o17x2758, o17x2607,
    o17x4091, o17x3954, o17x2949])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0255 : Tree := (.leaf [o17x4024,o17x4079,o17x4091,o17x3954])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0256 : Tree := (.leaf [o17x3952,o17x3954])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0257 : Tree := (.leaf
    [o17x4069,o17x4079,o17x2758,o17x4091,o17x2949])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0258 : Tree := (.split [o17x2456, o17x3958, o17x2627,
    o17x3976, o17x4083, o17x3962, o17x4000, o17x4026,
   o17x4032, o17x4017] q17x5f1_part_0254 q17x5f1_part_0255 q17x5f1_part_0256 q17x5f1_part_0257)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0259 : Tree := (.leaf [o17x3913, o17x2762,
   o17x2758, o17x2541, o17x2856, o17x2607])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0260 : Tree := (.leaf [o17x3937,o17x4005])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0261 : Tree := (.leaf [o17x3937,o17x4005,o17x2541])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0262 : Tree := (.leaf
    [o17x2762,o17x2595,o17x2758,o17x2641,o17x2607])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0263 : Tree := (.split [o17x3958, o17x3914, o17x2627,
    o17x3976, o17x3962, o17x3945, o17x2602, o17x2721,
   o17x3966, o17x4074, o17x2832, o17x3952, o17x3954, o17x2911] q17x5f1_part_0259 q17x5f1_part_0260
    q17x5f1_part_0261 q17x5f1_part_0262)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0264 : Tree := (.leaf [o17x2762, o17x3981, o17x2871])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0265 : Tree := (.leaf
    [o17x2456,o17x3958,o17x4084,o17x2754,o17x2760])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0266 : Tree := (.leaf [o17x2762,o17x3958,o17x2871,o17x2760])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0267 : Tree := (.leaf
    [o17x2762,o17x4076,o17x4084,o17x2754,o17x2760])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0268 : Tree := (.split [o17x3976, o17x4083, o17x2595,
    o17x4069, o17x2628, o17x4079, o17x2758, o17x4000,
   o17x4026, o17x2753, o17x3917, o17x4085, o17x4074, o17x2607, o17x4091, o17x2999, o17x2949]
    q17x5f1_part_0264 q17x5f1_part_0265 q17x5f1_part_0266 q17x5f1_part_0267)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0269 : Tree := (.split [o17x2626, o17x3938, o17x2661,
    o17x4001, o17x2662, o17x3052, o17x2693, o17x4072,
   o17x3991, o17x3916, o17x2601, o17x4088, o17x4089, o17x4073, o17x4090, o17x4006, o17x2605,
   o17x2643, o17x3924, o17x4008, o17x2645, o17x4009, o17x2647, o17x3951, o17x3959, o17x2651,
   o17x4012, o17x4018, o17x2677, o17x3984, o17x3998, o17x2622] q17x5f1_part_0253 q17x5f1_part_0258
    q17x5f1_part_0263 q17x5f1_part_0268)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0270 : Tree := (.leaf [o17x4082, o17x2762, o17x3903,
   o17x3938, o17x3981, o17x2595, o17x4001, o17x4084])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0271 : Tree := (.leaf [o17x4082,
   o17x2762, o17x3981])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0272 : Tree := (.leaf [o17x4019,o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0273 : Tree := (.leaf [o17x4019,o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0274 : Tree := (.leaf [o17x4019,o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0275 : Tree := (.split [o17x2595, o17x2661, o17x4001,
    o17x3991, o17x4084, o17x4096, o17x4097] q17x5f1_part_0271 q17x5f1_part_0272 q17x5f1_part_0273
    q17x5f1_part_0274)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0276 : Tree := (.leaf [o17x2958])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0277 : Tree := (.leaf [o17x2754])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0278 : Tree := (.leaf [o17x2754])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0279 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0280 : Tree := (.split
    [o17x2762,o17x3981,o17x2595,o17x2661,o17x4001,o17x3991,o17x4084] q17x5f1_part_0276
    q17x5f1_part_0277 q17x5f1_part_0278 q17x5f1_part_0279)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0281 : Tree := (.leaf
    [o17x4082,o17x2762,o17x3903,o17x3938,o17x3981,o17x2595,o17x4001,o17x4084])
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0282 : Tree := (.split [o17x2412, o17x4069, o17x4076,
    o17x2628, o17x2757, o17x4079, o17x2758, o17x4070,
   o17x2662, o17x2730, o17x4000, o17x2759, o17x4026, o17x2926, o17x4071, o17x2753, o17x4080,
   o17x4072, o17x2928, o17x4092, o17x2721, o17x4022, o17x4093, o17x3951, o17x4094, o17x4095,
   o17x2432, o17x2917, o17x2677, o17x3998, o17x2949] q17x5f1_part_0270 q17x5f1_part_0275
    q17x5f1_part_0280 q17x5f1_part_0281)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0283 : Tree := (.split [o17x2658, o17x2717, o17x3939,
    o17x3963, o17x2632, o17x3944, o17x4004, o17x3979,
   o17x2664, o17x2736, o17x3946, o17x2978, o17x2737, o17x2738, o17x3918, o17x3967, o17x2741,
   o17x2742, o17x3970, o17x4067, o17x2724, o17x2745, o17x4068, o17x3972, o17x3993, o17x2672,
   o17x4033, o17x2674, o17x3961, o17x2619, o17x2974] q17x5f1_part_0227 q17x5f1_part_0248
    q17x5f1_part_0269 q17x5f1_part_0282)
/-- Generated certificate helper. -/
noncomputable def q17x5f1_part_0284 : Tree := (.split [] q17x5f1_part_0080 q17x5f1_part_0129
    q17x5f1_part_0206 q17x5f1_part_0283)

/-- Generated certificate tree. -/
noncomputable def q17x5f1 : Tree := q17x5f1_part_0284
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
