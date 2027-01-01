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


/-- Subdivision tree `q17x5f3` for the tripleq17x5face3 case. -/
noncomputable def q17x5f3Part0000 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0001 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0002 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0003 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0004 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0005 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0006 : Tree := (.leaf [o17x2684,o17x2560,o17x4167])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0007 : Tree := (.leaf [o17x2684])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0008 : Tree := (.split [o17x2558, o17x2459, o17x3884,
    o17x2350, o17x2351, o17x4164, o17x4165, o17x3062,
   o17x4166, o17x2433] q17x5f3Part0004 q17x5f3Part0005 q17x5f3Part0006 q17x5f3Part0007)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0009 : Tree := (.leaf [o17x2558, o17x2661])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0010 : Tree := (.leaf [o17x2543,o17x2558,o17x2551])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0011 : Tree := (.leaf [o17x2543,o17x2558])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0012 : Tree := (.leaf [o17x2543,o17x2661])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0013 : Tree := (.split [o17x3976, o17x4025, o17x4086,
    o17x3982, o17x2684, o17x2560, o17x3884, o17x2350,
   o17x4165, o17x4167, o17x4168, o17x4166] q17x5f3Part0009 q17x5f3Part0010 q17x5f3Part0011
    q17x5f3Part0012)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0014 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0015 : Tree := (.leaf [o17x2558,o17x4086,o17x2350,o17x4165])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0016 : Tree := (.leaf
    [o17x3976,o17x2661,o17x3963,o17x4086,o17x2930])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0017 : Tree := (.leaf
    [o17x3976,o17x2661,o17x4086,o17x3989,o17x2930,o17x4170])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0018 : Tree := (.split
    [o17x4083,o17x2912,o17x2684,o17x4075,o17x4169,o17x2433] q17x5f3Part0014 q17x5f3Part0015
    q17x5f3Part0016 q17x5f3Part0017)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0019 : Tree := (.split [o17x4156, o17x2627, o17x4026,
    o17x4003, o17x4023, o17x4030, o17x4157, o17x4158,
   o17x3876, o17x3855, o17x2904, o17x4021, o17x2905, o17x2906, o17x2907, o17x4010, o17x4011,
   o17x4159, o17x4033, o17x4160, o17x2478, o17x2556, o17x2590, o17x4161, o17x4162, o17x4163,
   o17x2933] q17x5f3Part0003 q17x5f3Part0008 q17x5f3Part0013 q17x5f3Part0018)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0020 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0021 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0022 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0023 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0024 : Tree := (.leaf [o17x2661,o17x3989,o17x4170,o17x2478])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0025 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0026 : Tree := (.split [o17x4025, o17x4026, o17x4086,
    o17x2684, o17x2736, o17x4158, o17x2556, o17x4163,
   o17x2933] q17x5f3Part0022 q17x5f3Part0023 q17x5f3Part0024 q17x5f3Part0025)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0027 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0028 : Tree := (.split [o17x4156, o17x2627, o17x4083,
    o17x2662, o17x4003, o17x2403, o17x2912, o17x4030,
   o17x3999, o17x4157, o17x3855, o17x4021, o17x4067, o17x2907, o17x4010, o17x4033, o17x2590,
   o17x4161, o17x4162, o17x2433] q17x5f3Part0020 q17x5f3Part0021 q17x5f3Part0026
    q17x5f3Part0027)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0029 : Tree := (.split [o17x2679, o17x4024, o17x3883,
    o17x2434, o17x2700, o17x4076, o17x3871, o17x2734,
   o17x4080, o17x2483, o17x4151, o17x4020, o17x4092, o17x2440, o17x2426, o17x4031, o17x3892,
   o17x3033, o17x2368, o17x4152, o17x2431, o17x2442, o17x4028, o17x3908, o17x3891, o17x2467,
   o17x4153, o17x4154, o17x4155, o17x2903] q17x5f3Part0001 q17x5f3Part0002 q17x5f3Part0019
    q17x5f3Part0028)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0030 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0031 : Tree := (.leaf [o17x3978,o17x2431,o17x3891])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0032 : Tree := (.leaf [o17x3978,o17x3936])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0033 : Tree := (.leaf [o17x3978,o17x2633])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0034 : Tree := (.split [o17x3883, o17x2434, o17x2660,
    o17x2628, o17x2759, o17x2912, o17x2946, o17x4177] q17x5f3Part0030 q17x5f3Part0031
    q17x5f3Part0032 q17x5f3Part0033)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0035 : Tree := (.leaf [o17x2759, o17x3052, o17x2431,
    o17x3891])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0036 : Tree := (.leaf [o17x2478,o17x3891])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0037 : Tree := (.leaf
    [o17x2660,o17x2628,o17x4178,o17x2478,o17x3936])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0038 : Tree := (.leaf
    [o17x2660,o17x3978,o17x4178,o17x2478,o17x3936])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0039 : Tree := (.split [o17x3883, o17x2434, o17x2629,
    o17x3982, o17x3892, o17x4162, o17x4155, o17x4163] q17x5f3Part0035 q17x5f3Part0036
    q17x5f3Part0037 q17x5f3Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0040 : Tree := (.leaf [o17x2633])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0041 : Tree := (.leaf [o17x2478])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0042 : Tree := (.leaf [o17x4001,o17x2633])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0043 : Tree := (.leaf [o17x4001,o17x2633])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0044 : Tree := (.split [o17x2660, o17x2628, o17x2680,
    o17x2629, o17x3978, o17x4178, o17x2946, o17x3936] q17x5f3Part0040 q17x5f3Part0041
    q17x5f3Part0042 q17x5f3Part0043)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0045 : Tree := (.leaf [o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0046 : Tree := (.leaf [o17x2680])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0047 : Tree := (.leaf [o17x4001,o17x2680])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0048 : Tree := (.leaf [o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0049 : Tree := (.split
    [o17x2660,o17x2628,o17x2759,o17x3978,o17x2633,o17x2946,o17x2917] q17x5f3Part0045
    q17x5f3Part0046 q17x5f3Part0047 q17x5f3Part0048)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0050 : Tree := (.split [o17x2661, o17x4076, o17x2926,
   o17x4072, o17x4086, o17x4151, o17x2927, o17x2928, o17x3989, o17x2440, o17x2352, o17x2426,
   o17x4176, o17x4031, o17x4170, o17x2442, o17x2432, o17x2590, o17x2932, o17x2933] q17x5f3Part0034
    q17x5f3Part0039 q17x5f3Part0044 q17x5f3Part0049)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0051 : Tree := (.leaf [o17x4072, o17x3891])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0052 : Tree := (.leaf [o17x2543,o17x3891])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0053 : Tree := (.leaf [o17x2543,o17x2560,o17x4167,o17x2561])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0054 : Tree := (.leaf [o17x2660,o17x2628,o17x4072,o17x3936])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0055 : Tree := (.split [o17x2434] q17x5f3Part0051
    q17x5f3Part0052 q17x5f3Part0053 q17x5f3Part0054)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0057 : Tree := (.leaf [o17x3032,o17x2556])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0058 : Tree := (.leaf [o17x2558])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0059 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0060 : Tree := (.split [o17x2543,o17x2560,o17x4167,o17x4166]
    q17x5f3Part0056 q17x5f3Part0057 q17x5f3Part0058 q17x5f3Part0059)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0062 : Tree := (.leaf [o17x2533])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0063 : Tree := (.leaf [o17x2533])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0065 : Tree := (.split [o17x2543,o17x2558,o17x2628,o17x4167]
    q17x5f3Part0061 q17x5f3Part0062 q17x5f3Part0063 q17x5f3Part0064)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0066 : Tree := (.leaf [o17x2434,o17x4072])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0067 : Tree := (.leaf [o17x2543])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0068 : Tree := (.leaf [o17x2558,o17x4072])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0069 : Tree := (.leaf [o17x3938,o17x4072])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0070 : Tree := (.split [o17x2660,o17x2628,o17x3936,o17x2561]
    q17x5f3Part0066 q17x5f3Part0067 q17x5f3Part0068 q17x5f3Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0071 : Tree := (.split [o17x3976, o17x2661, o17x4076,
    o17x3963, o17x2680, o17x2629, o17x4086, o17x3982,
   o17x3964, o17x2927, o17x3854, o17x2352, o17x4031, o17x3892, o17x2478, o17x2442, o17x2590,
   o17x4029, o17x4162, o17x4155, o17x3037, o17x4163, o17x2933] q17x5f3Part0055 q17x5f3Part0060
    q17x5f3Part0065 q17x5f3Part0070)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0072 : Tree := (.leaf [o17x2632])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0073 : Tree := (.leaf [o17x2442])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0074 : Tree := (.leaf [o17x2632])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0075 : Tree := (.leaf [o17x2632])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0076 : Tree := (.split [o17x3962, o17x2633, o17x4072]
    q17x5f3Part0072 q17x5f3Part0073 q17x5f3Part0074 q17x5f3Part0075)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0077 : Tree := (.leaf
    [o17x2543,o17x2533,o17x3962,o17x3854,o17x2478])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0078 : Tree := (.leaf [o17x2626,o17x2533,o17x4004])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0079 : Tree := (.leaf [o17x2626,o17x2632,o17x4004])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0080 : Tree := (.split [o17x2558, o17x3976, o17x2660,
    o17x2661, o17x3963, o17x4001, o17x2628, o17x2680,
   o17x2629, o17x2702, o17x4086, o17x2560, o17x2352, o17x4031, o17x4179, o17x4180, o17x3037,
   o17x4163] q17x5f3Part0076 q17x5f3Part0077 q17x5f3Part0078 q17x5f3Part0079)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0081 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0082 : Tree := (.leaf [o17x2680,o17x4183,o17x2442])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0083 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0084 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0085 : Tree := (.split [o17x2926, o17x2928, o17x2352,
    o17x4031, o17x4182] q17x5f3Part0081 q17x5f3Part0082 q17x5f3Part0083 q17x5f3Part0084)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0086 : Tree := (.leaf [o17x4076,o17x2442])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0087 : Tree := (.leaf [o17x4076,o17x2442])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0088 : Tree := (.leaf [o17x2558])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0090 : Tree := (.split
    [o17x2680,o17x2702,o17x2928,o17x2352,o17x4031,o17x3037] q17x5f3Part0086 q17x5f3Part0087
    q17x5f3Part0088 q17x5f3Part0089)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0091 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0092 : Tree := (.leaf [o17x2702])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0093 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0094 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0095 : Tree := (.split
    [o17x2717,o17x2626,o17x2558,o17x2680,o17x4031,o17x3037] q17x5f3Part0091 q17x5f3Part0092
    q17x5f3Part0093 q17x5f3Part0094)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0096 : Tree := (.leaf [o17x2658,o17x2717,o17x2926])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0097 : Tree := (.split [o17x3938, o17x3976, o17x2660,
    o17x2661, o17x4001, o17x2628, o17x2629, o17x3990,
   o17x2632, o17x2633, o17x4086, o17x3989, o17x4178, o17x2647, o17x3951, o17x2946, o17x4181,
   o17x2590, o17x4029] q17x5f3Part0085 q17x5f3Part0090 q17x5f3Part0095 q17x5f3Part0096)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0098 : Tree := (.split [o17x4019, o17x4156, o17x4024,
    o17x2627, o17x4083, o17x2700, o17x4025, o17x2662,
   o17x4000, o17x4026, o17x4027, o17x2381, o17x2736, o17x4030, o17x2665, o17x2919, o17x4157,
   o17x4036, o17x4021, o17x4171, o17x2754, o17x4033, o17x4172, o17x4028, o17x2921, o17x2923,
   o17x4161, o17x4035, o17x4173, o17x4174, o17x4175] q17x5f3Part0050 q17x5f3Part0071
    q17x5f3Part0080 q17x5f3Part0097)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0101 : Tree := (.leaf [o17x2594])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0102 : Tree := (.leaf [o17x2594])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0103 : Tree := (.split [o17x2377, o17x2342, o17x3874,
    o17x2795, o17x4197, o17x2799, o17x4044,
   o17x4074, o17x4198, o17x2451] q17x5f3Part0099 q17x5f3Part0100 q17x5f3Part0101
    q17x5f3Part0102)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0104 : Tree := (.leaf [o17x2377, o17x2342, o17x2594,
    o17x3874, o17x3004])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0105 : Tree := (.leaf [o17x4019,o17x4024,o17x2445])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0106 : Tree := (.leaf [o17x4019,o17x4024,o17x2594])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0107 : Tree := (.leaf
    [o17x2342,o17x2594,o17x3874,o17x4197,o17x4202])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0108 : Tree := (.split [o17x2627, o17x2683, o17x4199,
    o17x4200, o17x4198, o17x3922, o17x4055, o17x2674,
   o17x4201, o17x2451, o17x4028, o17x3891, o17x4161, o17x3998, o17x2918, o17x3868] q17x5f3Part0104
    q17x5f3Part0105 q17x5f3Part0106 q17x5f3Part0107)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0109 : Tree := (.leaf [o17x2342, o17x4198, o17x2451])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0110 : Tree := (.leaf [o17x4019,o17x4024])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0111 : Tree := (.leaf [o17x4019,o17x4024])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0112 : Tree := (.leaf
    [o17x2717,o17x3963,o17x2634,o17x4199,o17x3946,o17x4022,o17x4074,o17x4033])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0113 : Tree := (.split [o17x2594, o17x2627, o17x4032,
    o17x2633, o17x2919, o17x3922, o17x4055, o17x2674,
   o17x4202, o17x3998] q17x5f3Part0109 q17x5f3Part0110 q17x5f3Part0111 q17x5f3Part0112)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0114 : Tree := (.leaf [o17x3874])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0115 : Tree := (.leaf [o17x3874])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0116 : Tree := (.leaf [o17x2674])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0117 : Tree := (.leaf [o17x3874])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0118 : Tree := (.split [o17x2342, o17x2762, o17x2594,
    o17x4069, o17x4203, o17x2799, o17x4044, o17x4074,
   o17x4055, o17x2451] q17x5f3Part0114 q17x5f3Part0115 q17x5f3Part0116 q17x5f3Part0117)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0119 : Tree := (.split [o17x4082, o17x4156,
   o17x3903, o17x4076, o17x4070, o17x4027, o17x2582, o17x2938, o17x4071, o17x2403, o17x4086,
   o17x2950, o17x2778, o17x3999, o17x2739, o17x2440, o17x2588, o17x4096, o17x2809, o17x4190,
   o17x4094, o17x4191, o17x2960, o17x4192, o17x4193, o17x4194, o17x2372, o17x2467, o17x4195,
   o17x4196] q17x5f3Part0103 q17x5f3Part0108 q17x5f3Part0113 q17x5f3Part0118)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0120 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0121 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0122 : Tree := (.leaf [o17x2965])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0123 : Tree := (.leaf [o17x2594])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0124 : Tree := (.split [o17x2396, o17x3903, o17x4076,
    o17x2582] q17x5f3Part0120 q17x5f3Part0121 q17x5f3Part0122 q17x5f3Part0123)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0125 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0126 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0127 : Tree := (.leaf
    [o17x2660,o17x2661,o17x4026,o17x2633,o17x4178])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0128 : Tree := (.leaf [o17x2396])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0129 : Tree := (.split [o17x2700, o17x4025, o17x4076,
    o17x2582, o17x2965, o17x2927, o17x2352, o17x2426,
   o17x2754, o17x2442, o17x4174, o17x2933] q17x5f3Part0125 q17x5f3Part0126 q17x5f3Part0127
    q17x5f3Part0128)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0130 : Tree := (.leaf [o17x2582, o17x2606])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0131 : Tree := (.leaf [o17x2426,o17x2442])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0132 : Tree := (.leaf [o17x2426,o17x2442])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0133 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0134 : Tree := (.split [o17x4025, o17x2660, o17x2661,
    o17x4076, o17x4026, o17x3978, o17x2633, o17x2927,
   o17x3989, o17x4178, o17x2352, o17x2754] q17x5f3Part0130 q17x5f3Part0131 q17x5f3Part0132
    q17x5f3Part0133)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0135 : Tree := (.leaf [o17x2396])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0136 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0137 : Tree := (.leaf [o17x2661,o17x2634])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0138 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0139 : Tree := (.split [o17x2594, o17x2582, o17x2965,
    o17x4071, o17x2633, o17x2739, o17x4178, o17x2606,
   o17x4205, o17x4202] q17x5f3Part0135 q17x5f3Part0136 q17x5f3Part0137 q17x5f3Part0138)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0140 : Tree := (.split [o17x4019, o17x4156, o17x4024,
    o17x2627, o17x4083, o17x2662, o17x4183, o17x4027,
   o17x2938, o17x2403, o17x4086, o17x2912, o17x2950, o17x2719, o17x4204, o17x2665, o17x2440,
   o17x2425, o17x4068, o17x4055, o17x4182, o17x4201, o17x4013, o17x3006, o17x2590, o17x4161,
   o17x2970, o17x2918] q17x5f3Part0124 q17x5f3Part0129 q17x5f3Part0134 q17x5f3Part0139)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0141 : Tree := (.leaf [o17x4076, o17x3963])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0142 : Tree := (.leaf [o17x4156])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0143 : Tree := (.leaf [o17x4156])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0144 : Tree := (.leaf [o17x4076,o17x3963])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0145 : Tree := (.split [o17x4001, o17x4183, o17x2938,
    o17x4204, o17x4094, o17x4182, o17x4196] q17x5f3Part0141 q17x5f3Part0142 q17x5f3Part0143
    q17x5f3Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0149 : Tree := (.leaf [o17x4094])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0150 : Tree := (.split
    [o17x4156,o17x4001,o17x2701,o17x4183,o17x4030,o17x3989] q17x5f3Part0146 q17x5f3Part0147
    q17x5f3Part0148 q17x5f3Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0151 : Tree := (.leaf [o17x4183,o17x3991])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0152 : Tree := (.leaf [o17x2717])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0153 : Tree := (.leaf [o17x2717,o17x3991])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0154 : Tree := (.leaf [o17x2717,o17x3991])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0155 : Tree := (.split
    [o17x3938,o17x3963,o17x4001,o17x2701,o17x4030] q17x5f3Part0151 q17x5f3Part0152
    q17x5f3Part0153 q17x5f3Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0156 : Tree := (.leaf [o17x4204])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0157 : Tree := (.leaf [o17x4030])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0158 : Tree := (.leaf [o17x2717])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0159 : Tree := (.leaf [o17x2717])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0160 : Tree := (.split
    [o17x3963,o17x4001,o17x2701,o17x4183,o17x4094] q17x5f3Part0156 q17x5f3Part0157
    q17x5f3Part0158 q17x5f3Part0159)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0161 : Tree := (.split [o17x4019, o17x2658, o17x4024,
    o17x4083, o17x2661, o17x2976, o17x2662, o17x4026,
   o17x4027, o17x2632, o17x4032, o17x4003, o17x4071, o17x2633, o17x2634, o17x3979, o17x4086,
   o17x2665, o17x2919, o17x4178, o17x2606, o17x2724, o17x2754, o17x3951, o17x4205, o17x2672,
   o17x2974] q17x5f3Part0145 q17x5f3Part0150 q17x5f3Part0155 q17x5f3Part0160)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0162 : Tree := (.leaf [o17x2799])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0163 : Tree := (.leaf [o17x2799])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0165 : Tree := (.leaf [o17x2799])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0166 : Tree := (.split [o17x4082, o17x2762, o17x2717,
    o17x3903, o17x4027, o17x4206, o17x4086, o17x2980, o17x3946,
   o17x2588, o17x4192] q17x5f3Part0162 q17x5f3Part0163 q17x5f3Part0164 q17x5f3Part0165)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0167 : Tree := (.leaf
    [o17x4019,o17x4082,o17x3903,o17x4083,o17x2965,o17x4196])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0170 : Tree := (.leaf [o17x2717])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0171 : Tree := (.leaf [o17x2717])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0172 : Tree := (.split [o17x4019,o17x4082,o17x4083,o17x2965]
    q17x5f3Part0168 q17x5f3Part0169 q17x5f3Part0170 q17x5f3Part0171)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0173 : Tree := (.leaf [o17x2595, o17x2757])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0174 : Tree := (.leaf [o17x2595,o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0175 : Tree := (.leaf [o17x2595,o17x2757])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0176 : Tree := (.leaf [o17x2595,o17x2757])
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0177 : Tree := (.split [o17x4082, o17x2762, o17x2717,
    o17x3903, o17x3981, o17x4084, o17x3946, o17x3016] q17x5f3Part0173 q17x5f3Part0174
    q17x5f3Part0175 q17x5f3Part0176)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0178 : Tree := (.split [o17x2658, o17x4076, o17x3963,
    o17x4070, o17x2730, o17x4026, o17x2632, o17x4032,
   o17x2938, o17x4071, o17x2633, o17x2634, o17x2403, o17x2664, o17x2950, o17x2719, o17x4204,
   o17x3999, o17x2919, o17x2739, o17x2668, o17x4096, o17x4022, o17x2724, o17x4094, o17x4055,
   o17x2672, o17x4033, o17x2674, o17x4160, o17x3930, o17x2467, o17x2677, o17x3998] q17x5f3Part0166
    q17x5f3Part0167 q17x5f3Part0172 q17x5f3Part0177)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0179 : Tree := (.split [o17x2412, o17x2628, o17x4184,
    o17x4079, o17x4000, o17x2759, o17x2926, o17x2734,
   o17x4185, o17x4080, o17x4085, o17x2928, o17x4092, o17x4036, o17x4186, o17x4097, o17x2904,
   o17x4087, o17x4067, o17x4093, o17x2906, o17x4187, o17x4059, o17x2706, o17x4188, o17x2946,
   o17x2432, o17x2917, o17x4189, o17x2712, o17x2949, o17x2937] q17x5f3Part0119 q17x5f3Part0140
    q17x5f3Part0161 q17x5f3Part0178)
/-- Generated certificate helper. -/
noncomputable def q17x5f3Part0180 : Tree := (.split [] q17x5f3Part0000 q17x5f3Part0029
    q17x5f3Part0098 q17x5f3Part0179)

/-- Generated certificate tree. -/
noncomputable def q17x5f3 : Tree := q17x5f3Part0180
theorem okq17x5f3 : (covered 17 dirs17 (2, 5, 5) (0, -1, 0) (1, 0, 1) q17x5f3 |||
  (sunMask% [
      "2z435/1220800400002z221/1z218/200800001z221/804000008z30/80000001z259/1z83/1z3",
      "0/804z57/4z11/2000002z16/a2z57/4z75/1z312/2z29/10800000005z142/2z37/100800101z",
      "92/408z21/1z219/d02000a048100008z28/42008z27/2z22/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
