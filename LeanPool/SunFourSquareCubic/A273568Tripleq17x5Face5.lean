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


/-- Subdivision tree `q17x5f5` for the tripleq17x5face5 case. -/
noncomputable def q17x5f5Part0000 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0001 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0002 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0003 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0004 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0005 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0006 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0007 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0008 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0009 : Tree := (.leaf [o17x3963,o17x2978,o17x4031,o17x4244])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0010 : Tree := (.split [o17x2700, o17x2702, o17x4086,
    o17x3982, o17x2684, o17x3034, o17x3891, o17x4162,
   o17x4155] q17x5f5Part0006 q17x5f5Part0007 q17x5f5Part0008 q17x5f5Part0009)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0011 : Tree := (.split [o17x2543, o17x3976, o17x2533,
    o17x2629, o17x4045, o17x3894, o17x4113, o17x2483,
   o17x2560, o17x2854, o17x2350, o17x3032, o17x4241, o17x3049, o17x3041, o17x2911, o17x4242,
   o17x4167, o17x4243, o17x4163] q17x5f5Part0003 q17x5f5Part0004 q17x5f5Part0005
    q17x5f5Part0010)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0012 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0013 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0014 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0015 : Tree := (.leaf [o17x4086])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0016 : Tree := (.leaf [o17x4086,o17x4030,o17x2590])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0017 : Tree := (.split [o17x4024, o17x4246, o17x3855,
    o17x2426, o17x3856, o17x2366, o17x2368, o17x4247,
   o17x4243, o17x2903] q17x5f5Part0013 q17x5f5Part0014 q17x5f5Part0015 q17x5f5Part0016)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0018 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0019 : Tree := (.leaf [o17x4024,o17x2684,o17x3855,o17x2368])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0020 : Tree := (.leaf
    [o17x2627,o17x3963,o17x2684,o17x2978,o17x4248,o17x4244])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0021 : Tree := (.leaf
    [o17x2627,o17x2661,o17x3963,o17x2684,o17x4248])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0022 : Tree := (.split
    [o17x2533,o17x4086,o17x4113,o17x3038,o17x2921,o17x4243] q17x5f5Part0018 q17x5f5Part0019
    q17x5f5Part0020 q17x5f5Part0021)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0023 : Tree := (.leaf [o17x4024, o17x3963])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0024 : Tree := (.leaf [o17x4156,o17x4024,o17x4151])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0025 : Tree := (.leaf [o17x4156,o17x3963])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0026 : Tree := (.leaf [o17x4156,o17x4024])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0027 : Tree := (.split [o17x2627, o17x2700, o17x4086,
    o17x2684, o17x2736, o17x4030, o17x3855, o17x2426,
   o17x2368, o17x2590, o17x4249, o17x2903] q17x5f5Part0023 q17x5f5Part0024 q17x5f5Part0025
    q17x5f5Part0026)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0028 : Tree := (.split [o17x2543, o17x3976, o17x2629,
    o17x2702, o17x2683, o17x2483, o17x2560, o17x2350,
   o17x3034, o17x2425, o17x2645, o17x2905, o17x2907, o17x3032, o17x4031, o17x4159, o17x4245,
   o17x2691, o17x2960, o17x3041, o17x2911, o17x4242, o17x3891, o17x4167, o17x4162, o17x4155,
   o17x4163] q17x5f5Part0012 q17x5f5Part0017 q17x5f5Part0022 q17x5f5Part0027)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0029 : Tree := (.split [o17x4019, o17x2558, o17x3883,
    o17x2434, o17x4025, o17x2484, o17x2381, o17x4053,
   o17x4005, o17x2719, o17x2551, o17x4157, o17x3875, o17x3884, o17x2876, o17x4176, o17x4239,
   o17x4165, o17x3877, o17x3892, o17x2733, o17x2478, o17x2442, o17x2408, o17x2556, o17x3890,
   o17x2374, o17x4166, o17x4240, o17x2933] q17x5f5Part0001 q17x5f5Part0002 q17x5f5Part0011
    q17x5f5Part0028)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0031 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0032 : Tree := (.leaf [o17x3914])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0033 : Tree := (.leaf [o17x3914])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0034 : Tree := (.split [o17x3869, o17x3850, o17x2399,
    o17x4106, o17x2796, o17x4100, o17x2855,
   o17x2882, o17x2858, o17x3902] q17x5f5Part0030 q17x5f5Part0031 q17x5f5Part0032
    q17x5f5Part0033)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0035 : Tree := (.leaf [o17x3869, o17x3850, o17x3914,
    o17x2399, o17x4120])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0036 : Tree := (.leaf [o17x2679,o17x2558,o17x4256])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0037 : Tree := (.leaf
    [o17x3850,o17x3914,o17x2399,o17x2796,o17x4181])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0038 : Tree := (.leaf [o17x2679,o17x2558,o17x3914])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0039 : Tree := (.split [o17x3976, o17x4023, o17x2536,
    o17x4254, o17x2882, o17x3054, o17x2754, o17x3050,
   o17x3952, o17x2733, o17x3902, o17x2556, o17x4242, o17x2870, o17x4255, o17x2540] q17x5f5Part0035
    q17x5f5Part0036 q17x5f5Part0037 q17x5f5Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0040 : Tree := (.leaf [o17x2399])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0041 : Tree := (.leaf [o17x2399])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0042 : Tree := (.leaf [o17x2399])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0043 : Tree := (.leaf [o17x3952])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0044 : Tree := (.split [o17x3850, o17x3913, o17x3914,
    o17x2816, o17x2513, o17x4100, o17x2855, o17x2858,
   o17x2754, o17x3902] q17x5f5Part0040 q17x5f5Part0041 q17x5f5Part0042 q17x5f5Part0043)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0045 : Tree := (.leaf [o17x3850, o17x2882, o17x3902])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0046 : Tree := (.leaf [o17x2679,o17x2558])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0047 : Tree := (.leaf
    [o17x3958,o17x2661,o17x3995,o17x2536,o17x2878,o17x3040,o17x2858,o17x3032])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0048 : Tree := (.leaf [o17x2679,o17x2558])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0049 : Tree := (.split [o17x3914, o17x3976, o17x2701,
    o17x4004, o17x4084, o17x3054, o17x2754, o17x3952,
   o17x4181, o17x2870] q17x5f5Part0045 q17x5f5Part0046 q17x5f5Part0047 q17x5f5Part0048)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0050 : Tree := (.split [o17x2512, o17x2543,
   o17x2488, o17x2484, o17x2833, o17x2680, o17x3893, o17x4062, o17x3941, o17x3991, o17x3996,
   o17x3894, o17x2684, o17x2854, o17x3875, o17x4252, o17x4115, o17x3899, o17x4065, o17x2450,
   o17x2862, o17x2866, o17x4253, o17x4132, o17x4130, o17x2880, o17x3864, o17x3890, o17x2857,
   o17x2869] q17x5f5Part0034 q17x5f5Part0039 q17x5f5Part0044 q17x5f5Part0049)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0051 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0052 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0053 : Tree := (.leaf [o17x3914])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0054 : Tree := (.leaf [o17x3990])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0055 : Tree := (.split [o17x3873, o17x2488, o17x2484,
    o17x3893] q17x5f5Part0051 q17x5f5Part0052 q17x5f5Part0053 q17x5f5Part0054)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0056 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0057 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0058 : Tree := (.leaf [o17x3873])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0059 : Tree := (.leaf
    [o17x3962,o17x3963,o17x2702,o17x4004,o17x4262])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0060 : Tree := (.split [o17x2700, o17x4025, o17x2484,
    o17x3893, o17x3990, o17x4261, o17x3854, o17x3884,
   o17x3892, o17x4055, o17x2688, o17x4155] q17x5f5Part0056 q17x5f5Part0057 q17x5f5Part0058
    q17x5f5Part0059)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0061 : Tree := (.leaf [o17x3873])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0062 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0063 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0064 : Tree := (.leaf [o17x3963,o17x3995])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0065 : Tree := (.split [o17x3914, o17x3893, o17x3990,
    o17x2810, o17x2702, o17x4004, o17x4252, o17x4262,
   o17x3928, o17x4263, o17x4181] q17x5f5Part0061 q17x5f5Part0062 q17x5f5Part0063
    q17x5f5Part0064)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0066 : Tree := (.leaf [o17x3893, o17x3928])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0067 : Tree := (.leaf [o17x3884,o17x3892])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0068 : Tree := (.leaf [o17x3937])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0069 : Tree := (.leaf [o17x3884,o17x3892])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0070 : Tree := (.split [o17x2700, o17x3962, o17x2484,
    o17x3963, o17x2702, o17x3052, o17x4004, o17x4261,
   o17x2978, o17x3854, o17x4262, o17x4055] q17x5f5Part0066 q17x5f5Part0067 q17x5f5Part0068
    q17x5f5Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0071 : Tree := (.split [o17x2679, o17x2543, o17x2558,
    o17x3976, o17x2533, o17x2680, o17x4062, o17x4045,
   o17x3057, o17x3991, o17x3894, o17x2684, o17x4113, o17x4020, o17x2571, o17x4257, o17x3875,
   o17x3876, o17x2754, o17x4258, o17x2646, o17x3050, o17x3952, o17x4259, o17x4242, o17x4167,
   o17x4260, o17x4255] q17x5f5Part0055 q17x5f5Part0060 q17x5f5Part0065 q17x5f5Part0070)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0072 : Tree := (.leaf [o17x4100])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0073 : Tree := (.leaf [o17x4100])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0074 : Tree := (.leaf [o17x4100])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0076 : Tree := (.split [o17x2512, o17x3913, o17x3958,
    o17x2488, o17x2680, o17x2885, o17x2684, o17x3948, o17x2878,
   o17x3899, o17x4130] q17x5f5Part0072 q17x5f5Part0073 q17x5f5Part0074 q17x5f5Part0075)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0077 : Tree := (.leaf
    [o17x2679,o17x2512,o17x2488,o17x2533,o17x3990,o17x2869])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0078 : Tree := (.leaf [o17x3915, o17x3975])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0079 : Tree := (.leaf [o17x3915,o17x3940])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0080 : Tree := (.leaf [o17x3915,o17x3975])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0081 : Tree := (.leaf [o17x3915,o17x3975])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0082 : Tree := (.split [o17x2512, o17x3913, o17x3958,
    o17x2488, o17x2779, o17x3948, o17x2919, o17x2878,
   o17x4124] q17x5f5Part0078 q17x5f5Part0079 q17x5f5Part0080 q17x5f5Part0081)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0085 : Tree := (.leaf [o17x3958])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0086 : Tree := (.leaf [o17x3958])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0087 : Tree := (.split [o17x2679,o17x2512,o17x2533,o17x3990]
    q17x5f5Part0083 q17x5f5Part0084 q17x5f5Part0085 q17x5f5Part0086)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0088 : Tree := (.split [o17x3937, o17x2484, o17x2661,
    o17x2833, o17x4002, o17x4062, o17x2701, o17x3941,
   o17x3942, o17x2702, o17x4004, o17x3995, o17x3979, o17x3991, o17x3894, o17x4084, o17x4020,
   o17x2571, o17x3989, o17x2864, o17x4040, o17x3040, o17x4065, o17x3970, o17x2754, o17x2862,
   o17x2907, o17x3032, o17x3952, o17x3977, o17x3890, o17x2618, o17x2870, o17x3984] q17x5f5Part0076
    q17x5f5Part0077 q17x5f5Part0082 q17x5f5Part0087)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0089 : Tree := (.leaf [o17x2484, o17x2661])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0090 : Tree := (.leaf [o17x2543])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0091 : Tree := (.leaf [o17x2484,o17x2661])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0092 : Tree := (.leaf [o17x2543])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0093 : Tree := (.split [o17x2628, o17x4062, o17x3057,
    o17x2571, o17x4258, o17x2862, o17x2869] q17x5f5Part0089 q17x5f5Part0090 q17x5f5Part0091
    q17x5f5Part0092)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0094 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0096 : Tree := (.leaf [o17x2862])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0098 : Tree := (.split
    [o17x2543,o17x2628,o17x4062,o17x3057,o17x2978,o17x2560] q17x5f5Part0094 q17x5f5Part0095
    q17x5f5Part0096 q17x5f5Part0097)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0099 : Tree := (.leaf [o17x2571])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0100 : Tree := (.leaf [o17x2560])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0101 : Tree := (.leaf [o17x3958])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0102 : Tree := (.leaf [o17x3958])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0103 : Tree := (.split
    [o17x2661,o17x2628,o17x4062,o17x3057,o17x2862] q17x5f5Part0099 q17x5f5Part0100
    q17x5f5Part0101 q17x5f5Part0102)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0104 : Tree := (.leaf [o17x3057,o17x2950])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0105 : Tree := (.leaf [o17x3958])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0106 : Tree := (.leaf [o17x3958,o17x2950])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0107 : Tree := (.leaf [o17x3958,o17x2950])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0108 : Tree := (.split
    [o17x2626,o17x2661,o17x2628,o17x4032,o17x2560] q17x5f5Part0104 q17x5f5Part0105
    q17x5f5Part0106 q17x5f5Part0107)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0109 : Tree := (.split [o17x2679, o17x3937, o17x2558,
    o17x2533, o17x3963, o17x2680, o17x4002, o17x2629,
   o17x2701, o17x2810, o17x4045, o17x4060, o17x2702, o17x4004, o17x3995, o17x2664, o17x2684,
   o17x4084, o17x4257, o17x4262, o17x3970, o17x3977, o17x4055, o17x3928, o17x3954, o17x4263,
   o17x4039] q17x5f5Part0093 q17x5f5Part0098 q17x5f5Part0103 q17x5f5Part0108)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0110 : Tree := (.split [o17x3879, o17x4001, o17x4133,
    o17x2534, o17x4052, o17x2935, o17x4057, o17x4053,
   o17x2470, o17x2910, o17x4049, o17x2549, o17x2876, o17x3044, o17x3045, o17x2538, o17x3047,
   o17x4114, o17x4245, o17x4061, o17x3049, o17x4250, o17x2846, o17x2868, o17x2760, o17x4034,
   o17x4064, o17x4056, o17x4042, o17x4251, o17x3985, o17x4131] q17x5f5Part0050 q17x5f5Part0071
    q17x5f5Part0088 q17x5f5Part0109)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0111 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0112 : Tree := (.leaf [o17x3052,o17x3877,o17x2556])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0113 : Tree := (.leaf [o17x3052,o17x4004])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0114 : Tree := (.leaf [o17x3052,o17x2944])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0115 : Tree := (.split [o17x2434, o17x3962, o17x4001,
    o17x4057, o17x4113, o17x4114, o17x2820] q17x5f5Part0111 q17x5f5Part0112 q17x5f5Part0113
    q17x5f5Part0114)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0116 : Tree := (.leaf [o17x3978,
   o17x4057, o17x3877, o17x2556])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0117 : Tree := (.leaf [o17x4031,o17x2556])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0118 : Tree := (.leaf
    [o17x3962,o17x3052,o17x4262,o17x4031,o17x2944])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0119 : Tree := (.leaf
    [o17x3962,o17x4001,o17x4262,o17x4031,o17x2944])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0120 : Tree := (.split [o17x2434, o17x4003, o17x2736,
    o17x2442, o17x4162, o17x4163, o17x2933] q17x5f5Part0116 q17x5f5Part0117 q17x5f5Part0118
    q17x5f5Part0119)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0121 : Tree := (.leaf [o17x3879])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0122 : Tree := (.leaf [o17x4027])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0123 : Tree := (.leaf [o17x3879])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0124 : Tree := (.leaf [o17x2628,o17x4027])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0125 : Tree := (.split
    [o17x3962,o17x4001,o17x4057,o17x3052,o17x4004,o17x4114,o17x4064] q17x5f5Part0121
    q17x5f5Part0122 q17x5f5Part0123 q17x5f5Part0124)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0126 : Tree := (.leaf [o17x4004])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0127 : Tree := (.leaf [o17x4031])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0128 : Tree := (.leaf [o17x2628,o17x4004])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0129 : Tree := (.leaf [o17x2628,o17x4004])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0130 : Tree := (.split [o17x3962, o17x4001, o17x4027,
    o17x4003, o17x3052, o17x4262, o17x4114, o17x2944] q17x5f5Part0126 q17x5f5Part0127
    q17x5f5Part0128 q17x5f5Part0129)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0131 : Tree := (.split [o17x2484, o17x3963, o17x4052,
   o17x3053, o17x2684, o17x4261, o17x4049, o17x2978, o17x2551, o17x3875, o17x3854, o17x3884,
   o17x3892, o17x4152, o17x2478, o17x4244, o17x4056, o17x4167, o17x4136, o17x4155] q17x5f5Part0115
    q17x5f5Part0120 q17x5f5Part0125 q17x5f5Part0130)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0132 : Tree := (.leaf [o17x3053, o17x2556])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0133 : Tree := (.leaf [o17x4156,o17x2556])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0134 : Tree := (.leaf [o17x3962,o17x4001,o17x3053,o17x2944])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0135 : Tree := (.leaf [o17x4156,o17x4030,o17x2590,o17x4175])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0136 : Tree := (.split [o17x3883] q17x5f5Part0132
    q17x5f5Part0133 q17x5f5Part0134 q17x5f5Part0135)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0137 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0138 : Tree := (.leaf [o17x4033,o17x3891])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0140 : Tree := (.leaf [o17x4024])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0141 : Tree := (.split [o17x4156,o17x4030,o17x2590,o17x4175]
    q17x5f5Part0137 q17x5f5Part0138 q17x5f5Part0139 q17x5f5Part0140)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0142 : Tree := (.leaf [o17x3883,o17x3053])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0143 : Tree := (.leaf [o17x4156])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0144 : Tree := (.leaf [o17x2626,o17x3053])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0145 : Tree := (.leaf [o17x4024,o17x3053])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0146 : Tree := (.split [o17x3962,o17x4001,o17x2944,o17x4175]
    q17x5f5Part0142 q17x5f5Part0143 q17x5f5Part0144 q17x5f5Part0145)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0148 : Tree := (.leaf [o17x4083])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0149 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0150 : Tree := (.leaf [o17x4083])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0151 : Tree := (.split [o17x4156,o17x4024,o17x4001,o17x2590]
    q17x5f5Part0147 q17x5f5Part0148 q17x5f5Part0149 q17x5f5Part0150)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0152 : Tree := (.split [o17x2627, o17x2484, o17x2661,
    o17x3963, o17x4027, o17x4003, o17x2684, o17x2736,
   o17x4261, o17x2738, o17x3854, o17x2352, o17x4031, o17x3892, o17x2478, o17x2442, o17x4167,
   o17x4029, o17x4162, o17x4155, o17x3037, o17x4163, o17x2933] q17x5f5Part0136 q17x5f5Part0141
    q17x5f5Part0146 q17x5f5Part0151)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0153 : Tree := (.leaf [o17x3937])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0154 : Tree := (.leaf [o17x4027,o17x3057,o17x3892])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0155 : Tree := (.leaf [o17x3937])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0156 : Tree := (.leaf [o17x3937])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0157 : Tree := (.split [o17x4052, o17x4049, o17x3854,
    o17x4258, o17x2478] q17x5f5Part0153 q17x5f5Part0154 q17x5f5Part0155 q17x5f5Part0156)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0158 : Tree := (.leaf [o17x2484,o17x3892])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0159 : Tree := (.leaf [o17x2484,o17x3892])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0160 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0161 : Tree := (.leaf [o17x4024])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0162 : Tree := (.split
    [o17x4026,o17x4027,o17x4049,o17x3854,o17x2478,o17x4029] q17x5f5Part0158 q17x5f5Part0159
    q17x5f5Part0160 q17x5f5Part0161)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0163 : Tree := (.leaf [o17x3937,o17x3958,o17x4052])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0164 : Tree := (.leaf [o17x3937])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0165 : Tree := (.leaf [o17x4026])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0166 : Tree := (.leaf [o17x3937])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0167 : Tree := (.leaf [o17x3937])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0168 : Tree := (.split
    [o17x3958,o17x3938,o17x4024,o17x4027,o17x2478,o17x4029] q17x5f5Part0164 q17x5f5Part0165
    q17x5f5Part0166 q17x5f5Part0167)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0169 : Tree := (.split [o17x2626, o17x2627, o17x3962,
    o17x3963, o17x4001, o17x2628, o17x4002, o17x4003,
   o17x2965, o17x4004, o17x2684, o17x2978, o17x4262, o17x4114, o17x3954, o17x4265, o17x4202,
   o17x4167, o17x3037] q17x5f5Part0157 q17x5f5Part0162 q17x5f5Part0163 q17x5f5Part0168)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0170 : Tree := (.leaf [o17x4002])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0171 : Tree := (.leaf [o17x3892])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0172 : Tree := (.leaf [o17x4002])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0173 : Tree := (.leaf [o17x4002])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0174 : Tree := (.split [o17x2660, o17x4004, o17x3053]
    q17x5f5Part0170 q17x5f5Part0171 q17x5f5Part0172 q17x5f5Part0173)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0175 : Tree := (.leaf
    [o17x4156,o17x4083,o17x2660,o17x2352,o17x4031])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0176 : Tree := (.leaf [o17x3938,o17x4002,o17x4004])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0177 : Tree := (.leaf [o17x3938,o17x4083,o17x4004])
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0178 : Tree := (.split [o17x4024, o17x2627, o17x3962,
    o17x2661, o17x3963, o17x4001, o17x2628, o17x4026,
   o17x4027, o17x4003, o17x2684, o17x4030, o17x3854, o17x2478, o17x2923, o17x2710, o17x4029,
   o17x4162] q17x5f5Part0174 q17x5f5Part0175 q17x5f5Part0176 q17x5f5Part0177)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0179 : Tree := (.split [o17x4019, o17x2543, o17x2558,
    o17x3976, o17x2533, o17x2700, o17x4025, o17x2680,
   o17x3871, o17x4045, o17x2935, o17x2702, o17x3982, o17x4084, o17x2483, o17x2560, o17x4257,
   o17x3044, o17x3032, o17x4075, o17x2733, o17x3058, o17x4264, o17x4055, o17x4241, o17x4242,
   o17x4180, o17x2562, o17x2900, o17x2688, o17x4166] q17x5f5Part0131 q17x5f5Part0152
    q17x5f5Part0169 q17x5f5Part0178)
/-- Generated certificate helper. -/
noncomputable def q17x5f5Part0180 : Tree := (.split [] q17x5f5Part0000 q17x5f5Part0029
    q17x5f5Part0110 q17x5f5Part0179)

/-- Generated certificate tree. -/
noncomputable def q17x5f5 : Tree := q17x5f5Part0180
theorem okq17x5f5 : (covered 17 dirs17 (2, 5, 5) (0, 0, -1) (1, 1, 0) q17x5f5 |||
  (sunMask% [
      "1z245/13000008000010001z679/4z370/2002002z299/202002z111/80008z70/401z41/8z71/",
      "4z58/4z43/44z18/8z142/4z114/808208z74/a00001z28/142142100010800000001z94/2z30/",
      "1000000001z12/5000004z171/8z75/2z113/14000000028z33/2z131/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
