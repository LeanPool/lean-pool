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


/-- Subdivision tree `q17x5f2` for the tripleq17x5face2 case. -/
noncomputable def q17x5f2Part0000 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0001 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0002 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0003 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0004 : Tree := (.leaf [o17x3869,o17x3914,o17x2877])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0005 : Tree := (.leaf [o17x3914,o17x2797,o17x2877,o17x4078])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0006 : Tree := (.split [o17x2595, o17x4069, o17x3904,
    o17x2514, o17x4110, o17x2584, o17x3906, o17x3965, o17x4111,
   o17x3886, o17x2441, o17x2823, o17x2409, o17x4112] q17x5f2Part0002 q17x5f2Part0003
    q17x5f2Part0004 q17x5f2Part0005)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0007 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0008 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0009 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0011 : Tree := (.split [o17x3869, o17x3850, o17x2595,
    o17x2534, o17x2514, o17x4110, o17x4113, o17x3906,
   o17x3886, o17x2441, o17x2828, o17x4112] q17x5f2Part0007 q17x5f2Part0008 q17x5f2Part0009
    q17x5f2Part0010)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0012 : Tree := (.leaf [o17x4110, o17x3906, o17x3886,
    o17x2441, o17x4112])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0013 : Tree := (.leaf [o17x2488,o17x3906,o17x3886,o17x2441])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0014 : Tree := (.leaf [o17x2488,o17x2758,o17x4040,o17x3886])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0015 : Tree := (.leaf [o17x2488,o17x3914,o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0016 : Tree := (.split [o17x3869, o17x3850, o17x2595,
    o17x4069, o17x4113, o17x4114, o17x2828, o17x2622] q17x5f2Part0012 q17x5f2Part0013
    q17x5f2Part0014 q17x5f2Part0015)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0017 : Tree := (.leaf [o17x3988, o17x4112])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0018 : Tree := (.leaf [o17x3869,o17x4113,o17x3886,o17x4112])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0019 : Tree := (.leaf
    [o17x3869,o17x3958,o17x2758,o17x3988,o17x4044])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0020 : Tree := (.leaf [o17x2758,o17x3988,o17x4044,o17x4112])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0021 : Tree := (.split [o17x3914, o17x2595, o17x4069,
    o17x2877, o17x2514, o17x4078, o17x2800, o17x2980,
   o17x3965, o17x4111, o17x2690] q17x5f2Part0017 q17x5f2Part0018 q17x5f2Part0019
    q17x5f2Part0020)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0022 : Tree := (.split [o17x2794, o17x2816, o17x3975,
    o17x4105, o17x4106, o17x2379, o17x2833, o17x2569,
   o17x4062, o17x2513, o17x2810, o17x4107, o17x2571, o17x3949, o17x2773, o17x2858, o17x2812,
   o17x4046, o17x2449, o17x4108, o17x4047, o17x4109, o17x2579, o17x2511, o17x2820] q17x5f2Part0006
    q17x5f2Part0011 q17x5f2Part0016 q17x5f2Part0021)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0023 : Tree := (.leaf [o17x4082, o17x2397,
   o17x3939, o17x4105])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0024 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0025 : Tree := (.leaf
    [o17x3975,o17x2569,o17x2513,o17x3886,o17x3949])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0026 : Tree := (.leaf
    [o17x3914,o17x3975,o17x2513,o17x3886,o17x3949])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0027 : Tree := (.leaf [o17x2397,o17x2608])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0028 : Tree := (.split [o17x3874,o17x4105,o17x3988,o17x2579]
    q17x5f2Part0024 q17x5f2Part0025 q17x5f2Part0026 q17x5f2Part0027)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0029 : Tree := (.leaf [o17x3960,o17x2608])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0030 : Tree := (.leaf [o17x2513,o17x3949])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0031 : Tree := (.leaf [o17x3960,o17x2758,o17x2513])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0032 : Tree := (.leaf [o17x3960,o17x2758,o17x2605,o17x2608])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0033 : Tree := (.split
    [o17x2397,o17x3914,o17x3975,o17x4105,o17x3988] q17x5f2Part0029 q17x5f2Part0030
    q17x5f2Part0031 q17x5f2Part0032)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0034 : Tree := (.leaf [o17x4082])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0035 : Tree := (.leaf [o17x3874])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0036 : Tree := (.leaf [o17x2758,o17x4070])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0037 : Tree := (.leaf [o17x3874,o17x4070])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0038 : Tree := (.split [o17x2658, o17x3960, o17x2397,
    o17x3914, o17x2799, o17x2980, o17x2605, o17x2608] q17x5f2Part0034 q17x5f2Part0035
    q17x5f2Part0036 q17x5f2Part0037)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0039 : Tree := (.split [o17x2595, o17x4069, o17x2794,
    o17x2816, o17x4106, o17x2795, o17x2833, o17x2797,
   o17x2810, o17x2877, o17x4107, o17x2514, o17x2584, o17x4078, o17x2800, o17x3905, o17x3906,
   o17x3965, o17x4111, o17x4115, o17x4116, o17x2773, o17x3921, o17x2834, o17x4117, o17x2823,
   o17x2409, o17x2449, o17x4108, o17x4112, o17x4109, o17x2835] q17x5f2Part0023 q17x5f2Part0028
    q17x5f2Part0033 q17x5f2Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0040 : Tree := (.split [o17x2512, o17x4098, o17x2779,
    o17x2399, o17x4099, o17x2781, o17x4100,
    o17x2489, o17x2541, o17x2782, o17x2385, o17x4101, o17x2880, o17x2788, o17x2789, o17x2567,
    o17x4102, o17x4103, o17x4104] q17x5f2Part0000 q17x5f2Part0001 q17x5f2Part0022
    q17x5f2Part0039)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0041 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0042 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0043 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0044 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0045 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0046 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0047 : Tree := (.leaf [o17x4023,o17x3985])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0048 : Tree := (.leaf [o17x2779,o17x2542])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0049 : Tree := (.split [o17x3894,o17x3875,o17x4065]
    q17x5f2Part0045 q17x5f2Part0046 q17x5f2Part0047 q17x5f2Part0048)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0050 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0051 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0052 : Tree := (.leaf [o17x3053,o17x4065])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0054 : Tree := (.split [o17x2779,o17x2542,o17x3884,o17x4122]
    q17x5f2Part0050 q17x5f2Part0051 q17x5f2Part0052 q17x5f2Part0053)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0055 : Tree := (.split [o17x2512, o17x2488, o17x3879,
    o17x2533, o17x2484, o17x2833, o17x3893, o17x2470,
   o17x2571, o17x2854, o17x2521, o17x2855, o17x2856, o17x2858, o17x2441, o17x2862, o17x2561]
    q17x5f2Part0043 q17x5f2Part0044 q17x5f2Part0049 q17x5f2Part0054)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0056 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0057 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0058 : Tree := (.leaf
    [o17x2488,o17x3879,o17x2533,o17x2484,o17x2441,o17x2862])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0059 : Tree := (.leaf [o17x2514, o17x2782])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0060 : Tree := (.leaf [o17x2533,o17x3877])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0061 : Tree := (.leaf [o17x2533])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0062 : Tree := (.leaf [o17x2782,o17x2773])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0063 : Tree := (.split [o17x2488, o17x2595, o17x2816,
    o17x2484, o17x3886, o17x4037, o17x2862, o17x4114] q17x5f2Part0059 q17x5f2Part0060
    q17x5f2Part0061 q17x5f2Part0062)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0064 : Tree := (.split [o17x2512, o17x4098, o17x2779,
    o17x2794, o17x4105, o17x2534, o17x2833, o17x2541,
   o17x2818, o17x2542, o17x2521, o17x2385, o17x2858, o17x4123, o17x2828, o17x4103, o17x2511]
    q17x5f2Part0056 q17x5f2Part0057 q17x5f2Part0058 q17x5f2Part0063)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0065 : Tree := (.split [o17x3869, o17x3850, o17x2840,
    o17x2399, o17x3975, o17x4106, o17x2379, o17x4099,
   o17x4052, o17x4062, o17x2513, o17x3941, o17x4100, o17x4113, o17x2843, o17x3028, o17x3899,
   o17x2538, o17x3900, o17x4118, o17x4119, o17x4120, o17x2788, o17x3902, o17x4121, o17x2846,
   o17x2847, o17x2848, o17x2443, o17x2411, o17x2579, o17x2820] q17x5f2Part0041 q17x5f2Part0042
    q17x5f2Part0055 q17x5f2Part0064)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0066 : Tree := (.leaf [o17x2773, o17x4103])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0067 : Tree := (.leaf [o17x2876,o17x4129,o17x4103])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0068 : Tree := (.leaf [o17x3850,o17x4002,o17x2876])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0069 : Tree := (.leaf [o17x3937,o17x2730])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0070 : Tree := (.split [o17x4098, o17x2781,
   o17x2873] q17x5f2Part0066 q17x5f2Part0067 q17x5f2Part0068 q17x5f2Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0071 : Tree := (.leaf [o17x4098,o17x3897])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0072 : Tree := (.leaf [o17x4098,o17x2533])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0073 : Tree := (.leaf [o17x4130])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0074 : Tree := (.leaf [o17x4098,o17x4002])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0075 : Tree := (.split
    [o17x3850,o17x3879,o17x2854,o17x4129,o17x4123] q17x5f2Part0071 q17x5f2Part0072
    q17x5f2Part0073 q17x5f2Part0074)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0076 : Tree := (.leaf
    [o17x3937,o17x3879,o17x4099,o17x4002,o17x3984])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0077 : Tree := (.leaf [o17x4098])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0078 : Tree := (.leaf [o17x4098])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0079 : Tree := (.leaf [o17x2658,o17x4099])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0080 : Tree := (.leaf [o17x4098])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0081 : Tree := (.split
    [o17x3937,o17x2730,o17x2781,o17x3946,o17x2878,o17x2854] q17x5f2Part0077 q17x5f2Part0078
    q17x5f2Part0079 q17x5f2Part0080)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0082 : Tree := (.split [o17x2512, o17x2543, o17x2488,
    o17x3915, o17x3962, o17x2816, o17x2399, o17x3975,
   o17x4106, o17x2569, o17x2513, o17x2810, o17x3983, o17x4049, o17x3948, o17x2571, o17x4040,
   o17x4128, o17x2792, o17x2621, o17x2443, o17x2860, o17x2511] q17x5f2Part0070 q17x5f2Part0075
    q17x5f2Part0076 q17x5f2Part0081)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0083 : Tree := (.leaf [o17x2379])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0084 : Tree := (.leaf [o17x2379])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0085 : Tree := (.leaf [o17x2882])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0086 : Tree := (.leaf [o17x3915])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0087 : Tree := (.split [o17x3850, o17x2816, o17x4106,
    o17x2513,
   o17x3900, o17x4130, o17x4120, o17x2860] q17x5f2Part0083 q17x5f2Part0084 q17x5f2Part0085
    q17x5f2Part0086)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0088 : Tree := (.leaf [o17x2542, o17x3900,
   o17x4120])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0089 : Tree := (.leaf [o17x4023,o17x4132,o17x3985,o17x2621])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0090 : Tree := (.leaf [o17x2816,o17x4132,o17x3985])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0091 : Tree := (.leaf [o17x2816,o17x3900,o17x4132])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0092 : Tree := (.split [o17x3850, o17x2533, o17x4106,
    o17x2684, o17x4065, o17x2882] q17x5f2Part0088 q17x5f2Part0089 q17x5f2Part0090
    q17x5f2Part0091)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0093 : Tree := (.leaf
    [o17x3850,o17x3914,o17x4133,o17x2513,o17x2878,o17x4134,o17x4132,o17x2908])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0094 : Tree := (.leaf [o17x3850,
   o17x3900])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0095 : Tree := (.leaf [o17x3850,o17x3900])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0096 : Tree := (.leaf [o17x3937])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0097 : Tree := (.leaf [o17x3937,o17x3900])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0098 : Tree := (.split [o17x3915, o17x2816, o17x4106,
    o17x2871, o17x4132, o17x3984, o17x2860] q17x5f2Part0094 q17x5f2Part0095 q17x5f2Part0096
    q17x5f2Part0097)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0099 : Tree := (.split [o17x2512, o17x2543, o17x2488,
    o17x3879, o17x2399, o17x4099, o17x2569, o17x3941,
   o17x4100, o17x2910, o17x3983, o17x4049, o17x2571, o17x2854, o17x2551, o17x2879, o17x3899,
   o17x4122, o17x2880, o17x2443, o17x4131] q17x5f2Part0087 q17x5f2Part0092 q17x5f2Part0093
    q17x5f2Part0098)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0100 : Tree := (.leaf [o17x2661])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0101 : Tree := (.leaf [o17x2661])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0102 : Tree := (.leaf [o17x2661])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0103 : Tree := (.leaf [o17x2661])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0104 : Tree := (.split [o17x3915, o17x2399] q17x5f2Part0100
    q17x5f2Part0101 q17x5f2Part0102 q17x5f2Part0103)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0105 : Tree := (.leaf [o17x3915])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0106 : Tree := (.leaf [o17x2399])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0107 : Tree := (.leaf [o17x3915])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0108 : Tree := (.leaf [o17x3915])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0109 : Tree := (.split [o17x2661,o17x4053,o17x4100]
    q17x5f2Part0105 q17x5f2Part0106 q17x5f2Part0107 q17x5f2Part0108)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0110 : Tree := (.leaf [o17x3915,o17x2661,o17x3975,o17x3940])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0111 : Tree := (.leaf [o17x3915,o17x2661,o17x3975,o17x3940])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0112 : Tree := (.split [o17x2512, o17x3937, o17x2626,
    o17x2488, o17x3879, o17x4001, o17x2871, o17x2569,
   o17x4002, o17x2513, o17x3941, o17x2910, o17x3983, o17x4049, o17x3948, o17x2878, o17x2571,
   o17x3899, o17x3032, o17x3984] q17x5f2Part0104 q17x5f2Part0109 q17x5f2Part0110
    q17x5f2Part0111)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0113 : Tree := (.leaf [o17x2512, o17x2658, o17x2488,
    o17x2571])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0114 : Tree := (.leaf
    [o17x2512,o17x2488,o17x3879,o17x2569,o17x4049,o17x2571])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0115 : Tree := (.leaf
    [o17x2512,o17x2488,o17x3879,o17x2661,o17x2569,o17x2571])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0116 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0117 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0118 : Tree := (.leaf [o17x2702,o17x3970])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0119 : Tree := (.leaf [o17x3970,o17x2745])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0120 : Tree := (.split
    [o17x2658,o17x2762,o17x2545,o17x2488,o17x2661,o17x2781] q17x5f2Part0116 q17x5f2Part0117
    q17x5f2Part0118 q17x5f2Part0119)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0121 : Tree := (.split [o17x3937, o17x2626, o17x3915,
    o17x2794, o17x2816, o17x3975, o17x3940, o17x2730,
   o17x2513, o17x3941, o17x3942, o17x3943, o17x2877, o17x3979, o17x2842, o17x2980, o17x3946,
   o17x3983, o17x3948, o17x2878, o17x2854, o17x4040, o17x3919, o17x2770, o17x4135, o17x3925,
   o17x3954, o17x3961, o17x3974, o17x4136, o17x3984, o17x4137, o17x4051, o17x2511] q17x5f2Part0113
    q17x5f2Part0114 q17x5f2Part0115 q17x5f2Part0120)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0122 : Tree := (.split [o17x3913, o17x3958, o17x2779,
    o17x2484, o17x2534, o17x2796, o17x2833, o17x4057,
   o17x3996, o17x2818, o17x2521, o17x2855, o17x2864, o17x4124, o17x4115, o17x4116, o17x4125,
   o17x2858, o17x4046, o17x3987, o17x2862, o17x2866, o17x4063, o17x4126, o17x4114, o17x2828,
   o17x4018, o17x2868, o17x4127, o17x4041, o17x2618, o17x2869, o17x2870, o17x4042, o17x2622]
    q17x5f2Part0082 q17x5f2Part0099 q17x5f2Part0112 q17x5f2Part0121)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0123 : Tree := (.leaf [o17x4100])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0124 : Tree := (.leaf [o17x4100])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0125 : Tree := (.leaf [o17x2762])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0127 : Tree := (.split [o17x3960, o17x2397, o17x3939,
    o17x4070, o17x2584, o17x3895, o17x3925] q17x5f2Part0123 q17x5f2Part0124 q17x5f2Part0125
    q17x5f2Part0126)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0128 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0129 : Tree := (.leaf [o17x2512,o17x4105])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0130 : Tree := (.leaf [o17x2512,o17x2762])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0131 : Tree := (.leaf [o17x2762,o17x3925])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0132 : Tree := (.split
    [o17x3960,o17x2397,o17x3988,o17x4100,o17x3895,o17x4145] q17x5f2Part0128 q17x5f2Part0129
    q17x5f2Part0130 q17x5f2Part0131)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0133 : Tree := (.leaf [o17x2397,o17x3895,o17x3925])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0134 : Tree := (.leaf [o17x3958,o17x2569,o17x3895])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0135 : Tree := (.leaf [o17x3958,o17x2569])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0136 : Tree := (.leaf [o17x3958,o17x3925])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0137 : Tree := (.split [o17x3913,o17x2762,o17x2626,o17x2630]
    q17x5f2Part0133 q17x5f2Part0134 q17x5f2Part0135 q17x5f2Part0136)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0138 : Tree := (.leaf [o17x3895])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0139 : Tree := (.leaf [o17x3895])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0140 : Tree := (.leaf [o17x2626])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0141 : Tree := (.leaf [o17x2526])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0142 : Tree := (.split
    [o17x3913,o17x2762,o17x3960,o17x2397,o17x3939,o17x3925] q17x5f2Part0138 q17x5f2Part0139
    q17x5f2Part0140 q17x5f2Part0141)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0143 : Tree := (.split [o17x3937, o17x2658, o17x4098,
    o17x4069, o17x2816,
   o17x4106, o17x2795, o17x3940, o17x2730, o17x2810, o17x3994, o17x3944, o17x4107, o17x2514,
   o17x4078, o17x2800, o17x2818, o17x3946, o17x2878, o17x2831, o17x4115, o17x3918, o17x2809,
   o17x3919, o17x2812, o17x4143, o17x2880, o17x4144, o17x2846, o17x2409, o17x4108] q17x5f2Part0127
    q17x5f2Part0132 q17x5f2Part0137 q17x5f2Part0142)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0144 : Tree := (.leaf [o17x2512, o17x3937, o17x2762,
    o17x4105, o17x2730, o17x3944, o17x4107, o17x4044,
   o17x2835])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0145 : Tree := (.leaf [o17x3914, o17x4044])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0146 : Tree := (.leaf [o17x3850])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0147 : Tree := (.leaf [o17x4049])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0148 : Tree := (.leaf [o17x3937,o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0149 : Tree := (.split [o17x2512, o17x2488, o17x2399,
    o17x4105, o17x2730, o17x2521, o17x2858, o17x4103,
   o17x2511] q17x5f2Part0145 q17x5f2Part0146 q17x5f2Part0147 q17x5f2Part0148)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0150 : Tree := (.leaf [o17x2512,o17x3937,o17x2658,o17x2762])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0151 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0152 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0153 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0154 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0155 : Tree := (.split
    [o17x3937,o17x2658,o17x2762,o17x2730,o17x3979,o17x2812] q17x5f2Part0151 q17x5f2Part0152
    q17x5f2Part0153 q17x5f2Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0156 : Tree := (.split [o17x3913, o17x3958, o17x2626,
    o17x4098, o17x2779, o17x4069, o17x2816, o17x3975,
   o17x4106, o17x2569, o17x2513, o17x2810, o17x4146, o17x2818, o17x3946, o17x3983, o17x2571,
   o17x4040, o17x4125, o17x4114, o17x4144, o17x4147, o17x2846, o17x4148, o17x4149, o17x4108]
    q17x5f2Part0144 q17x5f2Part0149 q17x5f2Part0150 q17x5f2Part0155)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0157 : Tree := (.leaf [o17x2812, o17x4144, o17x2846])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0158 : Tree := (.leaf [o17x4046,o17x2745,o17x4144,o17x2846])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0159 : Tree := (.leaf [o17x2745])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0160 : Tree := (.leaf [o17x2745,o17x2846])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0161 : Tree := (.split [o17x4098, o17x4069] q17x5f2Part0157
    q17x5f2Part0158 q17x5f2Part0159 q17x5f2Part0160)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0162 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0163 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0164 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0165 : Tree := (.leaf [o17x4069,o17x2745])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0166 : Tree := (.split [o17x4098,o17x4046,o17x2862]
    q17x5f2Part0162 q17x5f2Part0163 q17x5f2Part0164 q17x5f2Part0165)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0167 : Tree := (.leaf [o17x4098,o17x3945])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0168 : Tree := (.leaf [o17x2484,o17x2935,o17x4046])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0169 : Tree := (.leaf [o17x2484,o17x2935,o17x3945,o17x4046])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0170 : Tree := (.leaf [o17x2935,o17x3945])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0171 : Tree := (.split
    [o17x2661,o17x2950,o17x3989,o17x2745,o17x2870,o17x3984] q17x5f2Part0167 q17x5f2Part0168
    q17x5f2Part0169 q17x5f2Part0170)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0172 : Tree := (.leaf [o17x4098])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0173 : Tree := (.leaf [o17x4098,o17x2862])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0174 : Tree := (.leaf [o17x2950])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0175 : Tree := (.leaf [o17x3939,o17x3944])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0176 : Tree := (.split
    [o17x2634,o17x3945,o17x2778,o17x2745,o17x3984,o17x3985] q17x5f2Part0172 q17x5f2Part0173
    q17x5f2Part0174 q17x5f2Part0175)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0177 : Tree := (.split [o17x3937, o17x2658, o17x3913,
    o17x2762, o17x3958, o17x2626, o17x2779, o17x2816,
   o17x3940, o17x2730, o17x3941, o17x3979, o17x3916, o17x3946, o17x3983, o17x3947, o17x2878,
   o17x2602, o17x3918, o17x3919, o17x3987, o17x2770, o17x3925, o17x4148, o17x4149, o17x2621]
    q17x5f2Part0161 q17x5f2Part0166 q17x5f2Part0171 q17x5f2Part0176)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0178 : Tree := (.leaf [o17x2397])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0179 : Tree := (.leaf [o17x2397,o17x4144])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0180 : Tree := (.leaf [o17x3958,o17x3916])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0181 : Tree := (.leaf [o17x3938])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0182 : Tree := (.split [o17x3960, o17x4098] q17x5f2Part0178
    q17x5f2Part0179 q17x5f2Part0180 q17x5f2Part0181)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0183 : Tree := (.leaf [o17x3960])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0184 : Tree := (.leaf [o17x4144])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0187 : Tree := (.split [o17x3958,o17x4098,o17x3916,o17x2846]
    q17x5f2Part0183 q17x5f2Part0184 q17x5f2Part0185 q17x5f2Part0186)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0188 : Tree := (.leaf [o17x4098,o17x3959])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0189 : Tree := (.leaf [o17x4098])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0190 : Tree := (.leaf [o17x3938])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0191 : Tree := (.leaf [o17x3938,o17x3951,o17x3959])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0192 : Tree := (.split [o17x3916,o17x3983,o17x2745,o17x4148]
    q17x5f2Part0188 q17x5f2Part0189 q17x5f2Part0190 q17x5f2Part0191)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0193 : Tree := (.leaf [o17x2601])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0195 : Tree := (.leaf [o17x2601])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0196 : Tree := (.leaf [o17x2601])
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0197 : Tree := (.split
    [o17x3958,o17x3938,o17x2514,o17x3916,o17x3951,o17x3959] q17x5f2Part0193 q17x5f2Part0194
    q17x5f2Part0195 q17x5f2Part0196)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0198 : Tree := (.split [o17x3937, o17x2658, o17x3913,
    o17x2762, o17x2626, o17x4069, o17x2816, o17x3939,
   o17x3940, o17x2730, o17x2630, o17x3941, o17x3994, o17x3944, o17x4150, o17x2778, o17x3946,
   o17x2878, o17x3918, o17x3919, o17x2770, o17x3925, o17x3957] q17x5f2Part0182 q17x5f2Part0187
    q17x5f2Part0192 q17x5f2Part0197)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0199 : Tree := (.split [o17x2545, o17x2840, o17x2595,
    o17x2794, o17x2758, o17x2833, o17x2885, o17x2781,
   o17x3943, o17x2877, o17x2564, o17x2842, o17x2980, o17x3948, o17x2542, o17x2843, o17x4138,
   o17x3045, o17x4116, o17x2773, o17x4139, o17x3923, o17x4128, o17x4140, o17x2607, o17x2866,
   o17x4135, o17x2830, o17x4141, o17x2889, o17x2828, o17x3926, o17x3927, o17x2890, o17x4142,
   o17x3986, o17x2873, o17x4051] q17x5f2Part0143 q17x5f2Part0156 q17x5f2Part0177
    q17x5f2Part0198)
/-- Generated certificate helper. -/
noncomputable def q17x5f2Part0200 : Tree := (.split [] q17x5f2Part0040 q17x5f2Part0065
    q17x5f2Part0122 q17x5f2Part0199)

/-- Generated certificate tree. -/
noncomputable def q17x5f2 : Tree := q17x5f2Part0200
theorem okq17x5f2 : (covered 17 dirs17 (2, 5, 5) (0, 1, 0) (1, 0, 1) q17x5f2 |||
  (sunMask% [
      "210001z13/4z37/204008z15/cz16/1z114/218020000000001z23/12801z110/21z113/4z95/4",
      "40004z939/8000000001z90/4002000022z89/800102680068z25/4z49/8z149/10180000008z1",
      "8/4z546/2z153/2z147/12z17/8z13/8z236/104z12/1z324/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
