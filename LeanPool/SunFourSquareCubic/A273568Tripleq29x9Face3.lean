/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x9 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x9f3` for the tripleq29x9face3 case. -/
noncomputable def q29x9f3_part_0000 : Tree := (.leaf [o29x3177, o29x2455,
    o29x9223, o29x3055, o29x3056, o29x8952])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0001 : Tree := (.leaf
    [o29x2798,o29x9223,o29x3056,o29x8952,o29x9091])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0002 : Tree := (.leaf
    [o29x3177,o29x9480,o29x3055,o29x3056,o29x8952])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0003 : Tree := (.leaf
    [o29x3177,o29x2455,o29x9223,o29x9480,o29x3055,o29x3056,o29x3097])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0004 : Tree := (.split [o29x2774, o29x9215, o29x2468,
    o29x9025, o29x9049, o29x3630, o29x2484,
    o29x2953, o29x2537, o29x9478, o29x9479, o29x2718, o29x2508] q29x9f3_part_0000 q29x9f3_part_0001
    q29x9f3_part_0002 q29x9f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0005 : Tree := (.leaf [o29x8940, o29x3630, o29x2484,
    o29x2537])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0006 : Tree := (.leaf [o29x8940,o29x9070,o29x3271,o29x9237])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0007 : Tree := (.leaf
    [o29x2837,o29x9070,o29x9481,o29x9480,o29x9119,o29x3271,o29x9237,o29x2537,o29x2823])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0008 : Tree := (.leaf
    [o29x9480,o29x9482,o29x3630,o29x2484,o29x2953,o29x2537,o29x9479,o29x2823])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0009 : Tree := (.split [o29x2798, o29x2774, o29x9025,
    o29x9049, o29x8952, o29x2482, o29x2718, o29x2508,
   o29x9091] q29x9f3_part_0005 q29x9f3_part_0006 q29x9f3_part_0007 q29x9f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0010 : Tree := (.leaf [o29x3177, o29x3056,
   o29x8952, o29x3630, o29x2484])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0011 : Tree := (.leaf [o29x2837,o29x9070,o29x9481,o29x8952])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0012 : Tree := (.leaf
    [o29x2837,o29x9070,o29x9481,o29x3376,o29x8952])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0013 : Tree := (.leaf
    [o29x3177,o29x2837,o29x3376,o29x3056,o29x3630,o29x2484,o29x9483])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0014 : Tree := (.split [o29x2798, o29x2774, o29x9480,
    o29x9119, o29x9025, o29x9237, o29x9482, o29x2482,
   o29x2953, o29x2537, o29x9479, o29x2823, o29x2718, o29x9091] q29x9f3_part_0010 q29x9f3_part_0011
    q29x9f3_part_0012 q29x9f3_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0015 : Tree := (.leaf [o29x2774, o29x9025,
   o29x2718])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0016 : Tree := (.leaf [o29x2774,o29x9025,o29x2718])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0017 : Tree := (.leaf [o29x3376,o29x9119,o29x9025,o29x2718])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0018 : Tree := (.leaf [o29x3376,o29x9484])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0019 : Tree := (.split [o29x3177, o29x9480, o29x2468,
    o29x3055, o29x3056, o29x3142, o29x3630, o29x2484,
   o29x2537, o29x9478, o29x3097, o29x9462, o29x9479, o29x2823] q29x9f3_part_0015 q29x9f3_part_0016
    q29x9f3_part_0017 q29x9f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0020 : Tree := (.split [o29x8983, o29x2972, o29x3452,
    o29x2636, o29x2643, o29x2517, o29x8986,
    o29x2652, o29x2974, o29x8987, o29x8944, o29x8980, o29x2975, o29x3234, o29x9060, o29x2699,
    o29x3637, o29x9116, o29x3546, o29x9026, o29x2931, o29x2977, o29x3420, o29x3638, o29x2839,
    o29x9235, o29x2779, o29x8955, o29x3591, o29x2949, o29x2955, o29x3359, o29x9112, o29x9475,
    o29x2590, o29x8960, o29x9233, o29x9476, o29x9477, o29x3236, o29x9244, o29x9118, o29x9122,
    o29x9043] q29x9f3_part_0004 q29x9f3_part_0009 q29x9f3_part_0014 q29x9f3_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0021 : Tree := (.leaf [o29x2974, o29x2949])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0022 : Tree := (.leaf [o29x2732,o29x3701])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0023 : Tree := (.leaf [o29x3253,o29x3701])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0024 : Tree := (.leaf [o29x2974,o29x9119,o29x2949,o29x2823])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0025 : Tree := (.split [o29x2972, o29x3452, o29x8940,
    o29x8987, o29x2975, o29x3637, o29x9026, o29x2931, o29x3638,
   o29x9235, o29x8952, o29x8955, o29x2955, o29x8960, o29x3236, o29x9037, o29x3584, o29x2508]
    q29x9f3_part_0021 q29x9f3_part_0022 q29x9f3_part_0023 q29x9f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0026 : Tree := (.leaf [o29x8945, o29x2955, o29x9488])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0027 : Tree := (.leaf [o29x9022,o29x8945])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0028 : Tree := (.leaf [o29x2606])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0029 : Tree := (.leaf [o29x2955,o29x3236,o29x3226,o29x9488])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0030 : Tree := (.split [o29x2732, o29x2758, o29x2456,
    o29x9119, o29x9048, o29x9026, o29x2661, o29x8952,
   o29x2590, o29x3701, o29x3280] q29x9f3_part_0026 q29x9f3_part_0027 q29x9f3_part_0028
    q29x9f3_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0031 : Tree := (.leaf [o29x9026, o29x2949,
   o29x2955, o29x9483, o29x9488])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0032 : Tree := (.leaf [o29x2732,o29x9026,o29x3406])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0033 : Tree := (.leaf [o29x2732,o29x9026,o29x3406])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0034 : Tree := (.leaf
    [o29x2554,o29x3406,o29x2949,o29x2955,o29x9490])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0035 : Tree := (.split [o29x3253, o29x2758, o29x9480,
    o29x9119, o29x3234, o29x9048, o29x2661, o29x8952,
   o29x3285, o29x3236, o29x3226, o29x3701, o29x9489, o29x3280] q29x9f3_part_0031 q29x9f3_part_0032
    q29x9f3_part_0033 q29x9f3_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0036 : Tree := (.leaf [o29x2972, o29x8987, o29x9026,
    o29x2931])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0037 : Tree := (.leaf [o29x3253,o29x9026,o29x9037])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0038 : Tree := (.leaf [o29x3253,o29x9048])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0039 : Tree := (.leaf
    [o29x2972,o29x8987,o29x9026,o29x2931,o29x9482,o29x9479])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0040 : Tree := (.split [o29x9305, o29x2974, o29x9480,
    o29x9491, o29x9119, o29x3234, o29x3637, o29x2977,
   o29x3638, o29x8952, o29x8955, o29x2949, o29x2955, o29x8960, o29x3236, o29x2823] q29x9f3_part_0036
    q29x9f3_part_0037 q29x9f3_part_0038 q29x9f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0041 : Tree := (.split [o29x8983, o29x2837, o29x2798,
    o29x2636, o29x2643, o29x2517, o29x8986, o29x2652,
   o29x9070, o29x9481, o29x2656, o29x8944, o29x8980, o29x2774, o29x2698, o29x9025, o29x9060,
   o29x2699, o29x8990, o29x9067, o29x9116, o29x9049, o29x3271, o29x9237, o29x3420, o29x2839,
   o29x2779, o29x2482, o29x2909, o29x9112, o29x9485, o29x9233, o29x9486, o29x2957, o29x9118,
   o29x9487, o29x9113, o29x9122, o29x2718, o29x9171, o29x9091, o29x2853, o29x9109] q29x9f3_part_0025
    q29x9f3_part_0030 q29x9f3_part_0035 q29x9f3_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0042 : Tree := (.leaf [o29x8987, o29x2774,
   o29x2482, o29x9504])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0043 : Tree := (.leaf [o29x3253,o29x2774])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0044 : Tree := (.leaf [o29x3253,o29x9048])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0045 : Tree := (.leaf [o29x3253,o29x9286])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0046 : Tree := (.split [o29x3177, o29x8983, o29x9305,
    o29x2517, o29x8986, o29x2652,
   o29x3376, o29x3105, o29x3234, o29x9025, o29x9060, o29x3271, o29x2926, o29x9482, o29x8955,
   o29x9485, o29x9503, o29x9475, o29x9479, o29x9118, o29x2718] q29x9f3_part_0042 q29x9f3_part_0043
    q29x9f3_part_0044 q29x9f3_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0047 : Tree := (.leaf [o29x3376,
   o29x8944, o29x2774, o29x8955, o29x2949, o29x2955, o29x2853])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0048 : Tree := (.leaf [o29x2774,o29x3245,o29x2661])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0049 : Tree := (.leaf [o29x3286,o29x3376,o29x3245,o29x3172])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0050 : Tree := (.leaf
    [o29x3177,o29x3376,o29x8944,o29x9482,o29x8955,o29x9479,o29x9507,o29x3172])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0051 : Tree := (.split [o29x8983, o29x3253, o29x8985,
    o29x2636, o29x2517, o29x2652, o29x2758, o29x2656,
   o29x8980, o29x3234, o29x2698, o29x9060, o29x9048, o29x9049, o29x9099, o29x3271, o29x2482,
   o29x9505, o29x9490, o29x2957, o29x9506, o29x9118, o29x9487, o29x9171] q29x9f3_part_0047
    q29x9f3_part_0048 q29x9f3_part_0049 q29x9f3_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0052 : Tree := (.leaf [o29x9284,
   o29x2558, o29x8985, o29x2517, o29x2652, o29x2656, o29x3105, o29x9060])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0053 : Tree := (.leaf [o29x8983,o29x2517,o29x3245])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0054 : Tree := (.leaf
    [o29x9284,o29x8985,o29x3245,o29x3086,o29x3571])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0055 : Tree := (.leaf
    [o29x9284,o29x2517,o29x2652,o29x3263,o29x3105,o29x9060,o29x3086,o29x3571,o29x3563])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0056 : Tree := (.split [o29x3177, o29x2732, o29x2758,
    o29x3376, o29x9078, o29x9508, o29x2566, o29x9509,
   o29x3175, o29x9510, o29x9503, o29x9133, o29x9014, o29x9479, o29x9511, o29x9118, o29x9487,
   o29x9512, o29x3574, o29x9507, o29x2718, o29x9373, o29x9355, o29x3172] q29x9f3_part_0052
    q29x9f3_part_0053 q29x9f3_part_0054 q29x9f3_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0057 : Tree := (.leaf [o29x9286,
   o29x8986, o29x8955, o29x9510, o29x9484])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0058 : Tree := (.leaf
    [o29x2558,o29x8986,o29x3271,o29x2842,o29x9510])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0059 : Tree := (.leaf
    [o29x2732,o29x2558,o29x3086,o29x9510,o29x3571,o29x9515])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0060 : Tree := (.leaf
    [o29x2732,o29x9286,o29x3086,o29x3571,o29x9478])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0061 : Tree := (.split [o29x9284, o29x9245, o29x3253,
    o29x9305, o29x2517, o29x2652, o29x3263, o29x3376,
   o29x3105, o29x8980, o29x9060, o29x9048, o29x8990, o29x2977, o29x3055, o29x3059, o29x2537,
   o29x9475, o29x9479, o29x9118, o29x3574, o29x9507, o29x9513, o29x9514] q29x9f3_part_0057
    q29x9f3_part_0058 q29x9f3_part_0059 q29x9f3_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0062 : Tree := (.split [o29x2837, o29x2798, o29x2554,
    o29x2643, o29x9070, o29x9481, o29x9085, o29x3210,
   o29x9480, o29x9491, o29x9119, o29x2699, o29x9067, o29x3546, o29x3566, o29x9237, o29x9492,
   o29x3406, o29x3547, o29x2779, o29x3655, o29x9493, o29x9494, o29x9132, o29x9112, o29x3198,
   o29x9233, o29x3285, o29x9495, o29x9207, o29x3226, o29x9486, o29x9496, o29x3562, o29x2968,
   o29x9497, o29x9498, o29x9122, o29x2823, o29x9499, o29x3584, o29x9489, o29x9091, o29x9500,
   o29x9501, o29x9502] q29x9f3_part_0046 q29x9f3_part_0051 q29x9f3_part_0056 q29x9f3_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0063 : Tree := (.leaf [o29x2511, o29x2931])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0064 : Tree := (.leaf [o29x8983,o29x2837,o29x2931,o29x9483])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0065 : Tree := (.leaf [o29x2837,o29x9492,o29x3406,o29x9132])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0066 : Tree := (.leaf [o29x3406,o29x2779,o29x3010,o29x3441])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0067 : Tree := (.split [o29x9284, o29x9018, o29x9286,
    o29x8986, o29x2594, o29x3263,
   o29x9522, o29x2839, o29x9377, o29x3630, o29x8955, o29x2484, o29x9484, o29x9244] q29x9f3_part_0063
    q29x9f3_part_0064 q29x9f3_part_0065 q29x9f3_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0068 : Tree := (.leaf [o29x8983, o29x9025, o29x2931,
    o29x2484,
   o29x9485, o29x2718])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0069 : Tree := (.leaf
    [o29x8983,o29x2798,o29x9025,o29x2931,o29x2718])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0070 : Tree := (.leaf
    [o29x9284,o29x9286,o29x9510,o29x9484,o29x9495,o29x9486,o29x2718])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0071 : Tree := (.leaf
    [o29x9284,o29x9286,o29x9522,o29x3630,o29x9510,o29x9484])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0072 : Tree := (.split [o29x2837, o29x2558, o29x8986,
    o29x2594, o29x3637, o29x9237, o29x3406, o29x9132,
   o29x9244, o29x9122, o29x3395, o29x9281] q29x9f3_part_0068 q29x9f3_part_0069 q29x9f3_part_0070
    q29x9f3_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0073 : Tree := (.leaf [o29x2594, o29x3630, o29x9132])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0074 : Tree := (.leaf
    [o29x2594,o29x9132,o29x9495,o29x9244,o29x9486])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0075 : Tree := (.leaf [o29x3086,o29x9495,o29x9486])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0076 : Tree := (.leaf [o29x2594,o29x3630,o29x9495])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0077 : Tree := (.split [o29x9284, o29x2837, o29x9286,
    o29x3637, o29x9522, o29x9237, o29x9492, o29x3406,
   o29x9484, o29x9122, o29x9281] q29x9f3_part_0073 q29x9f3_part_0074 q29x9f3_part_0075
    q29x9f3_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0078 : Tree := (.leaf [o29x2458, o29x2484, o29x3010])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0079 : Tree := (.leaf [o29x2458,o29x2484])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0080 : Tree := (.leaf [o29x3010,o29x3225])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0081 : Tree := (.leaf [o29x9299,o29x2484,o29x3010])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0082 : Tree := (.split [o29x9284, o29x2837, o29x9286,
    o29x2594, o29x9249, o29x9287, o29x3637, o29x9522,
   o29x9492, o29x3406, o29x3630, o29x8955, o29x9484] q29x9f3_part_0078 q29x9f3_part_0079
    q29x9f3_part_0080 q29x9f3_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0083 : Tree := (.split [o29x3177, o29x2972, o29x3452,
    o29x2554, o29x2643, o29x2517, o29x2652, o29x2946,
   o29x9516, o29x8987, o29x3376, o29x3105, o29x8980, o29x3210, o29x9480, o29x9491, o29x9517,
   o29x9119, o29x3443, o29x3234, o29x9060, o29x8990, o29x2926, o29x2977, o29x3055, o29x3056,
   o29x2475, o29x9028, o29x3059, o29x3547, o29x3655, o29x2537, o29x9494, o29x3359, o29x2673,
   o29x9112, o29x9478, o29x9518, o29x9475, o29x9233, o29x3285, o29x9519, o29x9520, o29x9479,
   o29x3226, o29x9295, o29x9511, o29x3562, o29x9118, o29x2823, o29x9504, o29x9521, o29x9513,
   o29x9514, o29x2816] q29x9f3_part_0067 q29x9f3_part_0072 q29x9f3_part_0077 q29x9f3_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0084 : Tree := (.split [o29x9017, o29x8982, o29x9123,
    o29x2973, o29x9084, o29x2947, o29x2742,
    o29x3266, o29x9075, o29x2596, o29x2822, o29x9021, o29x9086, o29x8988, o29x2547, o29x9234,
    o29x3525, o29x9124, o29x3418, o29x3527, o29x2806, o29x2736, o29x3530, o29x9229, o29x2703,
    o29x9100, o29x2778, o29x9125, o29x2737, o29x2948, o29x3257, o29x9463, o29x3533, o29x2601,
    o29x3281, o29x9464, o29x2589, o29x9241, o29x9465, o29x2578, o29x9466, o29x9232, o29x9467,
    o29x9468, o29x9469, o29x3536, o29x9470, o29x9471, o29x2612, o29x9003, o29x2958, o29x9472,
    o29x3640, o29x9473, o29x9004, o29x9220, o29x9210, o29x9474, o29x9044, o29x2961, o29x9080,
    o29x3541] q29x9f3_part_0020 q29x9f3_part_0041 q29x9f3_part_0062 q29x9f3_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0085 : Tree := (.leaf [o29x2643, o29x9086, o29x9124,
    o29x8990])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0086 : Tree := (.leaf [o29x9086,o29x3680,o29x3598])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0087 : Tree := (.leaf [o29x9086,o29x3245,o29x3406,o29x2589])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0088 : Tree := (.leaf [o29x2643,o29x9086,o29x9124,o29x8990])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0089 : Tree := (.split [o29x2636,
   o29x3284, o29x2456, o29x9022, o29x8945, o29x2774, o29x2606, o29x2778, o29x8952, o29x9125,
   o29x9038, o29x9118] q29x9f3_part_0085 q29x9f3_part_0086 q29x9f3_part_0087 q29x9f3_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0090 : Tree := (.leaf [o29x3284, o29x8952])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0091 : Tree := (.leaf [o29x3604,o29x8952,o29x2717])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0093 : Tree := (.leaf [o29x8952,o29x9125])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0094 : Tree := (.split [o29x2636, o29x2456, o29x9086,
    o29x9022, o29x8945, o29x2774, o29x3245, o29x2606,
   o29x2778, o29x9088, o29x9038, o29x3680, o29x3598] q29x9f3_part_0090 q29x9f3_part_0091
    q29x9f3_part_0092 q29x9f3_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0095 : Tree := (.leaf [o29x9022, o29x2774, o29x9125,
    o29x9003])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0096 : Tree := (.leaf [o29x9096,o29x9022,o29x2774,o29x2814])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0097 : Tree := (.leaf [o29x9096,o29x9022,o29x2774,o29x2814])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0098 : Tree := (.leaf [o29x2774,o29x9531,o29x9003,o29x9118])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0099 : Tree := (.split [o29x2636, o29x2456, o29x9086,
    o29x3245, o29x2606, o29x3406, o29x2778, o29x2589,
   o29x2612] q29x9f3_part_0095 q29x9f3_part_0096 q29x9f3_part_0097 q29x9f3_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0100 : Tree := (.leaf [o29x9124, o29x8952])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0101 : Tree := (.leaf [o29x3245,o29x8952])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0102 : Tree := (.leaf [o29x3245])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0103 : Tree := (.leaf [o29x9124,o29x3245,o29x3236])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0104 : Tree := (.split [o29x2636, o29x3284, o29x9086,
    o29x2774, o29x2606, o29x3406, o29x2778, o29x9125,
   o29x2589, o29x9038, o29x9003, o29x9118, o29x9489] q29x9f3_part_0100 q29x9f3_part_0101
    q29x9f3_part_0102 q29x9f3_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0105 : Tree := (.split [o29x2732, o29x8983, o29x9017,
   o29x8982, o29x8985, o29x9123, o29x8940, o29x2652, o29x2825, o29x2656, o29x2822, o29x9021,
   o29x8980, o29x8988, o29x9234, o29x3525, o29x2775, o29x9060, o29x2699, o29x3530, o29x8947,
   o29x9067, o29x9049, o29x9026, o29x8950, o29x9099, o29x2661, o29x2779, o29x9110, o29x2948,
   o29x9073, o29x9111, o29x3257, o29x3622, o29x2607, o29x2590, o29x9039, o29x2959, o29x8970,
   o29x9210, o29x9122, o29x2748, o29x9042, o29x9115, o29x9044, o29x2961] q29x9f3_part_0089
    q29x9f3_part_0094 q29x9f3_part_0099 q29x9f3_part_0104)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0106 : Tree := (.leaf [o29x8939,
   o29x2636, o29x8997])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0107 : Tree := (.leaf
    [o29x8939,o29x9077,o29x2636,o29x2653,o29x3295])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0108 : Tree := (.leaf
    [o29x9077,o29x3295,o29x2699,o29x2814,o29x3615])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0109 : Tree := (.leaf
    [o29x2636,o29x2822,o29x2699,o29x8997,o29x3283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0110 : Tree := (.split [o29x3604, o29x8982, o29x2456,
   o29x9096, o29x8988, o29x9060, o29x3622, o29x9122, o29x9115, o29x2720] q29x9f3_part_0106
    q29x9f3_part_0107 q29x9f3_part_0108 q29x9f3_part_0109)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0111 : Tree := (.leaf [o29x2653])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0112 : Tree := (.leaf [o29x9069])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0113 : Tree := (.leaf [o29x9069])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0115 : Tree := (.split [o29x2805, o29x8982, o29x9077,
    o29x2456, o29x9096, o29x8988, o29x3295, o29x2814] q29x9f3_part_0111 q29x9f3_part_0112
    q29x9f3_part_0113 q29x9f3_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0116 : Tree := (.leaf [o29x8982,
   o29x2456, o29x8988])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0117 : Tree := (.leaf [o29x2456,o29x3268,o29x2532])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0118 : Tree := (.leaf [o29x3286,o29x3268,o29x2532])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0119 : Tree := (.leaf [o29x3286,o29x3268])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0120 : Tree := (.split [o29x2805, o29x9077, o29x9096,
    o29x3295, o29x2814, o29x2808, o29x9105] q29x9f3_part_0116 q29x9f3_part_0117 q29x9f3_part_0118
    q29x9f3_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0121 : Tree := (.leaf [o29x3604, o29x2636, o29x2456,
    o29x2822, o29x3622, o29x9115])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0122 : Tree := (.leaf [o29x2805,o29x2456,o29x3295])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0123 : Tree := (.leaf [o29x2805,o29x3286,o29x2456,o29x3295])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0124 : Tree := (.leaf
    [o29x2456,o29x2822,o29x9060,o29x2483,o29x9351,o29x9122,o29x9115])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0125 : Tree := (.split [o29x8982, o29x9096, o29x8988,
    o29x2699, o29x2814, o29x9093, o29x3197, o29x9014,
   o29x3283] q29x9f3_part_0121 q29x9f3_part_0122 q29x9f3_part_0123 q29x9f3_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0126 : Tree := (.split [o29x2732, o29x8983, o29x9017,
    o29x8985, o29x8940, o29x2652, o29x2825, o29x2656,
   o29x9021, o29x9086, o29x9022, o29x2775, o29x3245, o29x9087, o29x3582, o29x3530, o29x8947,
   o29x9067, o29x9049, o29x9026, o29x8950, o29x2606, o29x2800, o29x9099, o29x3406, o29x2778,
   o29x2737, o29x2807, o29x2779, o29x9110, o29x9073, o29x9532, o29x2607, o29x2783, o29x2784,
   o29x2873, o29x2578, o29x9533, o29x2745, o29x2605, o29x3259, o29x2612, o29x2966, o29x8970,
   o29x3680, o29x2717, o29x2748, o29x9042, o29x9044] q29x9f3_part_0110 q29x9f3_part_0115
    q29x9f3_part_0120 q29x9f3_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0127 : Tree := (.leaf [o29x8982, o29x9123, o29x2606])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0128 : Tree := (.leaf [o29x8982,o29x3295,o29x2606])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0129 : Tree := (.leaf [o29x9344,o29x3268,o29x9049,o29x2808])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0130 : Tree := (.leaf [o29x8982,o29x9123])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0131 : Tree := (.split [o29x9017, o29x8996,
   o29x9026, o29x8950, o29x9489] q29x9f3_part_0127 q29x9f3_part_0128 q29x9f3_part_0129
    q29x9f3_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0132 : Tree := (.leaf [o29x9026, o29x2606,
   o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0133 : Tree := (.leaf [o29x2532,o29x9026,o29x2606])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0134 : Tree := (.leaf [o29x3684,o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0135 : Tree := (.leaf [o29x9026,o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0136 : Tree := (.split [o29x9017, o29x3295, o29x3268,
    o29x2808, o29x8950, o29x9535] q29x9f3_part_0132 q29x9f3_part_0133 q29x9f3_part_0134
    q29x9f3_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0137 : Tree := (.leaf [o29x8950, o29x3579])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0138 : Tree := (.leaf [o29x9077,o29x2808,o29x8950,o29x3579])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0139 : Tree := (.leaf [o29x9077,o29x3288])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0140 : Tree := (.leaf [o29x9375,o29x3175,o29x3579])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0141 : Tree := (.split [o29x2947, o29x9344, o29x3266,
    o29x3268, o29x9536, o29x9047, o29x9537, o29x9535,
   o29x9489] q29x9f3_part_0137 q29x9f3_part_0138 q29x9f3_part_0139 q29x9f3_part_0140)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0142 : Tree := (.leaf [o29x3525, o29x8950, o29x3175,
    o29x9539])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0143 : Tree := (.leaf [o29x9047,o29x8950,o29x9535])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0144 : Tree := (.leaf [o29x9047,o29x3175,o29x9539,o29x9535])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0145 : Tree := (.leaf
    [o29x3525,o29x9047,o29x3175,o29x9539,o29x9535])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0146 : Tree := (.split [o29x2947, o29x9344, o29x3266,
    o29x3268, o29x3246, o29x9537, o29x9489, o29x9538] q29x9f3_part_0142 q29x9f3_part_0143
    q29x9f3_part_0144 q29x9f3_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0147 : Tree := (.split [o29x2805, o29x2732, o29x8983,
    o29x3286, o29x8985, o29x9096, o29x2825, o29x2775,
   o29x3245, o29x9023, o29x9024, o29x2814, o29x9093, o29x9099, o29x3406, o29x2665, o29x2668,
   o29x3197, o29x2745, o29x2605, o29x3680, o29x9534, o29x3283] q29x9f3_part_0131 q29x9f3_part_0136
    q29x9f3_part_0141 q29x9f3_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0148 : Tree := (.leaf [o29x2774, o29x3210, o29x9124,
    o29x3582, o29x9039, o29x2612, o29x9118,
   o29x9171])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0149 : Tree := (.leaf
    [o29x3582,o29x9026,o29x8950,o29x2606,o29x3622,o29x9039,o29x9118])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0150 : Tree := (.leaf [o29x3286,o29x9124,o29x9491,o29x3582])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0151 : Tree := (.leaf
    [o29x3286,o29x9124,o29x9491,o29x9118,o29x3615])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0152 : Tree := (.split [o29x2732,
   o29x8983, o29x2973, o29x2636, o29x2554, o29x2652, o29x2656, o29x2547, o29x9060, o29x8947,
   o29x9049, o29x9073, o29x9531, o29x9003, o29x8970, o29x2748, o29x9115, o29x9044, o29x2961,
   o29x3172] q29x9f3_part_0148 q29x9f3_part_0149 q29x9f3_part_0150 q29x9f3_part_0151)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0153 : Tree := (.leaf [o29x2636, o29x9060, o29x9026,
    o29x9531,
   o29x9538])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0154 : Tree := (.leaf
    [o29x9096,o29x9060,o29x2814,o29x9026,o29x2606,o29x9532,o29x9351,o29x9544])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0155 : Tree := (.leaf
    [o29x9096,o29x2814,o29x9026,o29x9532,o29x9351,o29x9544,o29x3172])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0156 : Tree := (.leaf
    [o29x9532,o29x9531,o29x9351,o29x9545,o29x9544,o29x3584,o29x3172])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0157 : Tree := (.split [o29x2732, o29x8983, o29x3286,
    o29x2652, o29x2656, o29x2775, o29x3582, o29x8947,
   o29x9073, o29x3197, o29x8970, o29x2748] q29x9f3_part_0153 q29x9f3_part_0154 q29x9f3_part_0155
    q29x9f3_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0158 : Tree := (.leaf [o29x2973, o29x9491, o29x8947,
    o29x9531, o29x2748])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0159 : Tree := (.leaf [o29x2805,o29x2814])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0160 : Tree := (.leaf [o29x2805,o29x2814])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0161 : Tree := (.leaf
    [o29x2973,o29x9491,o29x3655,o29x9531,o29x2748])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0162 : Tree := (.split [o29x2732, o29x8983, o29x3286,
    o29x2775, o29x9073, o29x9532, o29x9546, o29x9547,
   o29x3197, o29x2821, o29x9351, o29x9545, o29x9544, o29x3615, o29x3584, o29x3172] q29x9f3_part_0158
    q29x9f3_part_0159 q29x9f3_part_0160 q29x9f3_part_0161)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0163 : Tree := (.leaf [o29x8983, o29x9073, o29x9118,
    o29x2748])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0164 : Tree := (.leaf [o29x8983,o29x9073,o29x9351,o29x2748])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0165 : Tree := (.leaf [o29x9018,o29x9351])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0166 : Tree := (.leaf [o29x9284, o29x9245, o29x9285,
    o29x3376, o29x3547, o29x9207, o29x9133, o29x9479,
   o29x9511, o29x9507, o29x9373])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0167 : Tree := (.split [o29x2732, o29x3286, o29x2973,
    o29x2554, o29x3266, o29x3210, o29x2547, o29x9124,
   o29x9480, o29x9491, o29x3175, o29x2737, o29x3655, o29x9548, o29x9531, o29x9546, o29x9469,
   o29x3402, o29x3226, o29x9473, o29x3562, o29x9544, o29x9497, o29x3615, o29x9499, o29x3584,
   o29x9355, o29x9501, o29x9502, o29x3172] q29x9f3_part_0163 q29x9f3_part_0164 q29x9f3_part_0165
    q29x9f3_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0168 : Tree := (.split [o29x9017, o29x8982, o29x8985,
    o29x9123, o29x2947, o29x2825, o29x2822, o29x9086,
   o29x9071, o29x8988, o29x9234, o29x3525, o29x3245, o29x2699, o29x3530, o29x9067, o29x9099,
   o29x3271, o29x9522, o29x9237, o29x3406, o29x2778, o29x2807, o29x2779, o29x2948, o29x9111,
   o29x3257, o29x2668, o29x9463, o29x9540, o29x3274, o29x9541, o29x3533, o29x2601, o29x9542,
   o29x2607, o29x2589, o29x9543, o29x9466, o29x9468, o29x9233, o29x9014, o29x3259, o29x3640,
   o29x9496, o29x2966, o29x2959, o29x2968, o29x9512, o29x9122, o29x9489] q29x9f3_part_0152
    q29x9f3_part_0157 q29x9f3_part_0162 q29x9f3_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0169 : Tree := (.split [o29x2837, o29x2798, o29x3253,
    o29x9084, o29x2742, o29x2758, o29x9070, o29x9481,
   o29x9085, o29x9078, o29x9119, o29x2659, o29x2698, o29x2806, o29x2566, o29x9048, o29x2548,
   o29x3566, o29x9201, o29x2836, o29x9100, o29x9240, o29x9523, o29x9524, o29x9095, o29x9525,
   o29x3569, o29x2842, o29x9526, o29x3243, o29x9510, o29x3571, o29x2672, o29x9132, o29x2755,
   o29x3415, o29x9490, o29x9527, o29x2896, o29x9036, o29x9528, o29x2936, o29x9244, o29x9486,
   o29x9472, o29x9170, o29x9529, o29x9192, o29x9487, o29x9530, o29x3574, o29x3701, o29x2823,
   o29x2718, o29x9091, o29x9080, o29x3302, o29x3280] q29x9f3_part_0105 q29x9f3_part_0126
    q29x9f3_part_0147 q29x9f3_part_0168)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0170 : Tree := (.leaf [o29x9021, o29x2547, o29x9469,
    o29x9511, o29x9507,
   o29x9373])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0171 : Tree := (.leaf
    [o29x9018,o29x9021,o29x2547,o29x9375,o29x9351])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0172 : Tree := (.leaf [o29x9299,o29x3604,o29x9375,o29x3369])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0173 : Tree := (.leaf [o29x9021,o29x2547,o29x9375,o29x9511])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0174 : Tree := (.split [o29x9284, o29x9245, o29x9123,
    o29x2554, o29x9285, o29x9084, o29x3263, o29x3376, o29x8988,
   o29x9124, o29x9048, o29x3530, o29x2737, o29x2948, o29x9111, o29x2601, o29x9531, o29x9490,
   o29x9479, o29x9473, o29x2689] q29x9f3_part_0170 q29x9f3_part_0171 q29x9f3_part_0172
    q29x9f3_part_0173)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0175 : Tree := (.leaf [o29x9299, o29x9284, o29x8982,
    o29x2768, o29x3530,
   o29x9531])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0176 : Tree := (.leaf
    [o29x2805,o29x2768,o29x8985,o29x2742,o29x3684,o29x9547,o29x2745,o29x9534])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0177 : Tree := (.leaf
    [o29x9299,o29x2805,o29x2768,o29x9047,o29x3273,o29x2745,o29x3230,o29x9534])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0178 : Tree := (.leaf [o29x9299,o29x9284,o29x2805,o29x9248])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0179 : Tree := (.split [o29x2798, o29x9018, o29x9123,
    o29x9084, o29x9375, o29x2566, o29x9048, o29x9099,
   o29x2548, o29x2828, o29x3590, o29x3508, o29x9555, o29x2948, o29x9556, o29x3676, o29x9525,
   o29x9557, o29x2589, o29x9052, o29x2821, o29x9490, o29x9351, o29x9170, o29x9558, o29x9497,
   o29x2748, o29x2718, o29x9091] q29x9f3_part_0175 q29x9f3_part_0176 q29x9f3_part_0177
    q29x9f3_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0180 : Tree := (.leaf [o29x9284, o29x9018, o29x3587])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0181 : Tree := (.leaf
    [o29x9018,o29x9096,o29x9047,o29x2994,o29x3065,o29x9525,o29x3587])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0182 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0183 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0184 : Tree := (.split [o29x9299, o29x2805, o29x9285,
    o29x9084, o29x9248, o29x9375, o29x3308, o29x9099,
   o29x9255, o29x9492, o29x3590, o29x3508, o29x3358, o29x9555, o29x3273, o29x3676, o29x9559,
   o29x3230, o29x3140, o29x9560] q29x9f3_part_0180 q29x9f3_part_0181 q29x9f3_part_0182
    q29x9f3_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0185 : Tree := (.leaf [o29x9124, o29x3530])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0186 : Tree := (.leaf [o29x9124])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0187 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0188 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0189 : Tree := (.split [o29x9299, o29x9284, o29x9245,
    o29x3604, o29x9123, o29x9248, o29x9375, o29x3508,
   o29x3369] q29x9f3_part_0185 q29x9f3_part_0186 q29x9f3_part_0187 q29x9f3_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0190 : Tree := (.split [o29x2837, o29x2973, o29x9230,
    o29x9085, o29x2822, o29x9086,
   o29x9078, o29x3210, o29x9234, o29x3525, o29x9491, o29x3580, o29x9023, o29x3053, o29x3246,
   o29x2659, o29x9553, o29x2736, o29x2699, o29x3086, o29x9100, o29x3175, o29x9235, o29x2778,
   o29x2807, o29x9554, o29x9523, o29x2933, o29x3655, o29x3257, o29x2667, o29x2668, o29x9539,
   o29x3533, o29x9542, o29x9543, o29x2896, o29x3536, o29x9545, o29x9242, o29x9074, o29x3226,
   o29x3562, o29x9192, o29x9122, o29x3574, o29x2823, o29x3584, o29x9079, o29x9501] q29x9f3_part_0174
    q29x9f3_part_0179 q29x9f3_part_0184 q29x9f3_part_0189)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0191 : Tree := (.leaf [o29x8985, o29x2742, o29x9240])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0192 : Tree := (.leaf [o29x8985,o29x2742,o29x9240])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0193 : Tree := (.leaf [o29x8985,o29x3273,o29x3230,o29x9105])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0194 : Tree := (.leaf
    [o29x8985,o29x3525,o29x3126,o29x3273,o29x2667,o29x3230])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0195 : Tree := (.split [o29x2768, o29x9018, o29x3246,
    o29x3083, o29x9539, o29x3533, o29x9546,
   o29x9563, o29x3680] q29x9f3_part_0191 q29x9f3_part_0192 q29x9f3_part_0193 q29x9f3_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0196 : Tree := (.leaf [o29x8983,
   o29x2742, o29x3246, o29x9240, o29x9539])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0197 : Tree := (.leaf [o29x8983,o29x9077,o29x2742,o29x9240])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0198 : Tree := (.leaf [o29x9197,o29x8983])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0199 : Tree := (.leaf
    [o29x3246,o29x3358,o29x3273,o29x9539,o29x3533,o29x3230])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0200 : Tree := (.split [o29x2768, o29x9018, o29x8985,
    o29x9093, o29x3083, o29x3680, o29x9105] q29x9f3_part_0196 q29x9f3_part_0197 q29x9f3_part_0198
    q29x9f3_part_0199)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0201 : Tree := (.leaf [o29x9018,
   o29x3126])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0202 : Tree := (.leaf [o29x9018])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0203 : Tree := (.leaf [o29x9299,o29x3126,o29x3086])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0204 : Tree := (.leaf [o29x9299,o29x3126,o29x3086])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0205 : Tree := (.split [o29x9197, o29x3308, o29x3065,
    o29x2900, o29x3358, o29x3533, o29x9105] q29x9f3_part_0201 q29x9f3_part_0202 q29x9f3_part_0203
    q29x9f3_part_0204)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0206 : Tree := (.leaf [o29x2768,
   o29x9018, o29x3525, o29x3140])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0207 : Tree := (.leaf [o29x2768,o29x9018,o29x3680,o29x9105])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0208 : Tree := (.leaf [o29x9197,o29x3140,o29x9560,o29x9105])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0209 : Tree := (.leaf [o29x9248,o29x3525,o29x3140,o29x9560])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0210 : Tree := (.split [o29x9299, o29x9285, o29x3308,
    o29x3053, o29x3246, o29x3126, o29x3065, o29x3086,
   o29x3358, o29x3257, o29x3273, o29x9539, o29x9335, o29x2896, o29x3230] q29x9f3_part_0206
    q29x9f3_part_0207 q29x9f3_part_0208 q29x9f3_part_0209)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0211 : Tree := (.split [o29x2805, o29x2837, o29x2798,
    o29x9084, o29x9096, o29x9360, o29x9078, o29x2775,
   o29x9375, o29x9536, o29x3580, o29x9023, o29x9047, o29x2659, o29x2698, o29x9024, o29x2814,
   o29x2800, o29x9099, o29x2828, o29x3567, o29x9509, o29x3590, o29x3508, o29x2836, o29x9100,
   o29x3175, o29x2778, o29x2807, o29x9525, o29x2668, o29x9559, o29x9542, o29x3684, o29x9532,
   o29x9561, o29x9535, o29x9543, o29x2745, o29x2678, o29x9170, o29x9558, o29x9534, o29x9562,
   o29x3283] q29x9f3_part_0195 q29x9f3_part_0200 q29x9f3_part_0205 q29x9f3_part_0210)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0212 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0213 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0214 : Tree := (.split [o29x2732, o29x3286, o29x2947,
    o29x9344, o29x2758, o29x2770, o29x9000, o29x3266,
   o29x9481, o29x9508, o29x3268, o29x3245, o29x2806, o29x3554, o29x9067, o29x9072, o29x9549,
   o29x3215, o29x2955, o29x3571, o29x9378, o29x9548, o29x9088, o29x9537, o29x9464, o29x3595,
   o29x3197, o29x3415, o29x3414, o29x3660, o29x3163, o29x9550, o29x9476, o29x9528, o29x9529,
   o29x3561, o29x9551, o29x9544, o29x3665, o29x3555, o29x9552, o29x9113, o29x9512, o29x9385,
   o29x3615, o29x9499, o29x9489, o29x3392, o29x3597, o29x9355, o29x3598, o29x9538, o29x3279,
   o29x9109, o29x3280] q29x9f3_part_0190 q29x9f3_part_0211 q29x9f3_part_0212 q29x9f3_part_0213)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0215 : Tree := (.leaf [o29x9299, o29x2742, o29x2594,
    o29x8955, o29x9466, o29x9233, o29x3416,
   o29x9400])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0216 : Tree := (.leaf
    [o29x2643,o29x2742,o29x9021,o29x9237,o29x9028,o29x9465,o29x9466,o29x9233])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0217 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0218 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0219 : Tree := (.split [o29x2837, o29x9123, o29x3173,
    o29x3072, o29x2517, o29x2652, o29x9239, o29x8988, o29x2547,
   o29x3443, o29x3637, o29x2475, o29x9256, o29x2948, o29x3630, o29x9463, o29x3010, o29x9475,
   o29x3640] q29x9f3_part_0215 q29x9f3_part_0216 q29x9f3_part_0217 q29x9f3_part_0218)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0220 : Tree := (.leaf [o29x2652, o29x3637, o29x2475,
    o29x3630])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0221 : Tree := (.leaf [o29x2652,o29x2475])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0222 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0223 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0224 : Tree := (.split [o29x2732, o29x2837, o29x9123,
    o29x2517, o29x2596, o29x9085, o29x9021, o29x2547,
   o29x3443, o29x9060, o29x2699, o29x3086, o29x2948, o29x3533, o29x9495, o29x9118] q29x9f3_part_0220
    q29x9f3_part_0221 q29x9f3_part_0222 q29x9f3_part_0223)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0225 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0226 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0227 : Tree := (.split [o29x9305,
   o29x2973, o29x2554, o29x9286, o29x9084, o29x2585, o29x3266, o29x9075, o29x9249, o29x8996,
   o29x9516, o29x3051, o29x9250, o29x9569, o29x9086, o29x3105, o29x9234, o29x9124, o29x9517,
   o29x2528, o29x9216, o29x2926, o29x9522, o29x9307, o29x9229, o29x3059, o29x2703, o29x8997,
   o29x9100, o29x9377, o29x3616, o29x2778, o29x9125, o29x2933, o29x2537, o29x3281, o29x3617,
   o29x9112, o29x9537, o29x9484, o29x9519, o29x3225, o29x3226, o29x9472, o29x9473, o29x9511,
   o29x3367, o29x9004, o29x9504, o29x9521, o29x9500, o29x9513, o29x2816, o29x3541] q29x9f3_part_0219
    q29x9f3_part_0224 q29x9f3_part_0225 q29x9f3_part_0226)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0228 : Tree := (.leaf [o29x9286, o29x2517, o29x9060,
    o29x9377, o29x9475])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0229 : Tree := (.leaf [o29x2517,o29x9060,o29x9067,o29x3574])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0230 : Tree := (.leaf
    [o29x2517,o29x2990,o29x9067,o29x9374,o29x3574])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0231 : Tree := (.leaf [o29x9286,o29x2517,o29x9377])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0232 : Tree := (.split [o29x9305,
   o29x9084, o29x9312, o29x2585, o29x9075, o29x2596, o29x9249, o29x9569, o29x9021, o29x3105,
   o29x2547, o29x2528, o29x3059, o29x3547, o29x9125, o29x2948, o29x3281, o29x9519, o29x9469,
   o29x9118, o29x9513, o29x9515] q29x9f3_part_0228 q29x9f3_part_0229 q29x9f3_part_0230
    q29x9f3_part_0231)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0233 : Tree := (.leaf [o29x9312,
   o29x2596, o29x3105, o29x3059, o29x2779, o29x9132, o29x3281, o29x9519, o29x9469, o29x9118])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0234 : Tree := (.leaf
    [o29x2758,o29x2596,o29x3245,o29x3554,o29x2779,o29x9510,o29x9132,o29x9469])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0235 : Tree := (.leaf
    [o29x9312,o29x2758,o29x3245,o29x3554,o29x9490,o29x9343,o29x9469,o29x9374])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0236 : Tree := (.leaf [o29x9312, o29x2596, o29x9250,
    o29x2990, o29x3059, o29x3281, o29x9519, o29x9469,
   o29x9374, o29x9515])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0237 : Tree := (.split [o29x9285, o29x9084, o29x9021,
    o29x8988, o29x9078, o29x2547, o29x9067, o29x9125,
   o29x2948, o29x9111, o29x2601, o29x9112, o29x9544, o29x9122, o29x3574] q29x9f3_part_0233
    q29x9f3_part_0234 q29x9f3_part_0235 q29x9f3_part_0236)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0238 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0239 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0240 : Tree := (.split [o29x2732, o29x2837, o29x9123,
    o29x2973, o29x2554, o29x9230, o29x3266, o29x9481,
   o29x9085, o29x9086, o29x9234, o29x3525, o29x9508, o29x9124, o29x2699, o29x3086, o29x9100,
   o29x3175, o29x2778, o29x2807, o29x9554, o29x2933, o29x3533, o29x9570, o29x9495, o29x3226,
   o29x9473, o29x9511, o29x9571, o29x9004, o29x9355, o29x9356, o29x9572] q29x9f3_part_0232
    q29x9f3_part_0237 q29x9f3_part_0238 q29x9f3_part_0239)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0241 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0242 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0243 : Tree := (.split [o29x9284, o29x9245, o29x3284,
    o29x3263, o29x2946, o29x2822, o29x3376, o29x3210,
   o29x9480, o29x9491, o29x9119, o29x3530, o29x9482, o29x9492, o29x9509, o29x3406, o29x9235,
   o29x9072, o29x2737, o29x9110, o29x3655, o29x9494, o29x9564, o29x2810, o29x3571, o29x9117,
   o29x9565, o29x9518, o29x3388, o29x9566, o29x9232, o29x3198, o29x3285, o29x9567, o29x3536,
   o29x3560, o29x9479, o29x9545, o29x3561, o29x9496, o29x3562, o29x2968, o29x9507, o29x3615,
   o29x9568, o29x3597, o29x9514, o29x9373, o29x9501, o29x9281, o29x3172] q29x9f3_part_0227
    q29x9f3_part_0240 q29x9f3_part_0241 q29x9f3_part_0242)
/-- Generated certificate helper. -/
noncomputable def q29x9f3_part_0244 : Tree := (.split [] q29x9f3_part_0084 q29x9f3_part_0169
    q29x9f3_part_0214 q29x9f3_part_0243)

/-- Generated certificate tree. -/
noncomputable def q29x9f3 : Tree := q29x9f3_part_0244
theorem okq29x9f3 : (covered 29 dirs29 (4, 1, 2) (0, -1, 0) (1, 0, 1) q29x9f3 |||
  (sunMask% [
      "208z21/4z245/21z20/8z256/204z36/85z14/214001000000005000000000308000410081az19",
      "/cz31/842z33/400000000040800001z237/ez46/30001z161/24z81/1z23/2z105/2z690/1080",
      "000002004z15/1z11/9z18/101z58/2z18/42000000002z16/180401z44/8040100401z33/2z16",
      "/1004z22/1221z20/805z11/4420000022100428z11/80000000002z66/1z184/2108040208z14",
      "/82z35/2z18/4z139/2z60/1z39/1z235/1z299/6z12/8z36/8z71/2z15/21040000000002z20/",
      "1z12/4z40/848z34/2214z14/85z11/1e000000000e000000602008z21/808z19/200002020080",
      "4z48/44z24/81z48/2z57/2z33/8z47/202z53/2z64/10008z10/11800001z34/100018z12/204",
      "z265/cz57/1z22/3z75/8z361/1z251/4202z18/808z19/8z24/4295006z21/a4401z23/910040",
      "0000a8030000000028020000004000008z14/22z37/1z543/2z205/2008000000004z26/1z48/6",
      "100ez21/8003800807z20/c0006z28/1808z189/4z315/407z19/5z18/3000002100126z21/405",
      "49cz23/152600002z23/50600083000980002018z217/8802080080208z23/82z45/1z1004/41z",
      "25/8401z30/1081z104/220200908z14/2000000002z15/1080401z21/200004z17/8000180401",
      "8z32/2z13/2208z24/632200200000064z19/9z108/1z183/1z32/1z297/1z75/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
