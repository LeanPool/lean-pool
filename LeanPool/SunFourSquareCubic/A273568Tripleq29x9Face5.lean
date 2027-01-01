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


/-- Subdivision tree `q29x9f5` for the tripleq29x9face5 case. -/
noncomputable def q29x9f5_part_0000 : Tree := (.leaf [o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0001 : Tree := (.leaf [o29x9101,o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0002 : Tree := (.leaf [o29x9275,o29x9411])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0003 : Tree := (.leaf [o29x9101,o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0004 : Tree := (.split [o29x2514, o29x8940, o29x2856,
    o29x2857, o29x9173, o29x2661, o29x2909, o29x2861, o29x9206] q29x9f5_part_0000 q29x9f5_part_0001
    q29x9f5_part_0002 q29x9f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0005 : Tree := (.leaf [o29x9173,
   o29x9132, o29x9206])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0006 : Tree := (.leaf [o29x9187,o29x9132])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0007 : Tree := (.leaf [o29x9173,o29x9608,o29x9206])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0008 : Tree := (.leaf [o29x9173,o29x9187,o29x9132,o29x9608])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0009 : Tree := (.split [o29x2514, o29x8985, o29x8940,
    o29x9101, o29x2808, o29x2661, o29x8977] q29x9f5_part_0005 q29x9f5_part_0006 q29x9f5_part_0007
    q29x9f5_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0010 : Tree := (.leaf [o29x9411])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0011 : Tree := (.leaf [o29x9608])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0012 : Tree := (.leaf [o29x9609,o29x9411])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0013 : Tree := (.leaf [o29x9314,o29x9609,o29x9608])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0014 : Tree := (.split [o29x9275, o29x8940, o29x2856,
    o29x3085, o29x2857, o29x9173, o29x2661, o29x9388,
   o29x2970, o29x9206] q29x9f5_part_0010 q29x9f5_part_0011 q29x9f5_part_0012 q29x9f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0015 : Tree := (.leaf [o29x2514,
   o29x8940])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0016 : Tree := (.leaf [o29x8940,o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0017 : Tree := (.leaf [o29x9275,o29x8940,o29x3294])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0018 : Tree := (.leaf [o29x9103])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0019 : Tree := (.split [o29x9314, o29x9101, o29x9357,
    o29x3085, o29x9608, o29x3232, o29x9446] q29x9f5_part_0015 q29x9f5_part_0016 q29x9f5_part_0017
    q29x9f5_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0020 : Tree := (.split [o29x9197, o29x2513, o29x8939,
    o29x9077, o29x2634, o29x2733, o29x9069, o29x2904,
    o29x2560, o29x9203, o29x8986, o29x9330, o29x8941, o29x8942, o29x2820, o29x2749, o29x9108,
    o29x2619, o29x8998, o29x2743, o29x9093, o29x2866, o29x8992, o29x3130, o29x9412, o29x9147,
    o29x2609, o29x2610, o29x2908, o29x2858, o29x2664, o29x9029, o29x9051, o29x9030, o29x2635,
    o29x2911, o29x9164, o29x2846, o29x9205, o29x9607, o29x9137, o29x2583, o29x9416, o29x2848,
    o29x9139, o29x9090, o29x9059, o29x2795, o29x9105] q29x9f5_part_0004 q29x9f5_part_0009
    q29x9f5_part_0014 q29x9f5_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0021 : Tree := (.leaf [o29x2634,
   o29x8941, o29x2619])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0022 : Tree := (.leaf [o29x2456,o29x8945])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0023 : Tree := (.leaf [o29x2634,o29x8941,o29x2619])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0024 : Tree := (.leaf [o29x2456,o29x9357])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0025 : Tree := (.split [o29x9197,
   o29x2514, o29x8985, o29x2560, o29x8942, o29x2866, o29x9147, o29x2908, o29x9130, o29x9051,
   o29x9182, o29x9030, o29x9132, o29x2966, o29x9139, o29x8977, o29x2853] q29x9f5_part_0021
    q29x9f5_part_0022 q29x9f5_part_0023 q29x9f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0026 : Tree := (.leaf [o29x2514, o29x2904, o29x9000,
    o29x2866, o29x9051])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0027 : Tree := (.leaf
    [o29x2514,o29x9000,o29x2899,o29x9051,o29x9097])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0028 : Tree := (.leaf [o29x9197,o29x2866,o29x9051])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0029 : Tree := (.leaf [o29x9197,o29x9000,o29x2800])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0030 : Tree := (.split [o29x8983, o29x2557, o29x3253,
    o29x2560, o29x2456, o29x8945, o29x9130, o29x2580,
   o29x2605, o29x8977, o29x2853] q29x9f5_part_0026 q29x9f5_part_0027 q29x9f5_part_0028
    q29x9f5_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0031 : Tree := (.leaf [o29x2634, o29x2619,
   o29x9147, o29x9446, o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0032 : Tree := (.leaf
    [o29x9147,o29x9349,o29x9132,o29x2966,o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0033 : Tree := (.leaf
    [o29x2634,o29x9314,o29x2619,o29x9147,o29x9446])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0034 : Tree := (.leaf
    [o29x9314,o29x3268,o29x9349,o29x3671,o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0035 : Tree := (.split [o29x9197, o29x2560, o29x8941,
    o29x9071, o29x3325, o29x2866, o29x9412, o29x2908,
   o29x9051, o29x9030, o29x9337, o29x9139, o29x3232, o29x9610] q29x9f5_part_0031 q29x9f5_part_0032
    q29x9f5_part_0033 q29x9f5_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0036 : Tree := (.leaf [o29x2560, o29x2866,
   o29x9130, o29x9051])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0037 : Tree := (.leaf [o29x9000,o29x9230,o29x2800,o29x2853])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0038 : Tree := (.leaf [o29x2866,o29x3425,o29x9130,o29x9610])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0039 : Tree := (.leaf [o29x9230,o29x2800])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0040 : Tree := (.split [o29x9197, o29x8983, o29x3253,
    o29x3268, o29x2899, o29x2966] q29x9f5_part_0036 q29x9f5_part_0037 q29x9f5_part_0038
    q29x9f5_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0041 : Tree := (.split [o29x2805, o29x9077, o29x2733,
    o29x9069, o29x9203, o29x8986, o29x2820, o29x2770,
   o29x9101, o29x9107, o29x2656, o29x2519, o29x2625, o29x2749, o29x9108, o29x9022, o29x2890,
   o29x3580, o29x2743, o29x9093, o29x2808, o29x9103, o29x9027, o29x2609, o29x2610, o29x2858,
   o29x9129, o29x2839, o29x2664, o29x2779, o29x2909, o29x9187, o29x2635, o29x9608, o29x9561,
   o29x3466, o29x2745, o29x2495, o29x2497, o29x2896, o29x9196, o29x9195, o29x9226, o29x2583,
   o29x2751, o29x9090, o29x9406, o29x9059, o29x8974, o29x2795, o29x9105] q29x9f5_part_0025
    q29x9f5_part_0030 q29x9f5_part_0035 q29x9f5_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0042 : Tree := (.leaf [o29x9411, o29x9426, o29x9151,
    o29x9059])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0043 : Tree := (.leaf [o29x8986,o29x9314,o29x2635,o29x9059])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0044 : Tree := (.leaf [o29x3337,o29x3338])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0045 : Tree := (.leaf [o29x3338,o29x2995,o29x9059])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0046 : Tree := (.split [o29x2805, o29x2634,
   o29x8940, o29x8941, o29x2820, o29x2749, o29x2619, o29x2857, o29x2609, o29x9029, o29x2781,
   o29x3495, o29x3294, o29x2795] q29x9f5_part_0042 q29x9f5_part_0043 q29x9f5_part_0044
    q29x9f5_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0047 : Tree := (.leaf [o29x8986, o29x2635, o29x3294])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0048 : Tree := (.leaf [o29x8986,o29x2635])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0049 : Tree := (.leaf [o29x3338,o29x3308,o29x3294])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0050 : Tree := (.leaf [o29x3308,o29x9349])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0051 : Tree := (.split [o29x2805, o29x2634, o29x8941,
    o29x2820, o29x9314, o29x2749, o29x2619, o29x2609,
   o29x3590, o29x9029, o29x9607, o29x9059, o29x2795] q29x9f5_part_0047 q29x9f5_part_0048
    q29x9f5_part_0049 q29x9f5_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0052 : Tree := (.leaf [o29x2805])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0053 : Tree := (.leaf [o29x2805])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0055 : Tree := (.leaf [o29x8939])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0056 : Tree := (.split [o29x3337, o29x3338, o29x2560,
    o29x8941, o29x3180, o29x2619, o29x9315, o29x9433,
   o29x3484, o29x9448, o29x3495, o29x3294] q29x9f5_part_0052 q29x9f5_part_0053 q29x9f5_part_0054
    q29x9f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0057 : Tree := (.leaf [o29x2634, o29x2861, o29x9059])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0058 : Tree := (.leaf [o29x2634,o29x9607,o29x9059])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0059 : Tree := (.leaf [o29x3337])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0060 : Tree := (.leaf [o29x3337])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0061 : Tree := (.split [o29x2805, o29x3338, o29x2820,
    o29x3454, o29x3075, o29x9300, o29x3308, o29x9027,
   o29x3590, o29x2664, o29x9195, o29x3294, o29x3523] q29x9f5_part_0057 q29x9f5_part_0058
    q29x9f5_part_0059 q29x9f5_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0062 : Tree := (.split [o29x9197, o29x9340, o29x9077,
    o29x2733, o29x9069, o29x9275, o29x2904, o29x9203,
   o29x9330, o29x9609, o29x9108, o29x8998, o29x3106, o29x2530, o29x9430, o29x2743, o29x9093,
   o29x2866, o29x8949, o29x2808, o29x8992, o29x9357, o29x3130, o29x9412, o29x3085, o29x2908,
   o29x2858, o29x3508, o29x9388, o29x3425, o29x9611, o29x9612, o29x9556, o29x9608, o29x2911,
   o29x3687, o29x9205, o29x9327, o29x2583, o29x2711, o29x9337, o29x9416, o29x2751, o29x2915,
   o29x3232, o29x9456, o29x3674, o29x9105, o29x9446, o29x9610] q29x9f5_part_0046 q29x9f5_part_0051
    q29x9f5_part_0056 q29x9f5_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0063 : Tree := (.leaf [o29x2634, o29x9275, o29x8986,
    o29x8941, o29x9609, o29x2619, o29x2635])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0064 : Tree := (.leaf
    [o29x8986,o29x8941,o29x3106,o29x3268,o29x9103,o29x2899,o29x9051,o29x2635])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0065 : Tree := (.leaf
    [o29x9275,o29x8941,o29x9609,o29x3106,o29x3308,o29x3149,o29x3523])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0066 : Tree := (.leaf
    [o29x9275,o29x8986,o29x9609,o29x3075,o29x3106,o29x3268,o29x3308,o29x3523])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0067 : Tree := (.split [o29x9069, o29x2749, o29x9108,
    o29x8949, o29x9412, o29x3085, o29x2609, o29x2908,
   o29x2858, o29x3425, o29x9029, o29x9030, o29x9561, o29x9607, o29x2583, o29x9337, o29x9416,
   o29x9446] q29x9f5_part_0063 q29x9f5_part_0064 q29x9f5_part_0065 q29x9f5_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0068 : Tree := (.leaf [o29x8983, o29x3253, o29x3075,
    o29x8949, o29x3425])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0069 : Tree := (.leaf
    [o29x8983,o29x3253,o29x9096,o29x2814,o29x2958,o29x2966])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0070 : Tree := (.leaf
    [o29x3253,o29x3181,o29x3075,o29x3308,o29x3425,o29x3676,o29x9226,o29x9393,o29x9337])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0071 : Tree := (.leaf
    [o29x3253,o29x9096,o29x3075,o29x2814,o29x3678,o29x3125])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0072 : Tree := (.split [o29x9069, o29x8986, o29x2749,
    o29x9108, o29x3268, o29x9103, o29x2609, o29x2858,
   o29x9029, o29x2909, o29x2899, o29x3196, o29x3412, o29x9561, o29x9613, o29x9416, o29x3206]
    q29x9f5_part_0068 q29x9f5_part_0069 q29x9f5_part_0070 q29x9f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0073 : Tree := (.leaf [o29x8949, o29x9561, o29x9607,
    o29x2583])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0074 : Tree := (.leaf
    [o29x8949,o29x3676,o29x9570,o29x9561,o29x9614,o29x9607])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0075 : Tree := (.leaf [o29x9334,o29x8949,o29x3676])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0076 : Tree := (.leaf [o29x3286,o29x9570,o29x9561])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0077 : Tree := (.split [o29x9275, o29x9609, o29x9108,
    o29x3075, o29x8998, o29x3106, o29x3268, o29x9300,
   o29x3308, o29x2743, o29x3085, o29x2858, o29x3425, o29x9393, o29x9337, o29x9416, o29x3149,
   o29x3294, o29x9363, o29x3523, o29x9446] q29x9f5_part_0073 q29x9f5_part_0074 q29x9f5_part_0075
    q29x9f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0078 : Tree := (.leaf [o29x9069, o29x9275, o29x2749,
    o29x8998, o29x3308, o29x2858, o29x3425,
   o29x9393, o29x9337, o29x9416])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0079 : Tree := (.leaf
    [o29x9069,o29x9096,o29x2825,o29x2814,o29x2858,o29x3196,o29x2689])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0080 : Tree := (.leaf
    [o29x3286,o29x9275,o29x9331,o29x8998,o29x3308,o29x2858,o29x3425,o29x9337,o29x9363])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0081 : Tree := (.leaf
    [o29x3286,o29x9275,o29x9331,o29x2775,o29x9536,o29x3308])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0082 : Tree := (.split [o29x3181, o29x9108, o29x3075,
    o29x3268, o29x9300, o29x3676, o29x2899, o29x3412,
   o29x9570, o29x9561, o29x9614, o29x9486, o29x9613, o29x3678, o29x3523, o29x9456, o29x9446,
   o29x3206] q29x9f5_part_0078 q29x9f5_part_0079 q29x9f5_part_0080 q29x9f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0083 : Tree := (.split [o29x9197, o29x2805, o29x9077,
    o29x2733, o29x2904, o29x9203, o29x9330, o29x2820,
   o29x9314, o29x9101, o29x9071, o29x9022, o29x3325, o29x2597, o29x2866, o29x2808, o29x9027,
   o29x9357, o29x2610, o29x3590, o29x3508, o29x2664, o29x9349, o29x9608, o29x9195, o29x9205,
   o29x2711, o29x9090, o29x3587, o29x3232, o29x9059, o29x8974, o29x2795, o29x2720, o29x9610]
    q29x9f5_part_0067 q29x9f5_part_0072 q29x9f5_part_0077 q29x9f5_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0084 : Tree := (.split [o29x2546, o29x9193, o29x9158,
    o29x3437, o29x9604, o29x2826, o29x9213,
    o29x2696, o29x3295, o29x2761, o29x9007, o29x2606, o29x2928, o29x9204, o29x2828, o29x9128,
    o29x9176, o29x2900, o29x9073, o29x9161, o29x9348, o29x9540, o29x2883, o29x9162, o29x9178,
    o29x2629, o29x9559, o29x2818, o29x2611, o29x9031, o29x9605, o29x2675, o29x9324, o29x3498,
    o29x2677, o29x9190, o29x9606, o29x2886, o29x9039, o29x9179, o29x9189, o29x9212, o29x9180,
    o29x2790, o29x3472, o29x2746, o29x3291, o29x2892, o29x2796, o29x3609, o29x2813, o29x9081]
    q29x9f5_part_0020 q29x9f5_part_0041 q29x9f5_part_0062 q29x9f5_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0085 : Tree := (.leaf [o29x2514, o29x9108, o29x2580])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0086 : Tree := (.leaf
    [o29x9108,o29x9026,o29x2661,o29x3569,o29x2580])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0087 : Tree := (.leaf [o29x9330,o29x9108])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0088 : Tree := (.leaf [o29x9330,o29x3266,o29x9108,o29x2661])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0089 : Tree := (.split [o29x2546,
   o29x2732, o29x2742, o29x2519, o29x2625, o29x2749, o29x2658, o29x3466, o29x2759, o29x8970,
   o29x2751, o29x8977, o29x2853] q29x9f5_part_0085 q29x9f5_part_0086 q29x9f5_part_0087
    q29x9f5_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0090 : Tree := (.leaf [o29x9026])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0091 : Tree := (.leaf [o29x9026])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0092 : Tree := (.leaf [o29x9330,o29x9026])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0093 : Tree := (.leaf [o29x9330,o29x9026,o29x9099])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0094 : Tree := (.split [o29x2732, o29x2742, o29x2749,
    o29x8945, o29x2658, o29x9023, o29x9553, o29x2661,
   o29x9072, o29x3569, o29x2759, o29x8970, o29x9079, o29x8977] q29x9f5_part_0090 q29x9f5_part_0091
    q29x9f5_part_0092 q29x9f5_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0095 : Tree := (.leaf [o29x9197, o29x2904, o29x9108,
    o29x9226, o29x2751, o29x2853])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0096 : Tree := (.leaf
    [o29x2732,o29x2519,o29x9072,o29x9525,o29x3466,o29x8977,o29x2853])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0097 : Tree := (.leaf
    [o29x9197,o29x2904,o29x9108,o29x2814,o29x9205,o29x9226])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0098 : Tree := (.leaf
    [o29x9197,o29x2732,o29x2814,o29x9525,o29x9205])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0099 : Tree := (.split [o29x2546, o29x9330, o29x3266,
    o29x3437, o29x2749, o29x3498, o29x9190, o29x9179,
   o29x2958] q29x9f5_part_0095 q29x9f5_part_0096 q29x9f5_part_0097 q29x9f5_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0100 : Tree := (.leaf [o29x3437, o29x8945, o29x9190,
    o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0101 : Tree := (.leaf
    [o29x3437,o29x9099,o29x3406,o29x8970,o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0102 : Tree := (.leaf [o29x3437,o29x9099,o29x9190])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0103 : Tree := (.leaf [o29x9099,o29x3406,o29x9190])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0104 : Tree := (.split [o29x2732, o29x9330, o29x2742,
    o29x3266, o29x2749, o29x9023, o29x9553, o29x2814,
   o29x2661, o29x9072, o29x2941, o29x9079] q29x9f5_part_0100 q29x9f5_part_0101 q29x9f5_part_0102
    q29x9f5_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0105 : Tree := (.split [o29x8983, o29x9017, o29x3253,
    o29x9193, o29x8985, o29x2733, o29x9069, o29x8986,
   o29x2652, o29x2820, o29x9101, o29x9230, o29x9107, o29x2696, o29x2761, o29x2659, o29x9616,
   o29x2467, o29x9082, o29x2808, o29x9103, o29x2606, o29x9027, o29x9204, o29x2778, o29x2664,
   o29x2779, o29x9543, o29x2886, o29x9039, o29x2966, o29x9058, o29x9044] q29x9f5_part_0089
    q29x9f5_part_0094 q29x9f5_part_0099 q29x9f5_part_0104)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0106 : Tree := (.leaf [o29x8945, o29x2759])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0107 : Tree := (.leaf [o29x8945,o29x2814])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0108 : Tree := (.leaf [o29x9107,o29x8945,o29x2814])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0109 : Tree := (.leaf [o29x8945,o29x2814])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0110 : Tree := (.split [o29x2733, o29x9069, o29x8986,
   o29x9616, o29x2743, o29x9026, o29x2607, o29x8970, o29x9058, o29x8977, o29x9094] q29x9f5_part_0106
    q29x9f5_part_0107 q29x9f5_part_0108 q29x9f5_part_0109)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0111 : Tree := (.leaf [o29x2733, o29x8986,
   o29x8945, o29x9616, o29x2743, o29x9058, o29x8977, o29x9094])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0112 : Tree := (.leaf [o29x8982,o29x2733,o29x8988])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0113 : Tree := (.leaf
    [o29x2733,o29x8986,o29x9616,o29x2743,o29x3259,o29x9094])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0114 : Tree := (.leaf [o29x2837,o29x9616,o29x3259])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0115 : Tree := (.split [o29x9069, o29x2456, o29x2814,
    o29x9026, o29x2607, o29x8970] q29x9f5_part_0111 q29x9f5_part_0112 q29x9f5_part_0113
    q29x9f5_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0116 : Tree := (.leaf [o29x9330, o29x2749, o29x9026,
    o29x9058])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0117 : Tree := (.leaf [o29x2749,o29x9026])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0118 : Tree := (.leaf [o29x9330])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0119 : Tree := (.leaf [o29x9330,o29x9026])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0120 : Tree := (.split [o29x9193, o29x2733, o29x9069,
    o29x8986, o29x9616, o29x2814, o29x8970, o29x9446,
   o29x9094] q29x9f5_part_0116 q29x9f5_part_0117 q29x9f5_part_0118 q29x9f5_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0121 : Tree := (.leaf [o29x2733,
   o29x9069, o29x2456])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0122 : Tree := (.leaf [o29x2837,o29x9069])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0123 : Tree := (.leaf [o29x2837,o29x3286])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0124 : Tree := (.leaf [o29x2837,o29x3286])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0125 : Tree := (.split [o29x9616, o29x2814, o29x9026,
    o29x2607, o29x9527, o29x3259, o29x8970] q29x9f5_part_0121 q29x9f5_part_0122 q29x9f5_part_0123
    q29x9f5_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0126 : Tree := (.split [o29x2732, o29x8983, o29x9017,
    o29x8985, o29x9084, o29x8940, o29x2652, o29x2742,
   o29x9101, o29x9085, o29x9021, o29x3295, o29x9023, o29x2659, o29x2698, o29x2467, o29x2532,
   o29x2808, o29x8950, o29x2606, o29x9099, o29x2661, o29x2778, o29x2737, o29x2779, o29x3569,
   o29x9039, o29x2966, o29x3123, o29x9044, o29x3598] q29x9f5_part_0110 q29x9f5_part_0115
    q29x9f5_part_0120 q29x9f5_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0127 : Tree := (.leaf [o29x8985, o29x2904, o29x9314,
    o29x2749, o29x2779,
   o29x9226])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0128 : Tree := (.leaf
    [o29x2732,o29x2749,o29x9099,o29x2779,o29x9525])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0129 : Tree := (.leaf
    [o29x2904,o29x9314,o29x2749,o29x9300,o29x9099,o29x2689,o29x3678])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0130 : Tree := (.leaf
    [o29x8985,o29x2904,o29x9084,o29x9314,o29x9099,o29x3083,o29x9525])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0131 : Tree := (.split [o29x9197, o29x8983, o29x9017,
    o29x3253, o29x9069, o29x8986, o29x9158, o29x9103, o29x9205,
   o29x9179, o29x2958, o29x2966] q29x9f5_part_0127 q29x9f5_part_0128 q29x9f5_part_0129
    q29x9f5_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0132 : Tree := (.leaf [o29x9197,
   o29x2742, o29x9205])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0133 : Tree := (.leaf [o29x2742,o29x3406,o29x2661,o29x9058])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0134 : Tree := (.leaf [o29x9197,o29x3286,o29x9536])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0135 : Tree := (.leaf [o29x9197,o29x3286,o29x9536])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0136 : Tree := (.split [o29x2732, o29x8983, o29x9017,
    o29x8985, o29x9084, o29x8986, o29x9158, o29x9023,
   o29x2698, o29x9099, o29x2779, o29x9525, o29x9190, o29x2966, o29x3557] q29x9f5_part_0132
    q29x9f5_part_0133 q29x9f5_part_0134 q29x9f5_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0137 : Tree := (.leaf [o29x9069, o29x9158, o29x3075,
    o29x9536, o29x9176, o29x2778])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0138 : Tree := (.leaf
    [o29x8983,o29x3253,o29x9069,o29x9158,o29x9536])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0139 : Tree := (.leaf
    [o29x3181,o29x9331,o29x3075,o29x9536,o29x3504,o29x3473])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0140 : Tree := (.leaf
    [o29x3181,o29x9331,o29x3075,o29x9536,o29x2778,o29x9537,o29x3473])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0141 : Tree := (.split [o29x9197, o29x3286, o29x9311,
    o29x2904, o29x9314, o29x9300, o29x9099, o29x3083,
   o29x9128, o29x2900, o29x9525, o29x3289, o29x9163, o29x9542, o29x2958, o29x9613, o29x9374]
    q29x9f5_part_0137 q29x9f5_part_0138 q29x9f5_part_0139 q29x9f5_part_0140)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0142 : Tree := (.leaf [o29x2732, o29x8983, o29x8986,
    o29x9158])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0143 : Tree := (.leaf [o29x2732,o29x8983,o29x8986,o29x2596])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0144 : Tree := (.leaf [o29x8983,o29x9537,o29x3473])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0145 : Tree := (.leaf [o29x2732,o29x8983,o29x2668])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0146 : Tree := (.split [o29x9197, o29x9017, o29x3286,
    o29x9069, o29x9084, o29x9314, o29x9536, o29x9099,
   o29x3083, o29x3406, o29x2778, o29x9525, o29x3289, o29x9542, o29x3684, o29x2957, o29x2958,
   o29x9374] q29x9f5_part_0142 q29x9f5_part_0143 q29x9f5_part_0144 q29x9f5_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0147 : Tree := (.split [o29x9193, o29x2733, o29x9330,
    o29x2820, o29x9101, o29x9230, o29x3266, o29x2696,
   o29x9047, o29x9616, o29x9082, o29x9432, o29x2814, o29x9007, o29x2808, o29x9008, o29x9027,
   o29x9357, o29x3211, o29x9303, o29x2610, o29x3590, o29x3508, o29x2664, o29x3412, o29x9150,
   o29x9543, o29x3411, o29x2886, o29x9039, o29x9486, o29x2711, o29x2967, o29x9212, o29x3156,
   o29x3203, o29x9534, o29x3123, o29x3232, o29x2892, o29x9446, o29x9094, o29x9081] q29x9f5_part_0131
    q29x9f5_part_0136 q29x9f5_part_0141 q29x9f5_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0148 : Tree := (.leaf [o29x8986, o29x9094])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0149 : Tree := (.leaf [o29x2837,o29x3684])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0150 : Tree := (.leaf [o29x2837,o29x9536,o29x9094])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0151 : Tree := (.leaf [o29x2837,o29x9536])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0152 : Tree := (.split [o29x9017, o29x9193, o29x9330,
   o29x2742, o29x9082, o29x9432, o29x8950, o29x2606, o29x2548, o29x2661, o29x9044] q29x9f5_part_0148
    q29x9f5_part_0149 q29x9f5_part_0150 q29x9f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0153 : Tree := (.leaf [o29x2606,o29x3684])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0154 : Tree := (.leaf [o29x9026,o29x2606])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0155 : Tree := (.leaf [o29x9536,o29x2606])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0156 : Tree := (.leaf [o29x9536])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0157 : Tree := (.split
    [o29x9017,o29x2837,o29x2596,o29x2532,o29x2808,o29x8950] q29x9f5_part_0153 q29x9f5_part_0154
    q29x9f5_part_0155 q29x9f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0158 : Tree := (.leaf [o29x9197,
   o29x9017, o29x2606])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0159 : Tree := (.leaf [o29x9017,o29x8950,o29x9008])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0160 : Tree := (.leaf [o29x9197,o29x3288,o29x9008,o29x9537])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0161 : Tree := (.leaf [o29x9197,o29x3288,o29x9537,o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0162 : Tree := (.split [o29x2837, o29x9193, o29x9330,
    o29x2742, o29x9536, o29x2808, o29x2574] q29x9f5_part_0158 q29x9f5_part_0159 q29x9f5_part_0160
    q29x9f5_part_0161)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0163 : Tree := (.leaf [o29x9017, o29x2808,
   o29x8950])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0164 : Tree := (.leaf [o29x2808,o29x8950,o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0165 : Tree := (.leaf [o29x3288,o29x2808,o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0166 : Tree := (.leaf [o29x3288,o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0167 : Tree := (.split [o29x2837, o29x9193, o29x2742,
    o29x9536, o29x2548, o29x9537] q29x9f5_part_0163 q29x9f5_part_0164 q29x9f5_part_0165
    q29x9f5_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0168 : Tree := (.split [o29x2732, o29x8983, o29x3286,
    o29x8985, o29x9084, o29x2758, o29x3266, o29x9085,
   o29x9360, o29x9023, o29x9047, o29x9144, o29x2659, o29x2698, o29x9616, o29x2806, o29x2814,
   o29x9099, o29x3406, o29x3475, o29x2778, o29x2807, o29x9240, o29x9525, o29x2668, o29x9532,
   o29x9518, o29x3415, o29x9534, o29x9080, o29x9446] q29x9f5_part_0152 q29x9f5_part_0157
    q29x9f5_part_0162 q29x9f5_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0169 : Tree := (.split [o29x2805, o29x9329, o29x9338,
    o29x2798, o29x9077, o29x9096, o29x9070, o29x2825,
   o29x9071, o29x9022, o29x9078, o29x3325, o29x2775, o29x3268, o29x3580, o29x9024, o29x9006,
   o29x9093, o29x2800, o29x3566, o29x9418, o29x2665, o29x2899, o29x9540, o29x9162, o29x9178,
   o29x9349, o29x2781, o29x9559, o29x9088, o29x9561, o29x9485, o29x2576, o29x9535, o29x2579,
   o29x2745, o29x2605, o29x9550, o29x2678, o29x9614, o29x9195, o29x9615, o29x9189, o29x9506,
   o29x2789, o29x3680, o29x3328, o29x9090, o29x9172, o29x2795, o29x9105, o29x2813, o29x3206]
    q29x9f5_part_0105 q29x9f5_part_0126 q29x9f5_part_0147 q29x9f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0170 : Tree := (.leaf [o29x2619, o29x9039, o29x2583])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0171 : Tree := (.leaf [o29x9039,o29x2583])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0172 : Tree := (.leaf [o29x9267])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0173 : Tree := (.leaf [o29x3037])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0174 : Tree := (.split [o29x2634, o29x9158, o29x9433,
    o29x3335, o29x9412, o29x9162,
   o29x9608, o29x3674, o29x9081] q29x9f5_part_0170 q29x9f5_part_0171 q29x9f5_part_0172
    q29x9f5_part_0173)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0175 : Tree := (.leaf [o29x3674, o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0176 : Tree := (.leaf [o29x3590,o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0177 : Tree := (.leaf [o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0178 : Tree := (.leaf [o29x3286])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0179 : Tree := (.split [o29x9160, o29x3106, o29x3484,
    o29x9027, o29x3335, o29x9608, o29x9039, o29x9195,
   o29x9393, o29x9416] q29x9f5_part_0175 q29x9f5_part_0176 q29x9f5_part_0177 q29x9f5_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0180 : Tree := (.leaf [o29x9412])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0182 : Tree := (.leaf [o29x3045,o29x2609])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0183 : Tree := (.leaf [o29x3045,o29x2609])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0184 : Tree := (.split
    [o29x9297,o29x9302,o29x3484,o29x3335,o29x9615,o29x9416,o29x9447] q29x9f5_part_0180
    q29x9f5_part_0181 q29x9f5_part_0182 q29x9f5_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0186 : Tree := (.leaf [o29x3286])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0188 : Tree := (.leaf [o29x3286])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0189 : Tree := (.split
    [o29x3071,o29x9302,o29x9358,o29x3484,o29x3335,o29x9615] q29x9f5_part_0185 q29x9f5_part_0186
    q29x9f5_part_0187 q29x9f5_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0190 : Tree := (.split [o29x9197, o29x2546, o29x3337,
    o29x3338, o29x9340, o29x9193, o29x9077,
   o29x9069, o29x9275, o29x2904, o29x2864, o29x9203, o29x3180, o29x3454, o29x2586, o29x2696,
   o29x2907, o29x9579, o29x9430, o29x2743, o29x3081, o29x9008, o29x9621, o29x9147, o29x2858,
   o29x3002, o29x3425, o29x9612, o29x9205, o29x9448, o29x2711, o29x3495, o29x2790, o29x3393,
   o29x2892, o29x9440] q29x9f5_part_0174 q29x9f5_part_0179 q29x9f5_part_0184 q29x9f5_part_0189)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0191 : Tree := (.leaf [o29x3106, o29x3268, o29x2610,
   o29x3002, o29x9162, o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0192 : Tree := (.leaf
    [o29x3071,o29x3106,o29x3268,o29x2610,o29x9162,o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0193 : Tree := (.leaf [o29x3337,o29x3338,o29x3071,o29x3454])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0194 : Tree := (.leaf [o29x3071,o29x3268,o29x2610,o29x3502])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0195 : Tree := (.split [o29x2546, o29x3604, o29x3180,
   o29x9071, o29x9213, o29x9160, o29x2907, o29x2743, o29x9621, o29x9147, o29x2858, o29x3590,
   o29x3425, o29x3676, o29x9393, o29x3393, o29x9363] q29x9f5_part_0191 q29x9f5_part_0192
    q29x9f5_part_0193 q29x9f5_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0196 : Tree := (.leaf [o29x3180, o29x2907,
   o29x2858, o29x3425, o29x3393, o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0197 : Tree := (.leaf
    [o29x2825,o29x9178,o29x9561,o29x2795,o29x9356])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0198 : Tree := (.leaf
    [o29x3071,o29x2858,o29x9561,o29x9546,o29x3393])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0199 : Tree := (.leaf
    [o29x3180,o29x2825,o29x9561,o29x9546,o29x3393,o29x9356])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0200 : Tree := (.split [o29x2546, o29x2805, o29x9071,
    o29x9160, o29x2775, o29x3268, o29x9536, o29x2814,
   o29x2610, o29x3590, o29x9570, o29x2629, o29x9189, o29x3504] q29x9f5_part_0196 q29x9f5_part_0197
    q29x9f5_part_0198 q29x9f5_part_0199)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0201 : Tree := (.leaf [o29x3604, o29x3337,
   o29x3338, o29x3454])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0202 : Tree := (.leaf
    [o29x3604,o29x9071,o29x9621,o29x3590,o29x3676])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0203 : Tree := (.leaf [o29x3045,o29x3337,o29x3338,o29x3484])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0204 : Tree := (.leaf
    [o29x3045,o29x3604,o29x9358,o29x3317,o29x3335,o29x2781])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0205 : Tree := (.split [o29x2546, o29x3071, o29x9096,
    o29x9315, o29x3422, o29x2743, o29x2858, o29x9259,
   o29x9322, o29x9546, o29x3692, o29x3393, o29x9356, o29x3502] q29x9f5_part_0201 q29x9f5_part_0202
    q29x9f5_part_0203 q29x9f5_part_0204)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0206 : Tree := (.leaf [o29x2546, o29x2858, o29x2629])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0207 : Tree := (.leaf [o29x2798,o29x9311,o29x2825,o29x2629])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0208 : Tree := (.leaf
    [o29x3045,o29x9311,o29x3509,o29x9322,o29x3697])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0209 : Tree := (.leaf [o29x3045, o29x9345, o29x2825,
    o29x9481, o29x3065, o29x9322, o29x9559, o29x2967,
   o29x9534, o29x9562])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0210 : Tree := (.split [o29x3604, o29x3071, o29x9071,
    o29x2775, o29x3268, o29x9536, o29x9047, o29x2814,
   o29x2743, o29x2610, o29x3590, o29x9258, o29x9561, o29x9546, o29x3393, o29x3036, o29x9356]
    q29x9f5_part_0206 q29x9f5_part_0207 q29x9f5_part_0208 q29x9f5_part_0209)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0211 : Tree := (.split [o29x9197, o29x9340, o29x3286,
    o29x9193, o29x9077, o29x9275, o29x2904, o29x2864,
   o29x9203, o29x2696, o29x9432, o29x9430, o29x9007, o29x9008, o29x9027, o29x9128, o29x3358,
   o29x3682, o29x9612, o29x9349, o29x9608, o29x9622, o29x2711, o29x3495, o29x9212, o29x3156,
   o29x2790, o29x3472, o29x9079, o29x2892, o29x3473] q29x9f5_part_0195 q29x9f5_part_0200
    q29x9f5_part_0205 q29x9f5_part_0210)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0212 : Tree := (.leaf [o29x9197,
   o29x2546, o29x2586, o29x2696, o29x2995, o29x2609])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0213 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0214 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0215 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0217 : Tree := (.split [o29x9197,o29x3286,o29x2696]
    q29x9f5_part_0213 q29x9f5_part_0214 q29x9f5_part_0215 q29x9f5_part_0216)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0218 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0219 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0220 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0221 : Tree := (.leaf [o29x3286])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0222 : Tree := (.split [o29x9203, o29x3182, o29x3509,
    o29x9332, o29x2995, o29x9342, o29x2542, o29x9079] q29x9f5_part_0218 q29x9f5_part_0219
    q29x9f5_part_0220 q29x9f5_part_0221)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0224 : Tree := (.leaf [o29x9345,o29x9027])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0225 : Tree := (.leaf [o29x9345])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0226 : Tree := (.leaf [o29x9345])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0227 : Tree := (.split [o29x3286,o29x3182] q29x9f5_part_0223
    q29x9f5_part_0224 q29x9f5_part_0225 q29x9f5_part_0226)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0228 : Tree := (.split [o29x3045, o29x3337, o29x3338,
    o29x9340, o29x9311, o29x9193, o29x9069, o29x9275,
   o29x9302, o29x2864, o29x3049, o29x3180, o29x9313, o29x3329, o29x2987, o29x9358, o29x3185,
   o29x2890, o29x9167, o29x3422, o29x2922, o29x3484, o29x2743, o29x3317, o29x3335, o29x9290,
   o29x9147, o29x3358, o29x9317, o29x3297, o29x9362, o29x3330, o29x9319, o29x3414, o29x9419,
   o29x9437, o29x9190, o29x9615, o29x3695, o29x3371, o29x3442, o29x3473] q29x9f5_part_0212
    q29x9f5_part_0217 q29x9f5_part_0222 q29x9f5_part_0227)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0229 : Tree := (.leaf [o29x3337, o29x3338, o29x9203,
    o29x2696])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0230 : Tree := (.leaf
    [o29x3604,o29x9077,o29x9203,o29x9345,o29x2696,o29x2781,o29x2892])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0231 : Tree := (.leaf
    [o29x3337,o29x3338,o29x9345,o29x2696,o29x9362])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0232 : Tree := (.leaf [o29x3337,o29x3338,o29x9345,o29x2696])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0233 : Tree := (.split [o29x9340, o29x9311, o29x9070,
    o29x9358, o29x2890, o29x9167, o29x3484,
   o29x9430, o29x3317, o29x9027, o29x3335, o29x9128, o29x3682, o29x3297, o29x9131, o29x3442]
    q29x9f5_part_0229 q29x9f5_part_0230 q29x9f5_part_0231 q29x9f5_part_0232)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0234 : Tree := (.leaf [o29x2904,
   o29x9071, o29x2696, o29x9167, o29x9008, o29x2828, o29x3590, o29x3297])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0235 : Tree := (.leaf [o29x9071, o29x2696, o29x3268,
    o29x9616, o29x9008, o29x2828, o29x2610, o29x3590,
   o29x9559, o29x9534, o29x9562])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0236 : Tree := (.leaf
    [o29x9311,o29x3293,o29x9318,o29x9559,o29x9623])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0237 : Tree := (.leaf [o29x9071, o29x2992, o29x3293,
    o29x3590, o29x3086, o29x9318, o29x9559, o29x3694,
   o29x3123, o29x9562])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0238 : Tree := (.split [o29x3604, o29x9340, o29x9345,
    o29x9070, o29x2775, o29x9047, o29x2814, o29x9027,
   o29x3065, o29x9128, o29x9131, o29x2781, o29x3695, o29x2711, o29x9200] q29x9f5_part_0234
    q29x9f5_part_0235 q29x9f5_part_0236 q29x9f5_part_0237)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0239 : Tree := (.leaf [o29x9358, o29x9027,
   o29x3330])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0240 : Tree := (.leaf [o29x9358,o29x9027])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0241 : Tree := (.leaf [o29x9358,o29x3065,o29x3330])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0242 : Tree := (.leaf [o29x2805,o29x9027])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0243 : Tree := (.split [o29x3337, o29x3338, o29x9340,
    o29x9311, o29x9345, o29x3329, o29x9167, o29x3307,
   o29x3335, o29x3682, o29x9318, o29x3239, o29x3695, o29x3442] q29x9f5_part_0239 q29x9f5_part_0240
    q29x9f5_part_0241 q29x9f5_part_0242)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0244 : Tree := (.leaf [o29x9311, o29x3307, o29x9131,
    o29x3695, o29x2711, o29x9200])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0245 : Tree := (.leaf [o29x9047,o29x9200,o29x9562])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0246 : Tree := (.leaf [o29x9311,o29x9312,o29x3307,o29x9293])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0247 : Tree := (.leaf [o29x9311,o29x9312,o29x3307,o29x9200])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0248 : Tree := (.split [o29x2805, o29x9345, o29x9070,
    o29x3185, o29x2775, o29x2992, o29x3293, o29x2814,
   o29x9027, o29x3065, o29x3086, o29x9624, o29x9316, o29x9318, o29x2781, o29x9559, o29x3123]
    q29x9f5_part_0244 q29x9f5_part_0245 q29x9f5_part_0246 q29x9f5_part_0247)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0249 : Tree := (.split [o29x9197, o29x3045, o29x3286,
    o29x9193, o29x9275, o29x2864, o29x3180, o29x9313,
   o29x9096, o29x3509, o29x9315, o29x9553, o29x9087, o29x2922, o29x9099, o29x9147, o29x3358,
   o29x9317, o29x9258, o29x9319, o29x9322, o29x3289, o29x9349, o29x9351, o29x3201, o29x3029,
   o29x3495, o29x9212, o29x9269, o29x3371, o29x3393, o29x3036, o29x3473, o29x9296, o29x9272,
   o29x9356] q29x9f5_part_0233 q29x9f5_part_0238 q29x9f5_part_0243 q29x9f5_part_0248)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0250 : Tree := (.split [o29x9329, o29x9338, o29x2733,
    o29x2820, o29x9314, o29x3181, o29x9101, o29x9107,
   o29x9604, o29x2826, o29x9360, o29x9331, o29x3075, o29x3325, o29x3288, o29x9300, o29x3580,
   o29x3308, o29x9617, o29x9618, o29x9346, o29x9065, o29x2597, o29x2866, o29x9334, o29x2867,
   o29x2808, o29x2800, o29x9289, o29x9145, o29x2928, o29x9357, o29x9204, o29x9303, o29x3085,
   o29x2900, o29x3508, o29x9555, o29x9347, o29x9161, o29x9348, o29x9150, o29x3687, o29x9335,
   o29x2783, o29x9341, o29x9324, o29x9619, o29x3146, o29x9350, o29x3135, o29x9352, o29x3486,
   o29x3296, o29x9620, o29x3523, o29x9456, o29x2812, o29x2720, o29x9446, o29x9092, o29x9094,
   o29x9610] q29x9f5_part_0190 q29x9f5_part_0211 q29x9f5_part_0228 q29x9f5_part_0249)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0251 : Tree := (.leaf [o29x2546, o29x9275, o29x2664,
    o29x9178, o29x9613, o29x3504, o29x2795])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0252 : Tree := (.leaf
    [o29x9311,o29x9345,o29x2778,o29x2664,o29x9178,o29x9627])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0253 : Tree := (.leaf
    [o29x9311,o29x9275,o29x3180,o29x9345,o29x9434,o29x9456])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0254 : Tree := (.leaf
    [o29x9275,o29x3180,o29x9345,o29x9509,o29x3406,o29x2765,o29x9627])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0255 : Tree := (.split [o29x2805, o29x2798, o29x9193,
    o29x9077, o29x2904, o29x9084,
   o29x9203, o29x3181, o29x9022, o29x9331, o29x3075, o29x2696, o29x2808, o29x9008, o29x9128,
   o29x2610, o29x2900, o29x9162, o29x9542, o29x3687, o29x9189, o29x2711, o29x2892, o29x3473]
    q29x9f5_part_0251 q29x9f5_part_0252 q29x9f5_part_0253 q29x9f5_part_0254)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0256 : Tree := (.leaf [o29x9345, o29x9331, o29x3075,
    o29x2696, o29x2807, o29x9178, o29x3473])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0257 : Tree := (.leaf
    [o29x2732,o29x2807,o29x2668,o29x3571,o29x9178,o29x3392,o29x3279])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0258 : Tree := (.leaf
    [o29x9345,o29x9331,o29x3075,o29x9310,o29x2900,o29x2892,o29x3473,o29x9610])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0259 : Tree := (.leaf
    [o29x2732,o29x3075,o29x2900,o29x3392,o29x3279])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0260 : Tree := (.split [o29x2805, o29x2798, o29x9193,
    o29x9077, o29x9084, o29x2758, o29x9022, o29x9078,
   o29x2808, o29x9008, o29x2610, o29x9509, o29x3406, o29x2778, o29x2765, o29x9162, o29x9542,
   o29x9518, o29x9189, o29x2957, o29x2958, o29x2711, o29x9627, o29x9628, o29x2795] q29x9f5_part_0256
    q29x9f5_part_0257 q29x9f5_part_0258 q29x9f5_part_0259)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0261 : Tree := (.leaf [o29x2798, o29x9193, o29x2696])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0262 : Tree := (.leaf
    [o29x2798,o29x9084,o29x9481,o29x2696,o29x9310,o29x3065,o29x9509,o29x3406,o29x9189])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0263 : Tree := (.leaf
    [o29x3045,o29x9481,o29x2696,o29x2743,o29x3065,o29x9620])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0264 : Tree := (.leaf
    [o29x3045,o29x9084,o29x9481,o29x3065,o29x9487])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0265 : Tree := (.split [o29x2805, o29x9275, o29x2904,
    o29x3180, o29x9345, o29x9609, o29x9331, o29x3075,
   o29x9618, o29x9024, o29x2808, o29x9008, o29x9145, o29x9434, o29x9128, o29x2610, o29x2900,
   o29x9347, o29x2629, o29x3687, o29x9546, o29x2711, o29x3036, o29x9456, o29x2892, o29x3473,
   o29x9166, o29x9610] q29x9f5_part_0261 q29x9f5_part_0262 q29x9f5_part_0263 q29x9f5_part_0264)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0266 : Tree := (.leaf [o29x9193, o29x9077, o29x9022,
    o29x9008,
   o29x2610, o29x2711, o29x9628, o29x2892, o29x9610])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0267 : Tree := (.leaf
    [o29x9077,o29x9022,o29x2610,o29x9544,o29x3665,o29x3279])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0268 : Tree := (.leaf
    [o29x3128,o29x3126,o29x9145,o29x9544,o29x3665])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0269 : Tree := (.leaf [o29x9480,o29x3126,o29x9544,o29x3665])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0270 : Tree := (.split [o29x2805, o29x2798, o29x9084,
    o29x3180, o29x9345, o29x2758, o29x3181, o29x9481,
   o29x9331, o29x3075, o29x9310, o29x3065, o29x9509, o29x3406, o29x9554, o29x2755, o29x9189,
   o29x9627, o29x2746, o29x3392, o29x3036] q29x9f5_part_0266 q29x9f5_part_0267 q29x9f5_part_0268
    q29x9f5_part_0269)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0271 : Tree := (.split [o29x9330, o29x2820,
   o29x9184, o29x9314, o29x9096, o29x2825, o29x9101, o29x3266, o29x9071, o29x9175, o29x3325,
   o29x3268, o29x3245, o29x9617, o29x9144, o29x9616, o29x9093, o29x9418, o29x9357, o29x3211,
   o29x2828, o29x3590, o29x3508, o29x3358, o29x2899, o29x9163, o29x9349, o29x9559, o29x3486,
   o29x2967, o29x9558, o29x3488, o29x3156, o29x3123, o29x3615, o29x2748, o29x9045, o29x9142,
   o29x9356, o29x9094] q29x9f5_part_0255 q29x9f5_part_0260 q29x9f5_part_0265 q29x9f5_part_0270)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0272 : Tree := (.leaf [o29x8983, o29x9193,
   o29x2808, o29x9008])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0273 : Tree := (.leaf [o29x8983,o29x9193,o29x2808])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0274 : Tree := (.leaf [o29x9193, o29x2820, o29x9314,
    o29x9481, o29x9022, o29x2610, o29x9627, o29x3156,
   o29x9544, o29x9356])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0275 : Tree := (.leaf [o29x9481,o29x9627,o29x9544,o29x9356])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0276 : Tree := (.split [o29x9077,
   o29x3325, o29x3358, o29x2668, o29x3488, o29x2966, o29x9142] q29x9f5_part_0272 q29x9f5_part_0273
    q29x9f5_part_0274 q29x9f5_part_0275)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0277 : Tree := (.leaf [o29x2742])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0278 : Tree := (.leaf [o29x2742])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0279 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0280 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0281 : Tree := (.split
    [o29x8983,o29x9077,o29x2947,o29x3325,o29x2668] q29x9f5_part_0277 q29x9f5_part_0278
    q29x9f5_part_0279 q29x9f5_part_0280)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0282 : Tree := (.leaf [o29x3180, o29x2820, o29x3075,
    o29x2668, o29x9142])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0283 : Tree := (.leaf [o29x2947,o29x2668])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0284 : Tree := (.leaf [o29x3180,o29x3075,o29x3126,o29x9142])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0285 : Tree := (.leaf [o29x3180,o29x3075,o29x3126,o29x2668])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0286 : Tree := (.split [o29x9314, o29x9175, o29x3325,
    o29x3065, o29x2900, o29x3358, o29x9627, o29x9544,
   o29x9356, o29x9094] q29x9f5_part_0282 q29x9f5_part_0283 q29x9f5_part_0284 q29x9f5_part_0285)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0287 : Tree := (.leaf [o29x9627, o29x9356])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0288 : Tree := (.leaf [o29x3533])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0289 : Tree := (.leaf
    [o29x3180,o29x3126,o29x3086,o29x9627,o29x9356])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0290 : Tree := (.leaf
    [o29x3180,o29x3126,o29x3086,o29x3533,o29x9356])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0291 : Tree := (.split [o29x2947, o29x9508, o29x3065,
    o29x2900, o29x3358, o29x9100, o29x9591, o29x3273,
   o29x2668, o29x9544] q29x9f5_part_0287 q29x9f5_part_0288 q29x9f5_part_0289 q29x9f5_part_0290)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0292 : Tree := (.split [o29x2805, o29x2732, o29x2798,
    o29x9084, o29x9330, o29x2758, o29x9096, o29x2825,
   o29x3266, o29x3268, o29x3245, o29x9023, o29x2659, o29x2806, o29x9093, o29x2828, o29x9509,
   o29x3590, o29x3508, o29x3406, o29x3571, o29x9378, o29x9349, o29x9559, o29x9542, o29x2755,
   o29x9518, o29x9170, o29x9558, o29x3123, o29x3392, o29x3279, o29x3280] q29x9f5_part_0276
    q29x9f5_part_0281 q29x9f5_part_0286 q29x9f5_part_0291)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0293 : Tree := (.leaf [o29x9313, o29x2825, o29x9128,
    o29x9316, o29x3695, o29x2711, o29x2967,
   o29x3123, o29x3473])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0294 : Tree := (.leaf
    [o29x9084,o29x2825,o29x9310,o29x9316,o29x9322,o29x9189,o29x2967,o29x3123,o29x3392])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0295 : Tree := (.leaf
    [o29x9313,o29x3086,o29x9316,o29x9322,o29x3123,o29x3392])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0296 : Tree := (.leaf
    [o29x9313,o29x2825,o29x3086,o29x9316,o29x9322,o29x3123,o29x3392])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0297 : Tree := (.split [o29x3045, o29x9275, o29x3266,
    o29x9071, o29x3509, o29x3325,
   o29x3268, o29x9616, o29x9145, o29x2828, o29x3590, o29x3508, o29x3135, o29x9558, o29x9620,
   o29x9405] q29x9f5_part_0293 q29x9f5_part_0294 q29x9f5_part_0295 q29x9f5_part_0296)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0298 : Tree := (.leaf [o29x3045, o29x9145, o29x9487])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0299 : Tree := (.leaf [o29x3406,o29x9487,o29x9387,o29x9500])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0300 : Tree := (.leaf [o29x3045,o29x9313,o29x9145,o29x9316])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0301 : Tree := (.leaf [o29x3045,o29x9313,o29x9487,o29x9387])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0302 : Tree := (.split [o29x3128, o29x9084, o29x9330,
    o29x2825, o29x3266, o29x9071, o29x3325, o29x3268,
   o29x2992, o29x9616, o29x3126, o29x9024, o29x9254, o29x9310, o29x2828, o29x9509, o29x3590,
   o29x3508, o29x3086, o29x9379, o29x9189, o29x2967, o29x9558, o29x3665, o29x3123, o29x3392,
   o29x9142, o29x3279] q29x9f5_part_0298 q29x9f5_part_0299 q29x9f5_part_0300 q29x9f5_part_0301)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0303 : Tree := (.leaf [o29x3293, o29x9616, o29x3590,
    o29x9317])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0304 : Tree := (.leaf
    [o29x2825,o29x3266,o29x9480,o29x3293,o29x3590,o29x9293,o29x9558,o29x9500])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0305 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0306 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0307 : Tree := (.split [o29x3045, o29x9275, o29x9313,
    o29x3509, o29x3325, o29x3185, o29x2992, o29x9145,
   o29x3508, o29x3086, o29x9316, o29x9322, o29x3694, o29x3135, o29x9445, o29x9620, o29x3123,
   o29x3392] q29x9f5_part_0303 q29x9f5_part_0304 q29x9f5_part_0305 q29x9f5_part_0306)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0308 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0309 : Tree := (.split [o29x2805, o29x3180, o29x2820,
    o29x9184, o29x9344, o29x9345, o29x9314, o29x2758,
   o29x9096, o29x3181, o29x9101, o29x9481, o29x9331, o29x3075, o29x3245, o29x9617, o29x9618,
   o29x2808, o29x2928, o29x3211, o29x9434, o29x3065, o29x9169, o29x2900, o29x3358, o29x9554,
   o29x9347, o29x3273, o29x3274, o29x9349, o29x9559, o29x9422, o29x9353, o29x3495, o29x9544,
   o29x3296, o29x9066, o29x3291, o29x3393, o29x3036, o29x9206, o29x9356, o29x3609, o29x9094,
   o29x3302, o29x3491] q29x9f5_part_0297 q29x9f5_part_0302 q29x9f5_part_0307 q29x9f5_part_0308)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0310 : Tree := (.leaf [o29x2992, o29x9349, o29x9632,
    o29x9206])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0311 : Tree := (.leaf
    [o29x2732,o29x2798,o29x2992,o29x2668,o29x3571,o29x9170])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0312 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0313 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0314 : Tree := (.split [o29x9330,
   o29x9314, o29x9071, o29x9331, o29x9175, o29x9289, o29x3211, o29x3406, o29x9591, o29x2755,
   o29x9353, o29x2967, o29x9487] q29x9f5_part_0310 q29x9f5_part_0311 q29x9f5_part_0312
    q29x9f5_part_0313)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0315 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0316 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0317 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0318 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0319 : Tree := (.split [o29x2732, o29x9330, o29x2947,
    o29x9023, o29x3406, o29x9591, o29x2668, o29x3571,
   o29x3533, o29x3281, o29x2755, o29x9632] q29x9f5_part_0315 q29x9f5_part_0316 q29x9f5_part_0317
    q29x9f5_part_0318)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0320 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0321 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0322 : Tree := (.split [o29x2805, o29x9084, o29x3180,
    o29x9344, o29x9345, o29x2758, o29x9096, o29x3181,
   o29x2825, o29x9101, o29x3266, o29x9481, o29x3075, o29x3268, o29x3245, o29x9617, o29x9618,
   o29x9616, o29x3126, o29x9237, o29x2928, o29x9254, o29x9310, o29x2828, o29x3065, o29x9509,
   o29x3590, o29x9169, o29x2900, o29x3508, o29x3086, o29x3358, o29x9554, o29x9629, o29x3273,
   o29x9630, o29x9631, o29x3274, o29x9559, o29x3135, o29x9189, o29x9627, o29x9558, o29x9544,
   o29x2746, o29x3665, o29x3123, o29x9474, o29x3392, o29x3291, o29x3036, o29x9387, o29x9500,
   o29x9514, o29x9356, o29x3609, o29x9094, o29x3279, o29x9109, o29x3280] q29x9f5_part_0314
    q29x9f5_part_0319 q29x9f5_part_0320 q29x9f5_part_0321)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0323 : Tree := (.split [o29x9197, o29x3604, o29x3286,
    o29x9070, o29x2775, o29x3288, o29x9536, o29x9300,
   o29x9047, o29x9553, o29x3067, o29x9087, o29x9424, o29x3554, o29x2814, o29x9334, o29x2800,
   o29x9099, o29x3083, o29x9027, o29x9303, o29x3474, o29x3475, o29x9625, o29x9626, o29x9258,
   o29x3412, o29x3289, o29x2781, o29x3684, o29x9532, o29x9537, o29x9561, o29x9089, o29x9350,
   o29x9486, o29x9328, o29x9212, o29x9200, o29x9534, o29x3306, o29x9562, o29x3701, o29x2888,
   o29x9172, o29x3671, o29x9105, o29x9446, o29x2813, o29x3206] q29x9f5_part_0271 q29x9f5_part_0292
    q29x9f5_part_0309 q29x9f5_part_0322)
/-- Generated certificate helper. -/
noncomputable def q29x9f5_part_0324 : Tree := (.split [] q29x9f5_part_0084 q29x9f5_part_0169
    q29x9f5_part_0250 q29x9f5_part_0323)

/-- Generated certificate tree. -/
noncomputable def q29x9f5 : Tree := q29x9f5_part_0324
theorem okq29x9f5 : (covered 29 dirs29 (4, 1, 2) (0, 0, -1) (1, 1, 0) q29x9f5 |||
  (sunMask% [
      "8904410008z13/8020000000044z574/21000420c00b0cz22/100121z39/30c00860c00004z89/",
      "28z32/8042008010802z46/1z17/4z474/1002z49/21z18/2z41/12008z41/2z61/2c618020208",
      "00802z14/820000000800051z14/4002z26/2z21/1z17/8z66/180000090000012240415100208",
      "z20/82az10/84010000000004z15/1100000000061000000008z19/80a01000000028z14/1z16/",
      "1z186/15z43/8008200000202011z105/460c0001z45/1z46/3z15/2z67/8z190/4z298/8z15/2",
      "20004z27/10002z16/8z16/240880100212020000002z17/84004800000101z15/2012z20/1z25",
      "/4z11/404z15/49104z28/480012008101090002208000400065800000000404z12/1z21/1021a",
      "z48/4z24/5000000002z19/1020274z12/1z14/1z40/480080000000004002z17/459048z27/20",
      "804z21/1z1256/11504z12/2a08z14/28200000410000008z495/7z53/1808z235/483z58/20cz",
      "10/6z15/4z663/8d004z54/1a2z14/28822208000104z635/418000000cz15/8z10/1284z78/8z",
      "655/1z24/8z24/12008000000004z35/8000000002z24/d04z23/8a1z34/110000001010082014",
      "z34/8z19/1061z11/2z20/8z17/308z14/10200080000100200108048z18/8z31/9z12/8001000",
      "f4z18/2b240802800082z19/8e01dz28/10068z18/20224z18/8"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
