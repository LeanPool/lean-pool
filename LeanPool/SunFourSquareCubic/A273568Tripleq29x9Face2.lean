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


/-- Subdivision tree `q29x9f2` for the tripleq29x9face2 case. -/
noncomputable def q29x9f2_part_0000 : Tree := (.leaf [o29x9332, o29x9046])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0001 : Tree := (.leaf [o29x9046,o29x2661])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0002 : Tree := (.leaf [o29x9332,o29x9046])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0003 : Tree := (.leaf [o29x9046])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0004 : Tree := (.leaf [o29x9046])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0005 : Tree := (.leaf [o29x9046])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0006 : Tree := (.leaf [o29x2455])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0007 : Tree := (.split [o29x9332] q29x9f2_part_0003
    q29x9f2_part_0004 q29x9f2_part_0005 q29x9f2_part_0006)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0008 : Tree := (.split [o29x2510, o29x2511, o29x2557,
    o29x2517, o29x2983, o29x2855, o29x8943, o29x2460, o29x9126, o29x8948, o29x8951, o29x8952,
    o29x9397, o29x3504] q29x9f2_part_0000 q29x9f2_part_0001 q29x9f2_part_0002 q29x9f2_part_0007)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0009 : Tree := (.leaf [o29x2510, o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0010 : Tree := (.leaf [o29x2510,o29x8962])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0011 : Tree := (.leaf [o29x2510,o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0012 : Tree := (.leaf [o29x2510,o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0013 : Tree := (.split [o29x2557, o29x8939, o29x2864,
    o29x8940, o29x2855, o29x8943, o29x2625, o29x3437,
   o29x2458, o29x2695, o29x2459, o29x2460, o29x2619, o29x9046, o29x8998, o29x2761, o29x2532,
   o29x9007, o29x2867, o29x2856, o29x2471, o29x9128, o29x2857, o29x2609, o29x9009, o29x8951,
   o29x2661, o29x9157, o29x2498, o29x8963, o29x9398, o29x9138, o29x3438, o29x9097, o29x2970,
   o29x8977, o29x9081] q29x9f2_part_0009 q29x9f2_part_0010 q29x9f2_part_0011 q29x9f2_part_0012)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0014 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0015 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0016 : Tree := (.leaf [o29x8939])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0017 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0018 : Tree := (.split [o29x2511, o29x2557, o29x8943,
    o29x9213, o29x2619,
   o29x9277, o29x2856, o29x3379, o29x2471, o29x8951, o29x8952, o29x9397, o29x9402] q29x9f2_part_0014
    q29x9f2_part_0015 q29x9f2_part_0016 q29x9f2_part_0017)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0019 : Tree := (.leaf [o29x2510, o29x2511,
   o29x8943])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0020 : Tree := (.leaf [o29x2510,o29x8943,o29x2532])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0021 : Tree := (.leaf
    [o29x9069,o29x9203,o29x9277,o29x9397,o29x2887,o29x9404])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0022 : Tree := (.leaf
    [o29x9277,o29x3447,o29x9397,o29x9405,o29x9402])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0023 : Tree := (.split [o29x2557, o29x9077, o29x3128,
    o29x8940, o29x9213, o29x2619, o29x8998, o29x2856,
   o29x2471, o29x8951, o29x2661, o29x3472, o29x9097, o29x9403] q29x9f2_part_0019 q29x9f2_part_0020
    q29x9f2_part_0021 q29x9f2_part_0022)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0024 : Tree := (.leaf [o29x3315,
   o29x8940, o29x9402])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0025 : Tree := (.leaf
    [o29x9077,o29x3049,o29x8940,o29x8965,o29x2887,o29x9404])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0026 : Tree := (.leaf
    [o29x3315,o29x3049,o29x8965,o29x2887,o29x9404])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0027 : Tree := (.leaf [o29x3315,o29x3049,o29x9135,o29x9402])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0028 : Tree := (.split [o29x3071, o29x9069, o29x3128,
    o29x9203, o29x9277, o29x2907, o29x3447, o29x2856,
   o29x9147, o29x9397, o29x3487, o29x9403, o29x9405, o29x9406, o29x3445] q29x9f2_part_0024
    q29x9f2_part_0025 q29x9f2_part_0026 q29x9f2_part_0027)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0029 : Tree := (.leaf [o29x2511,
   o29x2557, o29x3452])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0030 : Tree := (.leaf [o29x2557,o29x2856,o29x3487])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0031 : Tree := (.leaf [o29x3045,o29x3052,o29x9292])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0032 : Tree := (.leaf [o29x3045,o29x2557,o29x2856,o29x3379])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0033 : Tree := (.split [o29x3071, o29x3315, o29x3173,
    o29x3128, o29x9213, o29x9277, o29x9167, o29x2907,
   o29x3447, o29x8951, o29x9263, o29x9135, o29x9397, o29x9405, o29x9402] q29x9f2_part_0029
    q29x9f2_part_0030 q29x9f2_part_0031 q29x9f2_part_0032)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0034 : Tree := (.split [o29x2864, o29x2560, o29x2983,
    o29x8942, o29x2855, o29x3437, o29x2459, o29x2460,
   o29x2761, o29x9315, o29x3080, o29x9357, o29x3127, o29x2535, o29x2857, o29x2609, o29x9009,
   o29x8981, o29x9157, o29x2871, o29x2493, o29x9399, o29x9400, o29x3021, o29x9398, o29x3237,
   o29x3441, o29x9401, o29x2863] q29x9f2_part_0018 q29x9f2_part_0023 q29x9f2_part_0028
    q29x9f2_part_0033)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0035 : Tree := (.leaf [o29x2455, o29x9409])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0036 : Tree := (.leaf [o29x3504])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0037 : Tree := (.leaf [o29x2455])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0038 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0039 : Tree := (.split [o29x2511, o29x2517, o29x9126,
    o29x2861] q29x9f2_part_0035 q29x9f2_part_0036 q29x9f2_part_0037 q29x9f2_part_0038)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0040 : Tree := (.leaf [o29x9046])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0041 : Tree := (.leaf [o29x9046])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0042 : Tree := (.leaf [o29x9046])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0043 : Tree := (.leaf [o29x3224])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0044 : Tree := (.split
    [o29x2511,o29x2517,o29x2855,o29x9126,o29x3504] q29x9f2_part_0040 q29x9f2_part_0041
    q29x9f2_part_0042 q29x9f2_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0045 : Tree := (.leaf [o29x3071, o29x3315, o29x9275,
    o29x2864, o29x3461, o29x2761, o29x2861, o29x3237,
   o29x9405, o29x3674])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0046 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0047 : Tree := (.leaf [o29x3045])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0048 : Tree := (.leaf [o29x3045])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0049 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0050 : Tree := (.split
    [o29x2511,o29x2455,o29x3461,o29x9409,o29x2861] q29x9f2_part_0046 q29x9f2_part_0047
    q29x9f2_part_0048 q29x9f2_part_0049)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0051 : Tree := (.split [o29x2557, o29x3452, o29x3173,
    o29x2560, o29x2983, o29x8943, o29x2459, o29x2619,
   o29x9332, o29x9277, o29x3443, o29x3447, o29x3080, o29x2856, o29x3379, o29x3127, o29x9009,
   o29x8951, o29x8981, o29x8952, o29x9263, o29x9407, o29x9400, o29x3021, o29x9135, o29x9408,
   o29x3459, o29x9397, o29x2863, o29x3460] q29x9f2_part_0039 q29x9f2_part_0044 q29x9f2_part_0045
    q29x9f2_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0052 : Tree := (.split [o29x8978, o29x2546, o29x9340,
    o29x9156, o29x9297, o29x9308, o29x9302,
    o29x9005, o29x8941, o29x9359, o29x2457, o29x3350, o29x3421, o29x9108, o29x9361, o29x8999,
    o29x9129, o29x9173, o29x9388, o29x3425, o29x8958, o29x9389, o29x8959, o29x9390, o29x9391,
    o29x9392, o29x2632, o29x3138, o29x3432, o29x2502, o29x9393, o29x9010, o29x9394, o29x9363,
    o29x9395, o29x3434, o29x3435, o29x9304, o29x9396] q29x9f2_part_0008 q29x9f2_part_0013
    q29x9f2_part_0034 q29x9f2_part_0051)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0057 : Tree := (.split [o29x2546, o29x2557, o29x8939,
    o29x2458, o29x2459, o29x3080, o29x3438, o29x8977] q29x9f2_part_0053 q29x9f2_part_0054
    q29x9f2_part_0055 q29x9f2_part_0056)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0058 : Tree := (.leaf [o29x8939,
   o29x9005, o29x2468, o29x2925, o29x3438])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0059 : Tree := (.leaf
    [o29x2904,o29x8986,o29x9167,o29x2467,o29x2925])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0060 : Tree := (.leaf [o29x2904,o29x9203,o29x9422,o29x9206])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0061 : Tree := (.leaf [o29x2546,o29x2904,o29x3438])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0062 : Tree := (.split [o29x2557, o29x2514, o29x8985,
    o29x8947, o29x9093, o29x8950, o29x9031, o29x2551,
   o29x9134, o29x9035, o29x9421, o29x3495, o29x2751, o29x2795, o29x8977] q29x9f2_part_0058
    q29x9f2_part_0059 q29x9f2_part_0060 q29x9f2_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0063 : Tree := (.leaf [o29x2557, o29x8950])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0064 : Tree := (.leaf [o29x9197])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0065 : Tree := (.leaf [o29x9197])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0066 : Tree := (.leaf [o29x2557,o29x8950])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0067 : Tree := (.split [o29x2546, o29x2514, o29x3128,
    o29x2904, o29x9203, o29x3307, o29x9093, o29x3080,
   o29x9357, o29x9031, o29x2887, o29x9423, o29x2795] q29x9f2_part_0063 q29x9f2_part_0064
    q29x9f2_part_0065 q29x9f2_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0068 : Tree := (.leaf [o29x8939,o29x3438,o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0069 : Tree := (.leaf
    [o29x2514,o29x2904,o29x9031,o29x2551,o29x3438,o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0070 : Tree := (.leaf
    [o29x3128,o29x2904,o29x9203,o29x9359,o29x9031])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0071 : Tree := (.leaf
    [o29x3128,o29x2904,o29x9359,o29x9031,o29x3438])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0072 : Tree := (.split
    [o29x2546,o29x2557,o29x2458,o29x2459,o29x3080] q29x9f2_part_0068 q29x9f2_part_0069
    q29x9f2_part_0070 q29x9f2_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0073 : Tree := (.split [o29x3689, o29x2513, o29x9156,
    o29x2864, o29x8940, o29x9158, o29x2855, o29x2826,
   o29x2460, o29x8998, o29x3423, o29x2532, o29x2931, o29x9418, o29x2471, o29x9168, o29x2535,
   o29x3474, o29x2610, o29x9169, o29x9009, o29x3475, o29x2661, o29x8958, o29x2611, o29x9419,
   o29x2833, o29x3432, o29x2583, o29x3695, o29x9010, o29x9139, o29x9420, o29x9142] q29x9f2_part_0057
    q29x9f2_part_0062 q29x9f2_part_0067 q29x9f2_part_0072)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0074 : Tree := (.leaf [o29x9197,
   o29x2514, o29x2864])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0075 : Tree := (.leaf [o29x9197,o29x2514,o29x8986])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0076 : Tree := (.leaf [o29x9197,o29x9388,o29x9039])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0077 : Tree := (.leaf [o29x9197,o29x2514,o29x2864])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0078 : Tree := (.split [o29x2546, o29x2513, o29x2904,
    o29x9203, o29x8940, o29x9158, o29x9020, o29x2826,
   o29x3316, o29x3295, o29x9087, o29x9424, o29x2532, o29x9093, o29x2866, o29x2606, o29x9418,
   o29x3130, o29x9168, o29x3474, o29x9176, o29x2610, o29x2858, o29x9169, o29x3475, o29x2661,
   o29x2611, o29x9031, o29x2551, o29x2745, o29x2495, o29x2846, o29x9151, o29x2887, o29x9137,
   o29x2583, o29x3495, o29x2848, o29x2751, o29x9142, o29x2795, o29x2813] q29x9f2_part_0074
    q29x9f2_part_0075 q29x9f2_part_0076 q29x9f2_part_0077)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0079 : Tree := (.leaf [o29x3307, o29x2535, o29x9151])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0080 : Tree := (.leaf [o29x3307])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0081 : Tree := (.leaf [o29x9151])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0084 : Tree := (.split [o29x9039,o29x2795] q29x9f2_part_0080
    q29x9f2_part_0081 q29x9f2_part_0082 q29x9f2_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0085 : Tree := (.leaf [o29x9039])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0086 : Tree := (.leaf [o29x9039])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0087 : Tree := (.leaf [o29x9039])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0089 : Tree := (.split [o29x3508] q29x9f2_part_0085
    q29x9f2_part_0086 q29x9f2_part_0087 q29x9f2_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0090 : Tree := (.leaf [o29x9156])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0091 : Tree := (.leaf [o29x3307])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0093 : Tree := (.leaf [o29x9156])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0094 : Tree := (.split [o29x2535,o29x3088] q29x9f2_part_0090
    q29x9f2_part_0091 q29x9f2_part_0092 q29x9f2_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0095 : Tree := (.split [o29x9197, o29x2546, o29x9340,
    o29x2904, o29x9203, o29x9330, o29x3295, o29x2866,
   o29x2606, o29x9357, o29x9425, o29x9176, o29x9426, o29x9388, o29x2887, o29x9327, o29x2583,
   o29x2848, o29x2751, o29x9142, o29x2796] q29x9f2_part_0079 q29x9f2_part_0084 q29x9f2_part_0089
    q29x9f2_part_0094)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0096 : Tree := (.leaf [o29x9158,
   o29x2826, o29x2532])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0097 : Tree := (.leaf [o29x9158,o29x2826,o29x2532])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0098 : Tree := (.leaf [o29x9158,o29x2826,o29x2532])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0100 : Tree := (.split [o29x9005, o29x2983, o29x8940,
    o29x9359, o29x2459, o29x2471,
   o29x3474, o29x9009, o29x2661, o29x2632, o29x3432, o29x9327, o29x9142] q29x9f2_part_0096
    q29x9f2_part_0097 q29x9f2_part_0098 q29x9f2_part_0099)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0101 : Tree := (.leaf [o29x9005, o29x2632])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0102 : Tree := (.leaf [o29x9197])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0103 : Tree := (.leaf [o29x9197])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0104 : Tree := (.leaf [o29x9197])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0105 : Tree := (.split [o29x8940, o29x9158, o29x2826,
    o29x2532, o29x9093, o29x2471, o29x3474, o29x2661,
   o29x3432, o29x9327, o29x2583, o29x9142] q29x9f2_part_0101 q29x9f2_part_0102 q29x9f2_part_0103
    q29x9f2_part_0104)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0106 : Tree := (.leaf [o29x9197,o29x3088,o29x9327])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0107 : Tree := (.leaf [o29x3071, o29x8940, o29x2459,
    o29x8965, o29x3487])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0108 : Tree := (.leaf
    [o29x8940,o29x2459,o29x3474,o29x8965,o29x3487])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0109 : Tree := (.leaf [o29x9197])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0110 : Tree := (.leaf
    [o29x3071,o29x2459,o29x9431,o29x9397,o29x3487])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0111 : Tree := (.split [o29x9005, o29x2983, o29x3049,
    o29x9359, o29x9430, o29x9009, o29x3021, o29x3432,
   o29x9327, o29x9405, o29x9354] q29x9f2_part_0107 q29x9f2_part_0108 q29x9f2_part_0109
    q29x9f2_part_0110)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0112 : Tree := (.split [o29x2546, o29x9340, o29x9156,
    o29x9308, o29x3128, o29x2904, o29x2864, o29x9203,
   o29x2855, o29x3307, o29x9424, o29x9361, o29x3080, o29x9418, o29x9357, o29x3127, o29x2535,
   o29x9426, o29x2610, o29x9169, o29x3475, o29x9427, o29x9428, o29x2887, o29x9423, o29x9394,
   o29x9403, o29x9429] q29x9f2_part_0100 q29x9f2_part_0105 q29x9f2_part_0106 q29x9f2_part_0111)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0113 : Tree := (.split [o29x2545, o29x9077, o29x2634,
    o29x9069, o29x2560, o29x8941, o29x8942, o29x2519,
   o29x3437, o29x3421, o29x2586, o29x2619, o29x2761, o29x9315, o29x9306, o29x3332, o29x9144,
   o29x9082, o29x2922, o29x9410, o29x9346, o29x2743, o29x2867, o29x9411, o29x2856, o29x9412,
   o29x9146, o29x2857, o29x9147, o29x2609, o29x2908, o29x9148, o29x9173, o29x9157, o29x9029,
   o29x2871, o29x9413, o29x3466, o29x9202, o29x2493, o29x9399, o29x3467, o29x2709, o29x9159,
   o29x3469, o29x9414, o29x2861, o29x9415, o29x9179, o29x2684, o29x9138, o29x9180, o29x9416,
   o29x3472, o29x2970, o29x9417, o29x3294, o29x9406, o29x8974, o29x9404, o29x3445, o29x9081]
    q29x9f2_part_0073 q29x9f2_part_0078 q29x9f2_part_0095 q29x9f2_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0114 : Tree := (.leaf [o29x2619])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0115 : Tree := (.leaf [o29x9197])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0116 : Tree := (.leaf [o29x9197])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0117 : Tree := (.leaf [o29x2733,o29x2502])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0118 : Tree := (.split [o29x3071, o29x9005, o29x8941,
    o29x9332, o29x9277,
   o29x3447, o29x9431, o29x9444, o29x3021, o29x9397] q29x9f2_part_0114 q29x9f2_part_0115
    q29x9f2_part_0116 q29x9f2_part_0117)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0119 : Tree := (.leaf [o29x9197,o29x2733,o29x9108,o29x2619])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0121 : Tree := (.leaf [o29x9197])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0122 : Tree := (.leaf [o29x9329])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0124 : Tree := (.split
    [o29x3045,o29x9338,o29x2733,o29x9302,o29x9328] q29x9f2_part_0120 q29x9f2_part_0121
    q29x9f2_part_0122 q29x9f2_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0125 : Tree := (.leaf [o29x2502])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0126 : Tree := (.leaf [o29x9338])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0127 : Tree := (.leaf [o29x9338])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0128 : Tree := (.leaf [o29x9338])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0129 : Tree := (.split [o29x3045, o29x2733, o29x9302,
    o29x9005, o29x9332, o29x3288, o29x3120, o29x9397,
   o29x9445] q29x9f2_part_0125 q29x9f2_part_0126 q29x9f2_part_0127 q29x9f2_part_0128)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0130 : Tree := (.split [o29x2546, o29x9156, o29x9308,
    o29x9069, o29x2560, o29x2983,
   o29x8942, o29x9359, o29x3490, o29x9175, o29x3325, o29x3185, o29x2761, o29x9315, o29x9185,
   o29x9424, o29x9410, o29x2993, o29x9441, o29x9334, o29x2535, o29x9412, o29x2609, o29x3475,
   o29x3088, o29x3025, o29x9442, o29x2861, o29x3366, o29x9415, o29x9443, o29x9180, o29x9401,
   o29x3294, o29x9354, o29x3445] q29x9f2_part_0118 q29x9f2_part_0119 q29x9f2_part_0124
    q29x9f2_part_0129)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0131 : Tree := (.leaf [o29x9156])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0132 : Tree := (.leaf [o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0133 : Tree := (.leaf [o29x3185,o29x3366,o29x9447])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0134 : Tree := (.leaf [o29x9156,o29x3185])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0135 : Tree := (.split [o29x9308, o29x8941, o29x2619,
   o29x9093, o29x2535, o29x3088, o29x9401] q29x9f2_part_0131 q29x9f2_part_0132 q29x9f2_part_0133
    q29x9f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0136 : Tree := (.leaf [o29x2684])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0137 : Tree := (.leaf [o29x9204,o29x2684])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0138 : Tree := (.leaf [o29x9204,o29x9448,o29x9447])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0139 : Tree := (.leaf [o29x2684,o29x9447,o29x3393])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0140 : Tree := (.split
    [o29x8941,o29x2619,o29x2606,o29x3508,o29x3002,o29x9081] q29x9f2_part_0136 q29x9f2_part_0137
    q29x9f2_part_0138 q29x9f2_part_0139)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0141 : Tree := (.leaf [o29x2619, o29x3366])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0143 : Tree := (.leaf [o29x3045])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0144 : Tree := (.leaf [o29x3045])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0145 : Tree := (.split [o29x9302, o29x3075, o29x3185,
    o29x9204, o29x3508, o29x3002, o29x9447, o29x3373] q29x9f2_part_0141 q29x9f2_part_0142
    q29x9f2_part_0143 q29x9f2_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0146 : Tree := (.leaf
    [o29x3045,o29x9308,o29x3185,o29x9185,o29x3508])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0147 : Tree := (.split [o29x9197, o29x2546, o29x9193,
    o29x9077, o29x2733, o29x9069, o29x8942, o29x2586,
   o29x8998, o29x3325, o29x2761, o29x9300, o29x9315, o29x2743, o29x2800, o29x9289, o29x9303,
   o29x9412, o29x2609, o29x9415, o29x3523, o29x9446] q29x9f2_part_0135 q29x9f2_part_0140
    q29x9f2_part_0145 q29x9f2_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0148 : Tree := (.leaf [o29x2546,
   o29x8942])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0149 : Tree := (.leaf [o29x2546,o29x9046])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0150 : Tree := (.leaf [o29x9308])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0151 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0152 : Tree := (.leaf [o29x9308])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0153 : Tree := (.leaf [o29x9308])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0154 : Tree := (.split [o29x2546] q29x9f2_part_0150
    q29x9f2_part_0151 q29x9f2_part_0152 q29x9f2_part_0153)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0155 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0156 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0157 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0159 : Tree := (.split [o29x9308,o29x2983,o29x3035]
    q29x9f2_part_0155 q29x9f2_part_0156 q29x9f2_part_0157 q29x9f2_part_0158)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0160 : Tree := (.split [o29x3045, o29x9329, o29x9338,
    o29x9311, o29x9193, o29x2733, o29x9069, o29x9302,
   o29x3180, o29x9360, o29x9251, o29x2586, o29x9332, o29x3325, o29x3185, o29x9300, o29x9315,
   o29x3293, o29x3309, o29x2993, o29x9065, o29x2743, o29x9334, o29x2808, o29x2800, o29x9289,
   o29x9145, o29x2609, o29x9335, o29x9190, o29x9328, o29x3523, o29x9172] q29x9f2_part_0148
    q29x9f2_part_0149 q29x9f2_part_0154 q29x9f2_part_0159)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0161 : Tree := (.leaf [o29x9397])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0162 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0163 : Tree := (.leaf [o29x9329])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0164 : Tree := (.leaf [o29x9397])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0165 : Tree := (.split [o29x2546, o29x9338, o29x9108]
    q29x9f2_part_0161 q29x9f2_part_0162 q29x9f2_part_0163 q29x9f2_part_0164)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0166 : Tree := (.leaf [o29x2546,o29x9329,o29x9338])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0167 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0168 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0170 : Tree := (.leaf [o29x2861])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0171 : Tree := (.split [o29x9329,o29x9338,o29x3015]
    q29x9f2_part_0167 q29x9f2_part_0168 q29x9f2_part_0169 q29x9f2_part_0170)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0172 : Tree := (.leaf [o29x9329,o29x9338,o29x3015,o29x2861])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0173 : Tree := (.split [o29x3045, o29x9311, o29x9156,
    o29x9193, o29x3315, o29x9308, o29x9302, o29x2983,
   o29x3180, o29x9359, o29x9143, o29x2625, o29x9251, o29x2988, o29x3509, o29x9332, o29x3325,
   o29x9277, o29x3185, o29x3288, o29x2992, o29x9300, o29x9315, o29x9449, o29x3447, o29x2993,
   o29x9334, o29x9289, o29x9303, o29x3120, o29x9290, o29x2609, o29x9165, o29x3014, o29x3146,
   o29x9292] q29x9f2_part_0165 q29x9f2_part_0166 q29x9f2_part_0171 q29x9f2_part_0172)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0174 : Tree := (.split [o29x2545, o29x9340, o29x9297,
    o29x3128, o29x2904, o29x2864, o29x9203, o29x3049,
   o29x9208, o29x3421, o29x9331, o29x9306, o29x9432, o29x9361, o29x9433, o29x3484, o29x2567,
   o29x2995, o29x3081, o29x9357, o29x3335, o29x9434, o29x2857, o29x9426, o29x9147, o29x2858,
   o29x9435, o29x9436, o29x2871, o29x3492, o29x9437, o29x3466, o29x9427, o29x9438, o29x2845,
   o29x9342, o29x2542, o29x9428, o29x2887, o29x9439, o29x2915, o29x3442, o29x9405, o29x3327,
   o29x3037, o29x9440] q29x9f2_part_0130 q29x9f2_part_0147 q29x9f2_part_0160 q29x9f2_part_0173)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0175 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0176 : Tree := (.leaf [o29x8979])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0177 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0178 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0179 : Tree := (.split [o29x8978,
   o29x3047, o29x3173, o29x3461, o29x2975, o29x9010] q29x9f2_part_0175 q29x9f2_part_0176
    q29x9f2_part_0177 q29x9f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0180 : Tree := (.leaf [o29x2557,
   o29x3461, o29x8999])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0181 : Tree := (.leaf [o29x2557,o29x8941,o29x8999,o29x2844])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0182 : Tree := (.leaf [o29x9203,o29x3059])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0183 : Tree := (.leaf [o29x3047])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0184 : Tree := (.split [o29x3173, o29x2856, o29x3379,
    o29x9323, o29x3520, o29x9010, o29x3674] q29x9f2_part_0180 q29x9f2_part_0181 q29x9f2_part_0182
    q29x9f2_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0185 : Tree := (.leaf [o29x3047, o29x2856, o29x2977])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0186 : Tree := (.leaf [o29x2856,o29x2858])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0187 : Tree := (.leaf [o29x9434,o29x2858])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0188 : Tree := (.leaf [o29x3047,o29x2977,o29x2858])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0189 : Tree := (.split [o29x2545, o29x2904, o29x9203,
    o29x2990, o29x3059, o29x9383, o29x3520, o29x9458] q29x9f2_part_0185 q29x9f2_part_0186
    q29x9f2_part_0187 q29x9f2_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0190 : Tree := (.leaf
    [o29x8978,o29x3177,o29x3047,o29x2975,o29x2856])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0191 : Tree := (.split [o29x2546,
   o29x3337, o29x3046, o29x9340, o29x2560, o29x2983, o29x9457, o29x9359, o29x8943, o29x2987,
   o29x3052, o29x9276, o29x2988, o29x2459, o29x9108, o29x9332, o29x9167, o29x3423, o29x9307,
   o29x9146, o29x9376, o29x8953, o29x3516, o29x9322, o29x3517, o29x9279, o29x9400, o29x3021,
   o29x9135, o29x3432, o29x2502, o29x3505, o29x9395, o29x3435, o29x9282] q29x9f2_part_0179
    q29x9f2_part_0184 q29x9f2_part_0189 q29x9f2_part_0190)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0192 : Tree := (.leaf [o29x3173,
   o29x8941, o29x2855, o29x3081, o29x3379])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0193 : Tree := (.leaf
    [o29x3173,o29x8941,o29x2855,o29x9213,o29x3081])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0194 : Tree := (.leaf [o29x2855,o29x9331,o29x3081,o29x2858])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0195 : Tree := (.leaf [o29x9331,o29x9307,o29x9434])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0196 : Tree := (.split [o29x3052, o29x9276, o29x2459,
   o29x8999, o29x2871, o29x9400, o29x9135, o29x3432, o29x3505, o29x9363] q29x9f2_part_0192
    q29x9f2_part_0193 q29x9f2_part_0194 q29x9f2_part_0195)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0197 : Tree := (.leaf [o29x2459, o29x3432])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0198 : Tree := (.leaf [o29x2459,o29x9147,o29x2858,o29x3432])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0199 : Tree := (.leaf
    [o29x2988,o29x9331,o29x9334,o29x9147,o29x2858])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0200 : Tree := (.leaf [o29x2459,o29x9331,o29x2858])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0201 : Tree := (.split [o29x9069, o29x8941, o29x2855,
    o29x3421, o29x8999, o29x3081, o29x2887, o29x9404] q29x9f2_part_0197 q29x9f2_part_0198
    q29x9f2_part_0199 q29x9f2_part_0200)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0203 : Tree := (.leaf [o29x9147])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0204 : Tree := (.leaf [o29x9147])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0205 : Tree := (.leaf [o29x3052])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0206 : Tree := (.split [o29x3046, o29x9276, o29x2988,
    o29x9331, o29x9334, o29x3081, o29x9303, o29x9434,
   o29x9290, o29x2858, o29x3146, o29x2887, o29x9445, o29x3505] q29x9f2_part_0202 q29x9f2_part_0203
    q29x9f2_part_0204 q29x9f2_part_0205)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0207 : Tree := (.leaf [o29x2459, o29x3059, o29x9383])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0208 : Tree := (.leaf [o29x2459,o29x8999,o29x2887])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0209 : Tree := (.leaf [o29x2988,o29x3146,o29x3020])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0210 : Tree := (.leaf [o29x3059,o29x3020])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0211 : Tree := (.split [o29x3046, o29x3052, o29x9276,
    o29x2990, o29x9307, o29x9434, o29x2858, o29x9279,
   o29x9400, o29x9135, o29x3432] q29x9f2_part_0207 q29x9f2_part_0208 q29x9f2_part_0209
    q29x9f2_part_0210)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0212 : Tree := (.split [o29x2545, o29x2546, o29x9340,
    o29x9308, o29x2904, o29x2560, o29x9203, o29x2983,
   o29x8942, o29x9359, o29x9108, o29x9332, o29x3185, o29x2993, o29x2567, o29x9357, o29x2609,
   o29x9376, o29x3021, o29x3520, o29x2502, o29x9395] q29x9f2_part_0196 q29x9f2_part_0201
    q29x9f2_part_0206 q29x9f2_part_0211)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0213 : Tree := (.leaf [o29x2546, o29x9135])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0214 : Tree := (.leaf [o29x2546,o29x3081])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0215 : Tree := (.leaf [o29x9303,o29x9256])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0216 : Tree := (.leaf [o29x9256])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0217 : Tree := (.split [o29x3689, o29x3052, o29x9307,
    o29x3020, o29x9279, o29x9461,
   o29x2502, o29x9140, o29x9282] q29x9f2_part_0213 q29x9f2_part_0214 q29x9f2_part_0215
    q29x9f2_part_0216)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0218 : Tree := (.leaf [o29x3052, o29x9307,
   o29x2502])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0219 : Tree := (.leaf [o29x9147])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0220 : Tree := (.leaf [o29x9256,o29x9337])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0221 : Tree := (.leaf [o29x3052,o29x9307,o29x9256,o29x2502])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0222 : Tree := (.split [o29x3689, o29x9311, o29x3081,
    o29x9303, o29x3020, o29x9445] q29x9f2_part_0218 q29x9f2_part_0219 q29x9f2_part_0220
    q29x9f2_part_0221)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0223 : Tree := (.leaf [o29x3689, o29x3052, o29x3055,
   o29x9307, o29x9343])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0224 : Tree := (.leaf [o29x3689,o29x9337])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0225 : Tree := (.leaf [o29x9284,o29x9245,o29x9307,o29x9337])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0226 : Tree := (.leaf
    [o29x9245,o29x3689,o29x3052,o29x3055,o29x9307])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0227 : Tree := (.split [o29x9311, o29x9249, o29x3081,
    o29x9303, o29x9256] q29x9f2_part_0223 q29x9f2_part_0224 q29x9f2_part_0225 q29x9f2_part_0226)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0228 : Tree := (.leaf
    [o29x9245,o29x3689,o29x9246,o29x9249,o29x3052,o29x3055,o29x9307])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0229 : Tree := (.split [o29x2545, o29x3046, o29x9308,
    o29x2904, o29x2864, o29x9203, o29x2983, o29x3049,
   o29x9359, o29x9251, o29x9276, o29x2988, o29x9108, o29x2990, o29x3509, o29x3129, o29x9332,
   o29x3185, o29x9459, o29x9253, o29x9289, o29x9434, o29x2857, o29x2858, o29x9376, o29x9261,
   o29x9262, o29x3146, o29x3021, o29x9265, o29x3432, o29x3505, o29x9460, o29x3327, o29x3036,
   o29x3523, o29x9206] q29x9f2_part_0217 q29x9f2_part_0222 q29x9f2_part_0227 q29x9f2_part_0228)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0230 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0231 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0232 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0233 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0234 : Tree := (.split [o29x3177, o29x3689, o29x8943,
    o29x9108, o29x2975, o29x9181, o29x2856,
   o29x9266] q29x9f2_part_0230 q29x9f2_part_0231 q29x9f2_part_0232 q29x9f2_part_0233)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0235 : Tree := (.leaf [o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0236 : Tree := (.leaf [o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0237 : Tree := (.leaf [o29x9245,o29x9246])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0238 : Tree := (.leaf [o29x9245,o29x9246])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0239 : Tree := (.split
    [o29x3689,o29x9108,o29x9181,o29x9434,o29x2858,o29x9400,o29x9135] q29x9f2_part_0235
    q29x9f2_part_0236 q29x9f2_part_0237 q29x9f2_part_0238)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0240 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0241 : Tree := (.leaf [o29x2858])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0242 : Tree := (.leaf [o29x2858])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0244 : Tree := (.split
    [o29x9245,o29x3689,o29x9246,o29x9434,o29x3327] q29x9f2_part_0240 q29x9f2_part_0241
    q29x9f2_part_0242 q29x9f2_part_0243)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0245 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0246 : Tree := (.split [o29x2545, o29x3046, o29x3047,
    o29x9308, o29x2904, o29x9203, o29x3049, o29x9231,
   o29x2987, o29x3052, o29x2989, o29x2990, o29x3509, o29x3129, o29x9332, o29x3185, o29x9253,
   o29x9289, o29x2977, o29x3379, o29x3055, o29x2857, o29x3059, o29x9435, o29x9376, o29x9261,
   o29x9262, o29x9437, o29x9279, o29x3021, o29x9462, o29x9461, o29x3355, o29x3432, o29x3032,
   o29x9282] q29x9f2_part_0234 q29x9f2_part_0239 q29x9f2_part_0244 q29x9f2_part_0245)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0247 : Tree := (.split [o29x3045, o29x9450, o29x9156,
    o29x3315, o29x2634, o29x9275, o29x9302, o29x9005,
   o29x3329, o29x3454, o29x9208, o29x9451, o29x9277, o29x2890, o29x3307, o29x9306, o29x9449,
   o29x3444, o29x3447, o29x3484, o29x2531, o29x3130, o29x3127, o29x3120, o29x9412, o29x2908,
   o29x9211, o29x3512, o29x9452, o29x9453, o29x9454, o29x9389, o29x9419, o29x9202, o29x3224,
   o29x9399, o29x9309, o29x3151, o29x3261, o29x3061, o29x9455, o29x2861, o29x3237, o29x9397,
   o29x9292, o29x9403, o29x3442, o29x9405, o29x9456, o29x2863, o29x9280] q29x9f2_part_0191
    q29x9f2_part_0212 q29x9f2_part_0229 q29x9f2_part_0246)
/-- Generated certificate helper. -/
noncomputable def q29x9f2_part_0248 : Tree := (.split [] q29x9f2_part_0052 q29x9f2_part_0113
    q29x9f2_part_0174 q29x9f2_part_0247)

/-- Generated certificate tree. -/
noncomputable def q29x9f2 : Tree := q29x9f2_part_0248
theorem okq29x9f2 : (covered 29 dirs29 (4, 1, 2) (0, 1, 0) (1, 0, 1) q29x9f2 |||
  (sunMask% [
      "2z854/1201z33/208202001z28/8z34/40032az35/1z47/4202z18/4004z37/8z17/4z16/104z2",
      "7/4020808z19/40822200000004011z29/444z15/220000008z124/2z1019/az42/2800004z389",
      "/4z27/4z187/202z314/8z25/4z12/4z120/1z667/1z105/d04z70/1008z73/2002z19/18z257/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
