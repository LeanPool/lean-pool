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


/-- Subdivision tree `q29x9f1` for the tripleq29x9face1 case. -/
noncomputable def q29x9f1_part_0000 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0001 : Tree := (.leaf
    [o29x9284,o29x9285,o29x3085,o29x3065,o29x3147])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0002 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0003 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0004 : Tree := (.leaf [o29x3689,o29x9206])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0005 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0006 : Tree := (.split [o29x2904,o29x3085,o29x3147]
    q29x9f1_part_0002 q29x9f1_part_0003 q29x9f1_part_0004 q29x9f1_part_0005)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0007 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0008 : Tree := (.split [o29x2545, o29x3045, o29x3046,
    o29x3047, o29x3315, o29x2634,
    o29x9275, o29x3049, o29x3051, o29x9231, o29x3052, o29x9276, o29x3129, o29x9277, o29x3053,
    o29x3444, o29x3055, o29x3130, o29x3056, o29x2857, o29x3059, o29x9278, o29x9279, o29x3460,
    o29x9280, o29x9281, o29x9282] q29x9f1_part_0000 q29x9f1_part_0001 q29x9f1_part_0006
    q29x9f1_part_0007)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0009 : Tree := (.leaf [o29x3052])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0010 : Tree := (.leaf [o29x9298])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0011 : Tree := (.leaf [o29x3052])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0012 : Tree := (.leaf [o29x3052])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0013 : Tree := (.split [o29x3045, o29x3047, o29x9297,
    o29x9285,
   o29x3049, o29x9231, o29x3129, o29x9277, o29x2857, o29x9280] q29x9f1_part_0009 q29x9f1_part_0010
    q29x9f1_part_0011 q29x9f1_part_0012)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0014 : Tree := (.leaf [o29x3045])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0015 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0016 : Tree := (.leaf [o29x3045])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0017 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0018 : Tree := (.split
    [o29x9299,o29x9298,o29x9285,o29x9300,o29x9301] q29x9f1_part_0014 q29x9f1_part_0015
    q29x9f1_part_0016 q29x9f1_part_0017)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0019 : Tree := (.leaf [o29x9193])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0020 : Tree := (.leaf [o29x9298])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0021 : Tree := (.leaf [o29x9193,o29x3308])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0022 : Tree := (.leaf [o29x9299])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0023 : Tree := (.split [o29x3045, o29x9297, o29x9302,
    o29x9203, o29x3049, o29x9277, o29x9300, o29x9303,
   o29x2857, o29x9304] q29x9f1_part_0019 q29x9f1_part_0020 q29x9f1_part_0021 q29x9f1_part_0022)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0024 : Tree := (.leaf [o29x9299,o29x9298,o29x9305])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0025 : Tree := (.split [o29x2545, o29x9284, o29x3046,
    o29x3071, o29x3315, o29x3072, o29x9286, o29x9276,
   o29x3075, o29x9287, o29x9288, o29x9289, o29x3056, o29x3145, o29x3085, o29x3065, o29x9290,
   o29x3058, o29x9291, o29x3147, o29x3093, o29x3094, o29x3096, o29x3225, o29x9292, o29x9293,
   o29x9294, o29x9295, o29x9296, o29x9282] q29x9f1_part_0013 q29x9f1_part_0018 q29x9f1_part_0023
    q29x9f1_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0026 : Tree := (.leaf [o29x9308, o29x3052, o29x3444,
    o29x3055,
   o29x9290, o29x9309, o29x9295, o29x9206])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0027 : Tree := (.leaf [o29x3052])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0028 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0031 : Tree := (.split
    [o29x9193,o29x9308,o29x3055,o29x9303,o29x9310,o29x9290,o29x9295] q29x9f1_part_0027
    q29x9f1_part_0028 q29x9f1_part_0029 q29x9f1_part_0030)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0032 : Tree := (.leaf [o29x3052])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0035 : Tree := (.leaf [o29x3052])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0036 : Tree := (.split
    [o29x9193,o29x9308,o29x3055,o29x9303,o29x9290,o29x9309,o29x3442] q29x9f1_part_0032
    q29x9f1_part_0033 q29x9f1_part_0034 q29x9f1_part_0035)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0038 : Tree := (.leaf [o29x9303])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0039 : Tree := (.leaf [o29x9303])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0040 : Tree := (.leaf [o29x9285])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0041 : Tree := (.split
    [o29x9308,o29x3052,o29x3444,o29x3055,o29x9310,o29x9279,o29x9295] q29x9f1_part_0037
    q29x9f1_part_0038 q29x9f1_part_0039 q29x9f1_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0042 : Tree := (.split [o29x2545, o29x9284, o29x3045,
    o29x3046, o29x3315, o29x9297, o29x9275, o29x9302,
   o29x2904, o29x9203, o29x3049, o29x9276, o29x3129, o29x9277, o29x9300, o29x9306, o29x3447,
   o29x9289, o29x3130, o29x9307, o29x3120, o29x3145, o29x3085, o29x2857, o29x3107, o29x3147,
   o29x3094, o29x9292, o29x3523, o29x9280] q29x9f1_part_0026 q29x9f1_part_0031 q29x9f1_part_0036
    q29x9f1_part_0041)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0043 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0044 : Tree := (.split [o29x9245, o29x9246, o29x2983,
    o29x9247, o29x9248, o29x2986, o29x9249,
    o29x9250, o29x9251, o29x2988, o29x2989, o29x2990, o29x3509, o29x2992, o29x9252, o29x9253,
    o29x2993, o29x3379, o29x9254, o29x9255, o29x9256, o29x3002, o29x9257, o29x3239, o29x9258,
    o29x9259, o29x3005, o29x3010, o29x9260, o29x9261, o29x9262, o29x3017, o29x9263, o29x3021,
    o29x3025, o29x9264, o29x9265, o29x9266, o29x3029, o29x9267, o29x3367, o29x3032, o29x9268,
    o29x3034, o29x9269, o29x9270, o29x9271, o29x3393, o29x3036, o29x3037, o29x9272, o29x9273,
    o29x9274, o29x3043] q29x9f1_part_0008 q29x9f1_part_0025 q29x9f1_part_0042 q29x9f1_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0045 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0046 : Tree := (.leaf [o29x9284,
   o29x9338, o29x9339, o29x9156, o29x9308, o29x2989])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0047 : Tree := (.leaf [o29x3325])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0048 : Tree := (.leaf [o29x2733])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0049 : Tree := (.leaf [o29x2733])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0050 : Tree := (.leaf [o29x9277])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0051 : Tree := (.split [o29x9284, o29x9338, o29x9339,
    o29x3182, o29x2989, o29x2808, o29x2800, o29x3065,
   o29x2871] q29x9f1_part_0047 q29x9f1_part_0048 q29x9f1_part_0049 q29x9f1_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0055 : Tree := (.leaf [o29x9284])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0056 : Tree := (.split [o29x9338, o29x9340, o29x9308,
    o29x3182, o29x3325, o29x9277, o29x9306, o29x2808,
   o29x9341, o29x9342, o29x2542, o29x3505, o29x3327] q29x9f1_part_0052 q29x9f1_part_0053
    q29x9f1_part_0054 q29x9f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0057 : Tree := (.leaf [o29x2871])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0058 : Tree := (.leaf [o29x9338])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0059 : Tree := (.leaf [o29x9338])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0060 : Tree := (.leaf [o29x9343])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0061 : Tree := (.split
    [o29x9284,o29x9339,o29x9156,o29x2989,o29x9277,o29x3065,o29x3430] q29x9f1_part_0057
    q29x9f1_part_0058 q29x9f1_part_0059 q29x9f1_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0062 : Tree := (.split [o29x2545, o29x9329, o29x9193,
    o29x3315, o29x9297, o29x9302, o29x2904,
   o29x2864, o29x9203, o29x2983, o29x9330, o29x2986, o29x9276, o29x2988, o29x9331, o29x9332,
   o29x3185, o29x3288, o29x9333, o29x9253, o29x2993, o29x9334, o29x2995, o29x9289, o29x9303,
   o29x2857, o29x2858, o29x9335, o29x3015, o29x3017, o29x9336, o29x3146, o29x9265, o29x9266,
   o29x3486, o29x9292, o29x9337, o29x9270, o29x3035, o29x3523, o29x9304] q29x9f1_part_0046
    q29x9f1_part_0051 q29x9f1_part_0056 q29x9f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0063 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0064 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0065 : Tree := (.leaf [o29x9298])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0066 : Tree := (.leaf [o29x2805])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0067 : Tree := (.leaf [o29x9340,o29x9358,o29x9167,o29x3695])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0068 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0069 : Tree := (.split [o29x3337, o29x3338, o29x2733,
    o29x9302, o29x3049, o29x3329, o29x3484, o29x2993,
   o29x2928, o29x9357, o29x3335, o29x3508, o29x3239, o29x3330, o29x9292, o29x3523, o29x3473]
    q29x9f1_part_0065 q29x9f1_part_0066 q29x9f1_part_0067 q29x9f1_part_0068)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0070 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0071 : Tree := (.split [o29x9197, o29x3286, o29x9193,
    o29x2864, o29x3180, o29x2820, o29x9344, o29x9345,
   o29x9096, o29x3181, o29x9331, o29x3185, o29x3288, o29x2922, o29x9346, o29x2867, o29x2808,
   o29x2800, o29x9099, o29x9289, o29x3211, o29x3065, o29x9169, o29x2900, o29x3358, o29x9347,
   o29x9348, o29x9349, o29x9350, o29x9265, o29x9351, o29x3201, o29x9352, o29x9353, o29x3323,
   o29x3495, o29x3324, o29x3291, o29x9354, o29x9296, o29x9355, o29x9356] q29x9f1_part_0063
    q29x9f1_part_0064 q29x9f1_part_0069 q29x9f1_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0072 : Tree := (.leaf [o29x9308])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0073 : Tree := (.leaf [o29x2743])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0074 : Tree := (.leaf [o29x9308])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0076 : Tree := (.split [o29x2545, o29x3315,
   o29x9203, o29x2983, o29x9306, o29x2995, o29x9342, o29x3035, o29x3327] q29x9f1_part_0072
    q29x9f1_part_0073 q29x9f1_part_0074 q29x9f1_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0078 : Tree := (.leaf [o29x3065])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0080 : Tree := (.leaf [o29x3065])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0081 : Tree := (.split [o29x3286,o29x9345,o29x3473]
    q29x9f1_part_0077 q29x9f1_part_0078 q29x9f1_part_0079 q29x9f1_part_0080)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0082 : Tree := (.leaf [o29x3035])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0083 : Tree := (.leaf [o29x9099])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0086 : Tree := (.split [o29x9069, o29x9203, o29x2983,
    o29x9306, o29x9065, o29x2743, o29x2995, o29x9342,
   o29x2542] q29x9f1_part_0082 q29x9f1_part_0083 q29x9f1_part_0084 q29x9f1_part_0085)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0087 : Tree := (.leaf [o29x2545, o29x9203, o29x9306,
   o29x3065, o29x3035, o29x3327])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0088 : Tree := (.leaf [o29x3286,o29x9345,o29x3065])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0089 : Tree := (.leaf [o29x9203,o29x9306,o29x3035,o29x9363])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0090 : Tree := (.leaf [o29x9284,o29x9339,o29x3065])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0091 : Tree := (.split [o29x3315, o29x2983, o29x2995,
    o29x3118, o29x9182] q29x9f1_part_0087 q29x9f1_part_0088 q29x9f1_part_0089 q29x9f1_part_0090)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0092 : Tree := (.split [o29x3337, o29x3338, o29x9329,
    o29x9338, o29x9340, o29x9193, o29x9297, o29x2733,
   o29x9302, o29x2864, o29x3049, o29x2820, o29x3329, o29x9359, o29x3182, o29x9360, o29x9332,
   o29x3325, o29x3185, o29x3288, o29x2890, o29x9167, o29x9333, o29x9361, o29x2922, o29x9346,
   o29x3484, o29x9334, o29x2867, o29x2808, o29x9289, o29x9357, o29x3211, o29x9303, o29x3335,
   o29x9147, o29x9347, o29x9362, o29x3330, o29x9161, o29x9335, o29x3414, o29x9341, o29x3146,
   o29x2541, o29x9292, o29x3323, o29x3523, o29x9296, o29x9304] q29x9f1_part_0076 q29x9f1_part_0081
    q29x9f1_part_0086 q29x9f1_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0093 : Tree := (.leaf [o29x2545,
   o29x9245, o29x9297, o29x9203, o29x9330, o29x2988, o29x9332, o29x9289, o29x9303, o29x3523])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0094 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0095 : Tree := (.leaf [o29x2545, o29x9203])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0096 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0097 : Tree := (.leaf [o29x3338,o29x9298])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0098 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0099 : Tree := (.split [o29x9338, o29x9297, o29x2864,
    o29x9330, o29x3329, o29x2988, o29x9332, o29x2922,
   o29x9346, o29x2867, o29x9289, o29x9303, o29x9147, o29x2858, o29x2900, o29x3428, o29x9374,
   o29x9296, o29x9356] q29x9f1_part_0095 q29x9f1_part_0096 q29x9f1_part_0097 q29x9f1_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0100 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0101 : Tree := (.split [o29x9284, o29x3046, o29x9329,
    o29x9339, o29x9193, o29x3315, o29x9302, o29x2983,
   o29x9344, o29x3181, o29x9248, o29x2986, o29x2989, o29x9364, o29x3185, o29x9333, o29x9361,
   o29x9365, o29x3118, o29x3065, o29x3005, o29x3382, o29x9366, o29x9367, o29x9349, o29x9368,
   o29x9369, o29x9265, o29x3201, o29x9266, o29x9370, o29x9292, o29x9353, o29x9371, o29x9293,
   o29x3367, o29x9372, o29x3035, o29x3324, o29x3331, o29x9373, o29x9304] q29x9f1_part_0093
    q29x9f1_part_0094 q29x9f1_part_0099 q29x9f1_part_0100)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0102 : Tree := (.split [o29x3045, o29x9311, o29x9275,
    o29x9312, o29x9313, o29x9314, o29x2987, o29x3509,
   o29x2992, o29x9300, o29x3307, o29x9315, o29x3308, o29x3293, o29x3067, o29x3309, o29x3080,
   o29x3081, o29x3083, o29x3127, o29x3145, o29x3085, o29x9290, o29x3086, o29x9316, o29x3310,
   o29x9317, o29x9318, o29x9258, o29x9319, o29x9320, o29x9321, o29x9322, o29x9323, o29x3289,
   o29x3595, o29x3089, o29x3013, o29x3014, o29x9324, o29x9190, o29x9325, o29x3225, o29x3313,
   o29x3029, o29x3227, o29x9326, o29x9327, o29x9328, o29x9269, o29x3442, o29x3140, o29x3036,
   o29x3232] q29x9f1_part_0062 q29x9f1_part_0071 q29x9f1_part_0092 q29x9f1_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0103 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0104 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0105 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0106 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0107 : Tree := (.split [o29x9299, o29x9245, o29x3046,
    o29x3315, o29x3072, o29x9286, o29x9247, o29x3182,
   o29x9375, o29x9287, o29x3246, o29x3234, o29x9254, o29x9310, o29x3145, o29x9290, o29x3358,
   o29x9376, o29x9377, o29x3175, o29x9291, o29x3359, o29x3220, o29x3697, o29x9378, o29x3275,
   o29x9379, o29x9380, o29x9381, o29x9260, o29x9382, o29x3244, o29x9261, o29x9262, o29x9383,
   o29x3093, o29x3096, o29x3361, o29x3097, o29x3362, o29x9384, o29x3369, o29x9385, o29x3371,
   o29x9386, o29x9387, o29x9296, o29x3279, o29x3205] q29x9f1_part_0103 q29x9f1_part_0104
    q29x9f1_part_0105 q29x9f1_part_0106)
/-- Generated certificate helper. -/
noncomputable def q29x9f1_part_0108 : Tree := (.split [] q29x9f1_part_0044 q29x9f1_part_0045
    q29x9f1_part_0102 q29x9f1_part_0107)

/-- Generated certificate tree. -/
noncomputable def q29x9f1 : Tree := q29x9f1_part_0108
theorem okq29x9f1 : (covered 29 dirs29 (4, 1, 2) (-1, 0, 0) (0, 1, 1) q29x9f1 |||
  (sunMask% [
      "1z34/1z3089/202z17/2z1204/1z1667/4z936/2z395/1z240/1041z11/2z38/208z14/1z225/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
