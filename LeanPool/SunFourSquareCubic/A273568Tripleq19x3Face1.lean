/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x3 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x3f1` for the tripleq19x3face1 case. -/
noncomputable def q19x3f1_part_0000 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0001 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0002 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0003 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0004 : Tree := (.split [o19x2788, o19x2789, o19x2790,
    o19x2791, o19x2792, o19x2793, o19x2794,
    o19x2795, o19x2796, o19x2797, o19x2798, o19x2799, o19x2800, o19x2801, o19x2802, o19x2803,
    o19x2804, o19x2805, o19x2806, o19x2807, o19x2808, o19x2809, o19x2810, o19x2811, o19x2812,
    o19x2813] q19x3f1_part_0000 q19x3f1_part_0001 q19x3f1_part_0002 q19x3f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0005 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0006 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0007 : Tree := (.leaf [o19x2884,o19x2885,o19x2886])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0008 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0009 : Tree := (.leaf [o19x2885,o19x2886])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0010 : Tree := (.split [o19x2875, o19x2876, o19x2877,
    o19x2878, o19x2764, o19x2879, o19x2880, o19x2881,
   o19x2882, o19x2883, o19x2674, o19x2685] q19x3f1_part_0006 q19x3f1_part_0007 q19x3f1_part_0008
    q19x3f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0011 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0012 : Tree := (.leaf [o19x2884])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0013 : Tree := (.leaf [o19x2685])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0014 : Tree := (.leaf [o19x2884,o19x2764,o19x2685])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0015 : Tree := (.leaf [o19x2685])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0016 : Tree := (.split
    [o19x2789,o19x2876,o19x2886,o19x2878,o19x2887,o19x2802,o19x2641] q19x3f1_part_0012
    q19x3f1_part_0013 q19x3f1_part_0014 q19x3f1_part_0015)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0017 : Tree := (.split [o19x2858, o19x2859, o19x2860,
    o19x2660, o19x2861, o19x2791,
   o19x2792, o19x2862, o19x2863, o19x2864, o19x2865, o19x2866, o19x2867, o19x2868, o19x2869,
   o19x2870, o19x2682, o19x2871, o19x2809, o19x2872, o19x2873, o19x2874] q19x3f1_part_0005
    q19x3f1_part_0010 q19x3f1_part_0011 q19x3f1_part_0016)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0019 : Tree := (.leaf [o19x2693])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0020 : Tree := (.leaf [o19x2693])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0022 : Tree := (.split [o19x2886, o19x2905, o19x2880]
    q19x3f1_part_0018 q19x3f1_part_0019 q19x3f1_part_0020 q19x3f1_part_0021)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0023 : Tree := (.leaf [o19x2906])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0024 : Tree := (.leaf [o19x2906])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0025 : Tree := (.leaf [o19x2906])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0027 : Tree := (.split [o19x2693,o19x2905] q19x3f1_part_0023
    q19x3f1_part_0024 q19x3f1_part_0025 q19x3f1_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0028 : Tree := (.leaf [o19x2679])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0030 : Tree := (.leaf [o19x2679])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0031 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0032 : Tree := (.split [o19x2693,o19x2905,o19x2906]
    q19x3f1_part_0028 q19x3f1_part_0029 q19x3f1_part_0030 q19x3f1_part_0031)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0033 : Tree := (.leaf [o19x2905])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0034 : Tree := (.leaf [o19x2905])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0035 : Tree := (.leaf [o19x2905])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0037 : Tree := (.split [o19x2886,o19x2907] q19x3f1_part_0033
    q19x3f1_part_0034 q19x3f1_part_0035 q19x3f1_part_0036)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0038 : Tree := (.split [o19x2875, o19x2750, o19x2888,
    o19x2889, o19x2885, o19x2878, o19x2764, o19x2792,
   o19x2890, o19x2891, o19x2892, o19x2893, o19x2894, o19x2799, o19x2895, o19x2896, o19x2897,
   o19x2898, o19x2899, o19x2900, o19x2901, o19x2902, o19x2879, o19x2903, o19x2641, o19x2904,
   o19x2685] q19x3f1_part_0022 q19x3f1_part_0027 q19x3f1_part_0032 q19x3f1_part_0037)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0039 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0040 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0041 : Tree := (.leaf [o19x2891])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0042 : Tree := (.leaf [o19x2914])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0043 : Tree := (.leaf [o19x2891])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0044 : Tree := (.split [o19x2693,o19x2913,o19x2906]
    q19x3f1_part_0040 q19x3f1_part_0041 q19x3f1_part_0042 q19x3f1_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0045 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0046 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0047 : Tree := (.split [o19x2875, o19x2679, o19x2878,
    o19x2764, o19x2890, o19x2892, o19x2796, o19x2905,
   o19x2864, o19x2894, o19x2896, o19x2908, o19x2898, o19x2909, o19x2901, o19x2910, o19x2911,
   o19x2880, o19x2904, o19x2881, o19x2912] q19x3f1_part_0039 q19x3f1_part_0044 q19x3f1_part_0045
    q19x3f1_part_0046)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0048 : Tree := (.leaf [o19x2861, o19x2791])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0049 : Tree := (.leaf [o19x2875,o19x2892])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0050 : Tree := (.leaf [o19x2861,o19x2791])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0051 : Tree := (.leaf [o19x2861])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0052 : Tree := (.split [o19x2858, o19x2860, o19x2920,
   o19x2921, o19x2922, o19x2867, o19x2869] q19x3f1_part_0048 q19x3f1_part_0049 q19x3f1_part_0050
    q19x3f1_part_0051)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0053 : Tree := (.leaf [o19x2920,o19x2921])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0054 : Tree := (.leaf [o19x2920,o19x2921,o19x2896])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0055 : Tree := (.leaf [o19x2764,o19x2896])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0056 : Tree := (.leaf [o19x2920,o19x2921,o19x2896])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0057 : Tree := (.split
    [o19x2875,o19x2889,o19x2890,o19x2892,o19x2799] q19x3f1_part_0053 q19x3f1_part_0054
    q19x3f1_part_0055 q19x3f1_part_0056)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0058 : Tree := (.leaf [o19x2861, o19x2764, o19x2864,
   o19x2880, o19x2873])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0059 : Tree := (.leaf [o19x2764,o19x2896,o19x2879])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0060 : Tree := (.leaf [o19x2861,o19x2764,o19x2864,o19x2896])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0061 : Tree := (.leaf [o19x2921,o19x2923])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0062 : Tree := (.split [o19x2875, o19x2889, o19x2890,
    o19x2892, o19x2905] q19x3f1_part_0058 q19x3f1_part_0059 q19x3f1_part_0060 q19x3f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0063 : Tree := (.leaf [o19x2789, o19x2627,
   o19x2867, o19x2925])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0064 : Tree := (.leaf [o19x2875,o19x2627,o19x2892])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0065 : Tree := (.leaf [o19x2875,o19x2892,o19x2869])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0066 : Tree := (.leaf
    [o19x2875,o19x2789,o19x2627,o19x2892,o19x2926,o19x2925])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0067 : Tree := (.split [o19x2858, o19x2860, o19x2920,
    o19x2921, o19x2922, o19x2924] q19x3f1_part_0063 q19x3f1_part_0064 q19x3f1_part_0065
    q19x3f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0068 : Tree := (.split [o19x2859, o19x2660, o19x2915,
    o19x2876, o19x2885, o19x2877, o19x2886, o19x2878,
   o19x2792, o19x2891, o19x2868, o19x2870, o19x2916, o19x2637, o19x2641, o19x2872, o19x2882,
   o19x2883, o19x2917, o19x2918, o19x2919, o19x2685] q19x3f1_part_0052 q19x3f1_part_0057
    q19x3f1_part_0062 q19x3f1_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0069 : Tree := (.split [o19x2815, o19x2816, o19x2817,
    o19x2818, o19x2819, o19x2820, o19x2821, o19x2822,
   o19x2823, o19x2824, o19x2825, o19x2826, o19x2827, o19x2828, o19x2829, o19x2800, o19x2830,
   o19x2831, o19x2832, o19x2833, o19x2834, o19x2835, o19x2836, o19x2837, o19x2838, o19x2839,
   o19x2840, o19x2841, o19x2803, o19x2842, o19x2843, o19x2844, o19x2845, o19x2846, o19x2810,
   o19x2847, o19x2848, o19x2849, o19x2850, o19x2851, o19x2852, o19x2853, o19x2854, o19x2855,
   o19x2856, o19x2857] q19x3f1_part_0017 q19x3f1_part_0038 q19x3f1_part_0047 q19x3f1_part_0068)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0070 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0071 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0072 : Tree := (.leaf [o19x2954, o19x2660, o19x2955,
    o19x2956, o19x2808])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0073 : Tree := (.leaf [o19x2956,o19x2627,o19x2835])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0074 : Tree := (.leaf [o19x2660,o19x2816,o19x2627,o19x2809])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0075 : Tree := (.leaf [o19x2956,o19x2627])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0076 : Tree := (.split [o19x2861, o19x2878, o19x2948,
    o19x2949, o19x2950, o19x2951, o19x2926, o19x2641, o19x2952,
   o19x2883, o19x2953] q19x3f1_part_0072 q19x3f1_part_0073 q19x3f1_part_0074 q19x3f1_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0077 : Tree := (.leaf [o19x2956,
   o19x2816, o19x2861, o19x2950])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0078 : Tree := (.leaf [o19x2957,o19x2956,o19x2816])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0079 : Tree := (.leaf [o19x2816,o19x2867,o19x2830])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0080 : Tree := (.leaf [o19x2956,o19x2958])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0081 : Tree := (.split [o19x2660, o19x2627, o19x2824,
    o19x2827, o19x2926, o19x2671, o19x2641] q19x3f1_part_0077 q19x3f1_part_0078 q19x3f1_part_0079
    q19x3f1_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0082 : Tree := (.leaf [o19x2951])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0083 : Tree := (.leaf [o19x2685])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0085 : Tree := (.leaf [o19x2627,o19x2948,o19x2951,o19x2926])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0086 : Tree := (.split [o19x2660, o19x2816, o19x2861,
    o19x2949, o19x2867, o19x2827, o19x2671, o19x2641,
   o19x2953] q19x3f1_part_0082 q19x3f1_part_0083 q19x3f1_part_0084 q19x3f1_part_0085)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0087 : Tree := (.leaf [o19x2771, o19x2949, o19x2960,
   o19x2950, o19x2951])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0088 : Tree := (.leaf [o19x2771,o19x2835])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0089 : Tree := (.leaf [o19x2861,o19x2950,o19x2835,o19x2951])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0090 : Tree := (.leaf [o19x2771,o19x2951,o19x2952])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0091 : Tree := (.split [o19x2660, o19x2956, o19x2627,
    o19x2926, o19x2959] q19x3f1_part_0087 q19x3f1_part_0088 q19x3f1_part_0089 q19x3f1_part_0090)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0092 : Tree := (.split [o19x2858, o19x2885, o19x2877,
    o19x2886, o19x2817, o19x2818, o19x2819, o19x2891,
   o19x2922, o19x2940, o19x2825, o19x2868, o19x2941, o19x2942, o19x2800, o19x2833, o19x2834,
   o19x2943, o19x2944, o19x2945, o19x2946, o19x2925, o19x2947, o19x2924, o19x2855] q19x3f1_part_0076
    q19x3f1_part_0081 q19x3f1_part_0086 q19x3f1_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0093 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0094 : Tree := (.leaf [o19x2864])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0095 : Tree := (.leaf [o19x2864,o19x2896])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0096 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0097 : Tree := (.split [o19x2788, o19x2884, o19x2955,
   o19x2886] q19x3f1_part_0093 q19x3f1_part_0094 q19x3f1_part_0095 q19x3f1_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0098 : Tree := (.leaf [o19x2788, o19x2884])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0099 : Tree := (.leaf [o19x2878,o19x2671,o19x2641])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0100 : Tree := (.leaf [o19x2884,o19x2864,o19x2671,o19x2883])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0101 : Tree := (.leaf [o19x2671,o19x2641,o19x2947])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0102 : Tree := (.split [o19x2660, o19x2886, o19x2791,
    o19x2887, o19x2967, o19x2941, o19x2827, o19x2834,
   o19x2951, o19x2968, o19x2855] q19x3f1_part_0098 q19x3f1_part_0099 q19x3f1_part_0100
    q19x3f1_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0103 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0104 : Tree := (.leaf [o19x2886,o19x2818,o19x2671,o19x2855])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0105 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0106 : Tree := (.leaf [o19x2955,o19x2886])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0107 : Tree := (.split [o19x2788,o19x2884,o19x2864,o19x2827]
    q19x3f1_part_0103 q19x3f1_part_0104 q19x3f1_part_0105 q19x3f1_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0108 : Tree := (.leaf [o19x2788, o19x2926])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0109 : Tree := (.leaf [o19x2660])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0110 : Tree := (.leaf [o19x2788,o19x2884])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0111 : Tree := (.leaf [o19x2788,o19x2926])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0112 : Tree := (.split [o19x2955, o19x2885, o19x2886,
    o19x2922, o19x2967, o19x2941, o19x2969, o19x2834,
   o19x2943, o19x2945, o19x2951, o19x2808, o19x2855] q19x3f1_part_0108 q19x3f1_part_0109
    q19x3f1_part_0110 q19x3f1_part_0111)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0113 : Tree := (.split [o19x2858, o19x2816, o19x2877,
    o19x2861, o19x2819, o19x2961, o19x2949, o19x2798,
   o19x2962, o19x2868, o19x2942, o19x2800, o19x2963, o19x2833, o19x2950, o19x2964, o19x2809,
   o19x2952, o19x2873, o19x2953, o19x2965, o19x2966] q19x3f1_part_0097 q19x3f1_part_0102
    q19x3f1_part_0107 q19x3f1_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0114 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0115 : Tree := (.leaf [o19x2858,o19x2954,o19x2868,o19x2808])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0116 : Tree := (.leaf [o19x2868,o19x2976])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0117 : Tree := (.leaf [o19x2949,o19x2868])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0118 : Tree := (.leaf [o19x2954,o19x2976])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0119 : Tree := (.split [o19x2975,o19x2817,o19x2825,o19x2637]
    q19x3f1_part_0115 q19x3f1_part_0116 q19x3f1_part_0117 q19x3f1_part_0118)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0120 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0123 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0124 : Tree := (.split
    [o19x2858,o19x2954,o19x2955,o19x2825,o19x2868,o19x2808] q19x3f1_part_0120 q19x3f1_part_0121
    q19x3f1_part_0122 q19x3f1_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0125 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0126 : Tree := (.split [o19x2956, o19x2627, o19x2885,
    o19x2877, o19x2886, o19x2878, o19x2818, o19x2970,
   o19x2971, o19x2948, o19x2891, o19x2632, o19x2922, o19x2960, o19x2941, o19x2969, o19x2972,
   o19x2973, o19x2945, o19x2946, o19x2951, o19x2926, o19x2805, o19x2952, o19x2959, o19x2974]
    q19x3f1_part_0114 q19x3f1_part_0119 q19x3f1_part_0124 q19x3f1_part_0125)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0127 : Tree := (.split [o19x2789, o19x2859, o19x2927,
    o19x2915, o19x2876, o19x2792, o19x2862, o19x2928,
   o19x2921, o19x2929, o19x2866, o19x2826, o19x2930, o19x2931, o19x2932, o19x2802, o19x2933,
   o19x2934, o19x2935, o19x2936, o19x2937, o19x2812, o19x2938, o19x2939] q19x3f1_part_0071
    q19x3f1_part_0092 q19x3f1_part_0113 q19x3f1_part_0126)
/-- Generated certificate helper. -/
noncomputable def q19x3f1_part_0128 : Tree := (.split [] q19x3f1_part_0004 q19x3f1_part_0069
    q19x3f1_part_0070 q19x3f1_part_0127)

/-- Generated certificate tree. -/
noncomputable def q19x3f1 : Tree := q19x3f1_part_0128
theorem okq19x3f1 : (covered 19 dirs19 (1, 2, 4) (-1, 0, 0) (0, 1, 1) q19x3f1 |||
  (sunMask% [
      "15z23/az677/812000000244z17/2200008z689/21z15/2z673/4098z15/6z18/300004z133/80",
      "004z87/2000002408z53/1012z15/48z11/2000002408z132/490000090200008z194/1z237/8z",
      "34/1z59/8z172/8z205/c8z34/102z207/44z25/2408z55/22z149/1z226/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
