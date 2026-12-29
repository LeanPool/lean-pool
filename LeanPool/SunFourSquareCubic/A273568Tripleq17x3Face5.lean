/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x3 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x3f5` for the tripleq17x3face5 case. -/
noncomputable def q17x3f5 : Tree :=
  (.split [] (.split [o17x2543, o17x2486, o17x2699, o17x2479, o17x2533, o17x2345, o17x2484,
    o17x2535, o17x2347, o17x2680, o17x2569, o17x2476, o17x2516, o17x2684, o17x2517, o17x2571,
    o17x2854, o17x3021, o17x2565, o17x2494, o17x2566, o17x3022, o17x2480, o17x3023, o17x2865,
    o17x2441, o17x2862, o17x2482, o17x3024, o17x3025, o17x2733, o17x2473, o17x2366, o17x3026,
    o17x2452, o17x2478] (.split [o17x2485, o17x2544, o17x2545, o17x2487, o17x2488, o17x2447,
    o17x2419, o17x2438, o17x2379, o17x2513, o17x2402, o17x2536, o17x2470, o17x2349, o17x2521,
    o17x2853, o17x2351, o17x2537, o17x2553, o17x2524, o17x2554, o17x2531, o17x2477, o17x2505,
    o17x2411, o17x2540, o17x2561] (.leaf [o17x2563, o17x2568, o17x2842, o17x3027])
 (.split [o17x2563,o17x2666] (.leaf [o17x2842])
 (.leaf [o17x2570])
 (.leaf [])
 (.leaf [o17x2570]))
 (.leaf [o17x2841,o17x2563,o17x2847])
 (.split [o17x2423,o17x2666] (.leaf [])
 (.leaf [])
 (.leaf [o17x2512])
 (.leaf [o17x2760])))
 (.split [o17x2485, o17x2544, o17x2487, o17x2488, o17x2558, o17x2447, o17x2419, o17x2438,
   o17x2559, o17x2536, o17x2470, o17x2349, o17x2423, o17x2666, o17x2424, o17x2351, o17x2553,
   o17x2524, o17x2803, o17x2882, o17x2505, o17x2368, o17x2369, o17x2374, o17x2540] (.leaf
   [o17x2545, o17x2552, o17x2561])
 (.split [o17x2545,o17x2552] (.leaf [o17x2561])
 (.leaf [])
 (.leaf [o17x2561])
 (.leaf [o17x2561]))
 (.split [o17x2545,o17x2411,o17x2561] (.leaf [o17x2563,o17x2570])
 (.leaf [o17x2552])
 (.leaf [o17x2760])
 (.leaf [o17x2350]))
 (.split [o17x2715,o17x2350,o17x2561] (.leaf [o17x2545])
 (.leaf [])
 (.leaf [o17x2457])
 (.leaf [o17x2457])))
 (.split [o17x2512, o17x2485, o17x2488, o17x2419, o17x2438, o17x2457, o17x2681, o17x2536,
   o17x2349, o17x2852, o17x2521, o17x2853, o17x2351, o17x3028, o17x2524, o17x3029, o17x3027,
   o17x2882, o17x2531, o17x2477, o17x2880, o17x2939, o17x2411, o17x2561] (.split [o17x2447]
   (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x2447] (.leaf [])
 (.leaf [])
 (.leaf [o17x2474])
 (.leaf [o17x2474]))
 (.split [o17x2447] (.leaf [])
 (.leaf [o17x2474])
 (.leaf [])
 (.leaf [o17x2474]))
 (.split [o17x2474] (.leaf [o17x2447])
 (.leaf [o17x2468])
 (.leaf [o17x2468])
 (.leaf [o17x2468])))
 (.split [o17x2544, o17x2558, o17x2419, o17x3030, o17x2559, o17x2457, o17x2715, o17x2474,
   o17x2560, o17x2351, o17x2637, o17x2481, o17x3031, o17x2477, o17x3032, o17x2505, o17x3033,
   o17x2760, o17x2869, o17x2939, o17x2561] (.leaf [o17x2485, o17x2487, o17x2488, o17x2447,
   o17x2438, o17x2536, o17x2470, o17x2349, o17x2666, o17x2424, o17x2853, o17x2882, o17x2369,
   o17x2540])
 (.split [o17x2468, o17x2485, o17x2487, o17x2434, o17x2438, o17x2536, o17x2470, o17x2349] (.leaf
   [o17x2369])
 (.leaf [o17x2629])
 (.leaf [o17x2369])
 (.leaf []))
 (.leaf [o17x2679,o17x2512,o17x2468])
 (.split [o17x2679,o17x2468,o17x2625,o17x2458,o17x2350] (.leaf [o17x2512])
 (.leaf [o17x2349,o17x2483])
 (.leaf [o17x2512])
 (.leaf [o17x2483,o17x3034,o17x2895]))))
 (.split [o17x2456, o17x2469, o17x2558, o17x2434, o17x2435, o17x2436, o17x2484, o17x2458,
   o17x2547, o17x2573, o17x2551, o17x2522, o17x3035, o17x2427, o17x2537, o17x3022, o17x3036,
   o17x2390, o17x2499, o17x2502, o17x2908, o17x2733, o17x2478, o17x2442, o17x2408, o17x2556,
   o17x2374, o17x2900, o17x2933] (.split [o17x2544, o17x2479, o17x2345, o17x2419, o17x2438,
   o17x2559, o17x2346, o17x2457, o17x2347, o17x2680, o17x2470, o17x2349, o17x2560, o17x2854,
   o17x2350, o17x2351, o17x2440, o17x2471, o17x2463, o17x2355, o17x2803, o17x3032, o17x2472,
   o17x2473, o17x2366, o17x2505, o17x2368, o17x2941, o17x2540, o17x2376, o17x3037] (.split
   [o17x2485, o17x2543, o17x2487, o17x2486, o17x2488, o17x2447, o17x2344, o17x2414, o17x2536,
   o17x2423, o17x2424, o17x2452] (.leaf [])
 (.leaf [])
 (.leaf [o17x2468])
 (.leaf [o17x2468]))
 (.split [o17x2468, o17x2342, o17x2447, o17x2344, o17x2536, o17x2474, o17x2424] (.leaf [o17x2405,
   o17x2361, o17x2477])
 (.leaf [o17x2361,o17x2477,o17x3038])
 (.leaf [o17x2543,o17x2715])
 (.leaf [o17x2543,o17x2715]))
 (.leaf [o17x2468,o17x2485,o17x2543,o17x2625,o17x2447,o17x2629,o17x2715,o17x2536,o17x2424])
 (.split [o17x2468,o17x2766,o17x2543,o17x2625,o17x2447,o17x2883,o17x2629] (.leaf [o17x2424])
 (.leaf [o17x2424])
 (.leaf [o17x3031])
 (.leaf [])))
 (.split [o17x2468, o17x2544, o17x2625, o17x2419, o17x3030, o17x2559, o17x2457, o17x2347,
   o17x2629, o17x2572, o17x2636, o17x2349, o17x2474, o17x2460, o17x2560, o17x2894, o17x2350,
   o17x2351, o17x2426, o17x2471, o17x2463, o17x2464, o17x3039, o17x2357, o17x2472, o17x2650,
   o17x2473, o17x2366, o17x2367] (.split [o17x2438, o17x2346, o17x2475, o17x2470, o17x2424,
   o17x2466] (.leaf [o17x2361, o17x2392])
 (.leaf [o17x2753,o17x2361,o17x2392])
 (.leaf [o17x2883,o17x2753,o17x2505])
 (.leaf [o17x2753,o17x2392]))
 (.leaf [o17x2341])
 (.split [o17x2766,o17x2883,o17x2475,o17x2753] (.leaf [o17x2543,o17x2438])
 (.leaf [o17x2438])
 (.leaf [o17x2543,o17x2438])
 (.leaf [o17x2543,o17x3040]))
 (.split [o17x2679,o17x2976,o17x2718] (.leaf [o17x2341])
 (.leaf [o17x2341])
 (.leaf [o17x2341])
 (.leaf [o17x2341])))
 (.split [o17x2468, o17x2766, o17x2543, o17x2544, o17x2625, o17x2883, o17x3030, o17x2457,
   o17x2680, o17x2475, o17x2629, o17x2572, o17x2474, o17x2483, o17x2560, o17x2350, o17x3031,
   o17x2477, o17x2472, o17x2473, o17x3041, o17x3042] (.leaf [o17x2479, o17x2438, o17x2349,
   o17x2351, o17x2494, o17x2803])
 (.split [o17x2753,o17x2349,o17x3043,o17x2351] (.leaf [o17x2479,o17x2438])
 (.leaf [o17x2479,o17x2438])
 (.leaf [o17x2479,o17x2438])
 (.leaf [o17x2636,o17x3040]))
 (.leaf [o17x2679,o17x2351])
 (.split [o17x2631,o17x2753,o17x3043,o17x3040] (.leaf [o17x2351])
 (.leaf [o17x2351])
 (.leaf [o17x2909])
 (.leaf [o17x2909])))
 (.split [o17x2468, o17x2766, o17x2543, o17x2625, o17x2883, o17x3030, o17x2457, o17x2629,
   o17x2753, o17x2636, o17x2474, o17x2460, o17x3043, o17x2560, o17x2894, o17x2350, o17x3034,
   o17x2440, o17x3040, o17x2905, o17x2906, o17x2472, o17x2650, o17x2691, o17x2960, o17x2911]
   (.split [o17x2544, o17x2475, o17x2351, o17x2473] (.leaf [o17x3031])
 (.leaf [])
 (.leaf [o17x3031])
 (.leaf [o17x2718]))
 (.split [o17x2679,o17x2718,o17x2351,o17x2426,o17x2909] (.leaf [o17x2544,o17x2475])
 (.leaf [o17x2544,o17x2459])
 (.leaf [o17x2544])
 (.leaf []))
 (.leaf [o17x2544,o17x3031,o17x2477,o17x2909,o17x2473])
 (.split [o17x2679,o17x2418,o17x2680,o17x2426,o17x2909] (.leaf [o17x2544,o17x2477])
 (.leaf [])
 (.leaf [o17x2544,o17x2477])
 (.leaf [o17x2477,o17x2707]))))
 (.split [o17x2468, o17x2435, o17x2883, o17x2534, o17x2535, o17x2935, o17x2470, o17x2881,
   o17x2549, o17x2519, o17x2551, o17x2424, o17x2884, o17x3044, o17x3045, o17x3029, o17x2538,
   o17x2528, o17x3046, o17x2703, o17x3031, o17x3047, o17x3048, o17x3049, o17x2846, o17x2868,
   o17x2760] (.leaf [o17x2512, o17x2543, o17x2479, o17x2345, o17x2484, o17x2419, o17x2841,
   o17x2457, o17x2347, o17x2680, o17x2569, o17x2681, o17x2852, o17x2480, o17x2825, o17x2609,
   o17x2862])
 (.split [o17x2679, o17x2543, o17x2345, o17x2419, o17x2680, o17x2569, o17x2420, o17x2474,
   o17x2571, o17x2609, o17x2477, o17x3032, o17x3050, o17x2895, o17x2452, o17x2407] (.leaf
   [o17x2512])
 (.split [o17x2700,o17x2458,o17x2560,o17x2502] (.leaf [o17x2512])
 (.leaf [o17x2544,o17x2483])
 (.leaf [o17x2483,o17x2638,o17x2825,o17x2889,o17x3051])
 (.leaf [o17x2483,o17x2638,o17x3051]))
 (.split [o17x2810, o17x2600, o17x2638, o17x2825, o17x2941, o17x2393, o17x2848, o17x3051] (.leaf
   [o17x2512])
 (.leaf [o17x2512])
 (.leaf [o17x2512])
 (.leaf [o17x2818,o17x2560,o17x2716]))
 (.split [o17x2700,o17x2976,o17x2458,o17x3052,o17x2483,o17x2638,o17x2716] (.leaf [])
 (.leaf [])
 (.leaf [o17x2629])
 (.leaf [o17x2629])))
 (.split [o17x2765, o17x2345, o17x2484, o17x2841, o17x2569, o17x2681, o17x2810, o17x2886,
   o17x2702, o17x2817, o17x3053, o17x2600, o17x2818, o17x2852, o17x2571, o17x2603, o17x2864,
   o17x2638, o17x3040, o17x2639, o17x2450, o17x3054, o17x2480, o17x2865, o17x2642, o17x2609,
   o17x2862, o17x2827, o17x2670, o17x3055, o17x2908, o17x2691, o17x2452, o17x2848, o17x3056,
   o17x3051] (.leaf [o17x2512, o17x2692, o17x2479])
 (.leaf [o17x2679,o17x2512])
 (.leaf [o17x2624])
 (.leaf [o17x2624]))
 (.split [o17x2679, o17x2765, o17x2345, o17x2680, o17x2681, o17x2629, o17x2810, o17x2702,
   o17x2474, o17x2666, o17x2603, o17x2638, o17x2529, o17x2648, o17x2705, o17x2941, o17x3051]
   (.split [o17x2569, o17x3057, o17x2600, o17x2571, o17x2862, o17x3055] (.leaf [o17x2512])
 (.leaf [o17x2543,o17x2818,o17x2716,o17x2617])
 (.leaf [o17x2512])
 (.leaf [o17x2543,o17x2818,o17x2669,o17x2716]))
 (.split [o17x2543,o17x3057,o17x2560,o17x2669,o17x2716,o17x2617] (.leaf [o17x2700,o17x2458])
 (.leaf [o17x2700,o17x2458])
 (.leaf [o17x2700,o17x2862])
 (.leaf [o17x2700,o17x2458]))
 (.leaf [o17x2624])
 (.split [o17x2543,o17x2560,o17x2667,o17x2669,o17x2716,o17x2617] (.leaf [o17x2600,o17x2950])
 (.leaf [o17x2700,o17x2458])
 (.leaf [o17x2624])
 (.leaf [o17x2624]))))
 (.split [o17x2679, o17x2543, o17x2486, o17x2558, o17x2699, o17x2533, o17x2700, o17x2883,
   o17x2680, o17x2701, o17x2631, o17x2702, o17x2685, o17x2483, o17x2919, o17x2560, o17x3044,
   o17x2754, o17x3032, o17x3050, o17x2472, o17x2648, o17x2733, o17x3058, o17x2705, o17x2895,
   o17x2691, o17x2898, o17x2981, o17x3059, o17x2760, o17x2716, o17x2562, o17x2900, o17x2713,
   o17x3060, o17x2561] (.split [o17x2468, o17x2484, o17x2458, o17x2551, o17x2666, o17x3031,
   o17x2477, o17x2478] (.split [o17x2625, o17x2434, o17x2527, o17x2502, o17x2442] (.leaf
   [o17x2544, o17x2629, o17x2350])
 (.leaf [o17x2544,o17x2629,o17x3052,o17x2350])
 (.leaf [o17x3052,o17x2424,o17x3051])
 (.leaf [o17x2629,o17x3061,o17x3052,o17x2921]))
 (.split [o17x2625, o17x2434, o17x2418, o17x2629, o17x3061, o17x2736, o17x2906, o17x2502,
   o17x2921] (.leaf [o17x2544])
 (.leaf [o17x2544,o17x2909])
 (.leaf [o17x3052])
 (.leaf [o17x2909]))
 (.split [o17x2765, o17x2681, o17x3052, o17x2470, o17x2424, o17x2638, o17x2868] (.leaf [o17x2569,
   o17x2502])
 (.leaf [o17x2629,o17x2413])
 (.leaf [o17x2629,o17x2528])
 (.leaf [o17x2629,o17x2413]))
 (.split [o17x2765,o17x2418,o17x2629,o17x2413,o17x3052,o17x2906,o17x2502,o17x2921] (.leaf [])
 (.leaf [o17x2909])
 (.leaf [])
 (.leaf [])))
 (.split [o17x2468, o17x2625, o17x2627, o17x2418, o17x2484, o17x2629, o17x2413, o17x2458,
   o17x2736, o17x2906, o17x2477, o17x2909, o17x2478, o17x2921] (.split [o17x2502] (.leaf
   [o17x2544])
 (.leaf [o17x2544])
 (.leaf [])
 (.leaf []))
 (.split [o17x2502] (.leaf [o17x2350])
 (.leaf [o17x2350])
 (.leaf [o17x2350])
 (.leaf [o17x2350]))
 (.split [] (.leaf [o17x2502])
 (.leaf [o17x2644])
 (.leaf [o17x2644])
 (.leaf [o17x2644]))
 (.split [o17x2644] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [])))
 (.split [o17x2468, o17x2765, o17x2628, o17x2681, o17x2629, o17x2458, o17x2666, o17x2603,
   o17x2638, o17x3062] (.split [o17x2470, o17x2424, o17x2529, o17x2868] (.leaf [o17x2420])
 (.leaf [o17x3057])
 (.leaf [o17x3057])
 (.leaf [o17x2906]))
 (.split [o17x2625,o17x2644,o17x2906] (.leaf [o17x2413,o17x2424])
 (.leaf [o17x2484,o17x2413])
 (.leaf [o17x2424,o17x2529])
 (.leaf [o17x2413,o17x2675]))
 (.split [o17x2470,o17x2664,o17x2424] (.leaf [o17x2667])
 (.leaf [])
 (.leaf [o17x2630,o17x2667])
 (.leaf [o17x2630,o17x2667]))
 (.split [o17x2470,o17x2664,o17x2675] (.leaf [o17x2906])
 (.leaf [o17x2906,o17x2707])
 (.leaf [o17x2630])
 (.leaf [o17x2630,o17x2906])))
 (.split [o17x2625, o17x2765, o17x2418, o17x2628, o17x2629, o17x2458, o17x2666, o17x2638,
   o17x2644, o17x2906, o17x2478, o17x2709, o17x2974, o17x2687, o17x2944, o17x2653] (.split
   [o17x2468, o17x2413, o17x2707] (.leaf [o17x2484])
 (.leaf [o17x2484])
 (.leaf [])
 (.leaf [o17x2484]))
 (.split [o17x2468,o17x2484,o17x2909] (.leaf [o17x2413])
 (.leaf [o17x2413])
 (.leaf [])
 (.leaf []))
 (.split [o17x2660,o17x2633,o17x3053,o17x2707,o17x2652] (.leaf [o17x2468])
 (.leaf [o17x2711])
 (.leaf [o17x2468,o17x2664,o17x2675])
 (.leaf [o17x2664,o17x2711]))
 (.split [o17x2660,o17x2633,o17x2668,o17x2652,o17x2711] (.leaf [o17x2439])
 (.leaf [o17x2439])
 (.leaf [o17x2674])
 (.leaf [o17x2439])))))
theorem okq17x3f5 : (covered 17 dirs17 (1, 2, 4) (0, 0, -1) (1, 1, 0) q17x3f5 |||
  (sunMask% [
      "4z52/2z1076/401z14/1z76/8z14/5z33/3100000003000800204z76/3z19/ez21/8z60/d00000",
      "00004410000000800008z28/8000004000000008z108/8000021cz408/6000000008z729/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
