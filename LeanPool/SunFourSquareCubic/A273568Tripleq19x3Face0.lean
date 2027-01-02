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


/-- Subdivision tree `q19x3f0` for the tripleq19x3face0 case. -/
noncomputable def q19x3f0Part0000 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0001 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0002 : Tree := (.leaf [o19x2627,o19x2628])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0003 : Tree := (.leaf [o19x2628,o19x2629,o19x2630])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0004 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0005 : Tree := (.split [o19x2621, o19x2622,
   o19x2623, o19x2624, o19x2625, o19x2626] q19x3f0Part0001 q19x3f0Part0002 q19x3f0Part0003
    q19x3f0Part0004)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0006 : Tree := (.leaf [o19x2621, o19x2622])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0007 : Tree := (.leaf
    [o19x2621,o19x2642,o19x2643,o19x2644,o19x2645])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0008 : Tree := (.leaf [o19x2642,o19x2646,o19x2647,o19x2643])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0009 : Tree := (.leaf
    [o19x2621,o19x2648,o19x2642,o19x2643,o19x2644])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0010 : Tree := (.split [o19x2627, o19x2631, o19x2623,
    o19x2632, o19x2628, o19x2633, o19x2634, o19x2635,
   o19x2629, o19x2636, o19x2637, o19x2638, o19x2639, o19x2640, o19x2641, o19x2626] q19x3f0Part0006
    q19x3f0Part0007 q19x3f0Part0008 q19x3f0Part0009)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0011 : Tree := (.leaf [o19x2653,
   o19x2624, o19x2654, o19x2630])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0012 : Tree := (.leaf
    [o19x2647,o19x2636,o19x2637,o19x2641,o19x2630])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0013 : Tree := (.leaf
    [o19x2653,o19x2655,o19x2636,o19x2630,o19x2656])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0014 : Tree := (.leaf [o19x2621])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0015 : Tree := (.split [o19x2648, o19x2623, o19x2649,
    o19x2628, o19x2633, o19x2634, o19x2629, o19x2625,
   o19x2650, o19x2651, o19x2638, o19x2639, o19x2640, o19x2652, o19x2626] q19x3f0Part0011
    q19x3f0Part0012 q19x3f0Part0013 q19x3f0Part0014)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0016 : Tree := (.leaf [o19x2623,
   o19x2658, o19x2659])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0017 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0018 : Tree := (.leaf [o19x2623,o19x2624])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0019 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0020 : Tree := (.split [o19x2621, o19x2622, o19x2627,
    o19x2631, o19x2632, o19x2657, o19x2626] q19x3f0Part0016 q19x3f0Part0017 q19x3f0Part0018
    q19x3f0Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0021 : Tree := (.split [o19x2601, o19x2602, o19x2603,
    o19x2604, o19x2605,
   o19x2606, o19x2607, o19x2608, o19x2609, o19x2610, o19x2611, o19x2612, o19x2613, o19x2614,
   o19x2615, o19x2616, o19x2617, o19x2618, o19x2619, o19x2620] q19x3f0Part0005 q19x3f0Part0010
    q19x3f0Part0015 q19x3f0Part0020)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0022 : Tree := (.leaf [o19x2606, o19x2613, o19x2639])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0023 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0024 : Tree := (.leaf [o19x2613,o19x2639])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0025 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0026 : Tree := (.split [o19x2601, o19x2623, o19x2602,
    o19x2604, o19x2646, o19x2607, o19x2611, o19x2678, o19x2620] q19x3f0Part0022 q19x3f0Part0023
    q19x3f0Part0024 q19x3f0Part0025)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0027 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0028 : Tree := (.leaf [o19x2655, o19x2682,
   o19x2683])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0029 : Tree := (.leaf [o19x2655,o19x2682,o19x2683])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0030 : Tree := (.leaf [o19x2655,o19x2682,o19x2683])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0031 : Tree := (.leaf [o19x2646,o19x2682,o19x2683])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0032 : Tree := (.split [o19x2679, o19x2680, o19x2623,
    o19x2602, o19x2604, o19x2681] q19x3f0Part0028 q19x3f0Part0029 q19x3f0Part0030
    q19x3f0Part0031)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0033 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0034 : Tree := (.split [o19x2660, o19x2631, o19x2642,
    o19x2661, o19x2662, o19x2663, o19x2664, o19x2605,
   o19x2632, o19x2608, o19x2665, o19x2666, o19x2647, o19x2667, o19x2635, o19x2668, o19x2616,
   o19x2636, o19x2669, o19x2670, o19x2638, o19x2671, o19x2641, o19x2672, o19x2644, o19x2617,
   o19x2619, o19x2673, o19x2674, o19x2645, o19x2675, o19x2676, o19x2677, o19x2626] q19x3f0Part0026
    q19x3f0Part0027 q19x3f0Part0032 q19x3f0Part0033)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0035 : Tree := (.leaf [o19x2653, o19x2686, o19x2614,
    o19x2687])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0036 : Tree := (.leaf
    [o19x2642,o19x2637,o19x2641,o19x2687,o19x2688,o19x2619,o19x2645])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0037 : Tree := (.leaf [o19x2653,o19x2686,o19x2614,o19x2687])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0038 : Tree := (.leaf
    [o19x2611,o19x2614,o19x2637,o19x2641,o19x2619])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0039 : Tree := (.split [o19x2661,
   o19x2655, o19x2613, o19x2615, o19x2625, o19x2616, o19x2650, o19x2651, o19x2618, o19x2630,
   o19x2656] q19x3f0Part0035 q19x3f0Part0036 q19x3f0Part0037 q19x3f0Part0038)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0040 : Tree := (.leaf [o19x2613,
   o19x2656])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0041 : Tree := (.leaf
    [o19x2679,o19x2680,o19x2681,o19x2669,o19x2644,o19x2656])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0042 : Tree := (.leaf
    [o19x2680,o19x2651,o19x2689,o19x2656,o19x2676])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0043 : Tree := (.leaf
    [o19x2632,o19x2613,o19x2669,o19x2644,o19x2676,o19x2677])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0044 : Tree := (.split [o19x2660, o19x2631, o19x2642,
    o19x2661, o19x2655, o19x2682, o19x2635, o19x2616,
   o19x2637, o19x2641, o19x2683, o19x2617, o19x2630, o19x2619, o19x2645] q19x3f0Part0040
    q19x3f0Part0041 q19x3f0Part0042 q19x3f0Part0043)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0045 : Tree := (.leaf [o19x2691, o19x2650, o19x2618])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0046 : Tree := (.leaf
    [o19x2660,o19x2680,o19x2642,o19x2637,o19x2692])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0047 : Tree := (.leaf [o19x2691,o19x2660,o19x2693,o19x2694])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0048 : Tree := (.leaf
    [o19x2660,o19x2642,o19x2616,o19x2637,o19x2641])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0049 : Tree := (.split [o19x2661, o19x2655, o19x2682,
    o19x2613, o19x2651, o19x2687, o19x2688, o19x2690,
   o19x2630, o19x2656, o19x2645] q19x3f0Part0045 q19x3f0Part0046 q19x3f0Part0047
    q19x3f0Part0048)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0050 : Tree := (.leaf [o19x2611, o19x2614, o19x2630,
    o19x2677])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0051 : Tree := (.leaf
    [o19x2660,o19x2632,o19x2611,o19x2635,o19x2669,o19x2683,o19x2644,o19x2676,o19x2677])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0052 : Tree := (.leaf [o19x2660,o19x2655,o19x2630])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0053 : Tree := (.leaf
    [o19x2660,o19x2627,o19x2646,o19x2632,o19x2606,o19x2611,o19x2635,o19x2669,o19x2644])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0054 : Tree := (.split [o19x2631, o19x2642, o19x2661,
    o19x2613, o19x2695, o19x2615, o19x2616, o19x2637,
   o19x2641, o19x2617, o19x2619, o19x2645] q19x3f0Part0050 q19x3f0Part0051 q19x3f0Part0052
    q19x3f0Part0053)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0055 : Tree := (.split [o19x2601, o19x2623, o19x2602,
    o19x2603, o19x2604, o19x2649, o19x2605, o19x2628,
   o19x2607, o19x2608, o19x2633, o19x2647, o19x2634, o19x2678, o19x2684, o19x2643, o19x2636,
   o19x2638, o19x2639, o19x2640, o19x2672, o19x2620, o19x2685, o19x2626] q19x3f0Part0039
    q19x3f0Part0044 q19x3f0Part0049 q19x3f0Part0054)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0056 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0057 : Tree := (.split [o19x2563, o19x2564, o19x2565,
    o19x2566, o19x2567, o19x2568, o19x2569, o19x2570,
   o19x2571, o19x2572, o19x2573, o19x2574, o19x2575, o19x2576, o19x2577, o19x2578, o19x2579,
   o19x2580, o19x2581, o19x2582, o19x2583, o19x2584, o19x2585, o19x2586, o19x2587, o19x2588,
   o19x2589, o19x2590, o19x2591, o19x2592, o19x2593, o19x2594, o19x2595, o19x2596, o19x2597,
   o19x2598, o19x2599, o19x2600] q19x3f0Part0021 q19x3f0Part0034 q19x3f0Part0055
    q19x3f0Part0056)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0058 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0059 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0060 : Tree := (.leaf [o19x2737])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0061 : Tree := (.leaf [o19x2693])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0062 : Tree := (.leaf [o19x2693])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0063 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0064 : Tree := (.split [o19x2729, o19x2730, o19x2604,
    o19x2731, o19x2569, o19x2732, o19x2733, o19x2734,
   o19x2735, o19x2736] q19x3f0Part0060 q19x3f0Part0061 q19x3f0Part0062 q19x3f0Part0063)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0065 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0066 : Tree := (.split [o19x2711, o19x2691, o19x2648,
   o19x2712, o19x2661, o19x2568, o19x2713, o19x2714, o19x2624, o19x2715, o19x2716, o19x2658,
   o19x2717, o19x2718, o19x2666, o19x2719, o19x2720, o19x2721, o19x2722, o19x2667, o19x2723,
   o19x2724, o19x2725, o19x2726, o19x2727, o19x2728] q19x3f0Part0058 q19x3f0Part0059
    q19x3f0Part0064 q19x3f0Part0065)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0067 : Tree := (.leaf [o19x2712, o19x2624, o19x2749,
    o19x2717])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0068 : Tree := (.leaf [o19x2749,o19x2587])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0069 : Tree := (.leaf [o19x2693,o19x2712,o19x2749,o19x2658])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0070 : Tree := (.leaf [o19x2712,o19x2624,o19x2587])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0071 : Tree := (.split [o19x2601, o19x2747, o19x2648,
    o19x2730, o19x2568, o19x2715, o19x2716, o19x2722, o19x2748] q19x3f0Part0067 q19x3f0Part0068
    q19x3f0Part0069 q19x3f0Part0070)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0072 : Tree := (.leaf [o19x2693, o19x2694, o19x2730,
    o19x2749])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0073 : Tree := (.leaf [o19x2693,o19x2694,o19x2730,o19x2684])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0074 : Tree := (.leaf [o19x2693,o19x2694,o19x2730])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0075 : Tree := (.leaf [o19x2684])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0076 : Tree := (.split [o19x2601, o19x2747, o19x2750,
    o19x2568, o19x2572, o19x2686, o19x2682, o19x2613,
   o19x2643, o19x2640, o19x2587] q19x3f0Part0072 q19x3f0Part0073 q19x3f0Part0074
    q19x3f0Part0075)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0077 : Tree := (.leaf [o19x2712, o19x2568])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0078 : Tree := (.leaf [o19x2750,o19x2568,o19x2643])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0079 : Tree := (.leaf [o19x2750,o19x2643,o19x2753])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0080 : Tree := (.leaf [o19x2747,o19x2750,o19x2568,o19x2643])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0081 : Tree := (.split [o19x2693, o19x2694, o19x2730,
    o19x2571, o19x2749, o19x2716, o19x2718, o19x2733,
   o19x2682, o19x2751, o19x2752, o19x2728] q19x3f0Part0077 q19x3f0Part0078 q19x3f0Part0079
    q19x3f0Part0080)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0082 : Tree := (.leaf [o19x2648, o19x2715, o19x2716,
    o19x2722, o19x2748])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0083 : Tree := (.leaf [o19x2686,o19x2643,o19x2640])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0084 : Tree := (.leaf
    [o19x2730,o19x2715,o19x2749,o19x2716,o19x2686,o19x2722,o19x2640])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0085 : Tree := (.leaf [o19x2648,o19x2686,o19x2640])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0086 : Tree := (.split [o19x2601, o19x2747, o19x2750,
    o19x2568, o19x2572, o19x2613, o19x2684, o19x2587] q19x3f0Part0082 q19x3f0Part0083
    q19x3f0Part0084 q19x3f0Part0085)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0087 : Tree := (.split [o19x2691, o19x2738, o19x2739,
    o19x2565, o19x2566, o19x2740, o19x2661, o19x2604,
   o19x2569, o19x2605, o19x2608, o19x2647, o19x2574, o19x2741, o19x2734, o19x2742, o19x2743,
   o19x2744, o19x2586, o19x2638, o19x2735, o19x2687, o19x2692, o19x2745, o19x2746] q19x3f0Part0071
    q19x3f0Part0076 q19x3f0Part0081 q19x3f0Part0086)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0088 : Tree := (.leaf [o19x2711,
   o19x2741])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0089 : Tree := (.leaf [o19x2741])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0090 : Tree := (.leaf [o19x2762,o19x2741])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0091 : Tree := (.leaf [o19x2711,o19x2568,o19x2741])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0092 : Tree := (.split [o19x2648,
   o19x2731, o19x2714, o19x2732, o19x2749, o19x2717, o19x2761, o19x2727] q19x3f0Part0088
    q19x3f0Part0089 q19x3f0Part0090 q19x3f0Part0091)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0094 : Tree := (.leaf [o19x2571,o19x2763,o19x2744])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0095 : Tree := (.leaf [o19x2764,o19x2765])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0096 : Tree := (.leaf [o19x2744])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0097 : Tree := (.split
    [o19x2694,o19x2566,o19x2740,o19x2749,o19x2608,o19x2741] q19x3f0Part0093 q19x3f0Part0094
    q19x3f0Part0095 q19x3f0Part0096)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0098 : Tree := (.leaf [o19x2762, o19x2761,
   o19x2727])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0099 : Tree := (.leaf [o19x2694,o19x2762])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0100 : Tree := (.leaf [o19x2694,o19x2762])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0102 : Tree := (.split [o19x2648, o19x2566, o19x2764,
    o19x2714, o19x2717, o19x2741] q19x3f0Part0098 q19x3f0Part0099 q19x3f0Part0100
    q19x3f0Part0101)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0103 : Tree := (.leaf [o19x2571,
   o19x2761, o19x2727])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0104 : Tree := (.leaf [o19x2571,o19x2744])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0106 : Tree := (.leaf [o19x2601,o19x2747])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0107 : Tree := (.split [o19x2648, o19x2566, o19x2740,
    o19x2568, o19x2749, o19x2717, o19x2741] q19x3f0Part0103 q19x3f0Part0104 q19x3f0Part0105
    q19x3f0Part0106)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0108 : Tree := (.split [o19x2691, o19x2693, o19x2738,
    o19x2739, o19x2565, o19x2730, o19x2712, o19x2661,
   o19x2604, o19x2569, o19x2754, o19x2716, o19x2658, o19x2755, o19x2718, o19x2719, o19x2720,
   o19x2733, o19x2756, o19x2757, o19x2721, o19x2722, o19x2734, o19x2742, o19x2723, o19x2725,
   o19x2758, o19x2735, o19x2759, o19x2692, o19x2745, o19x2752, o19x2760] q19x3f0Part0092
    q19x3f0Part0097 q19x3f0Part0102 q19x3f0Part0107)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0109 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0110 : Tree := (.leaf [o19x2691, o19x2712, o19x2654,
    o19x2715, o19x2716, o19x2722, o19x2748])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0111 : Tree := (.leaf [o19x2655,o19x2640])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0112 : Tree := (.leaf
    [o19x2691,o19x2715,o19x2716,o19x2722,o19x2748])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0113 : Tree := (.leaf [o19x2654,o19x2715,o19x2748,o19x2619])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0114 : Tree := (.split [o19x2563, o19x2566, o19x2661,
    o19x2629, o19x2638, o19x2656, o19x2599, o19x2600] q19x3f0Part0110 q19x3f0Part0111
    q19x3f0Part0112 q19x3f0Part0113)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0115 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0117 : Tree := (.leaf [o19x2730,o19x2658])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0118 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0119 : Tree := (.split [o19x2691, o19x2566, o19x2712,
    o19x2661, o19x2715, o19x2716, o19x2717, o19x2720,
   o19x2733, o19x2722, o19x2748] q19x3f0Part0115 q19x3f0Part0116 q19x3f0Part0117
    q19x3f0Part0118)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0120 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0121 : Tree := (.split [o19x2601, o19x2747, o19x2739,
    o19x2648, o19x2565, o19x2567, o19x2604, o19x2568,
   o19x2569, o19x2624, o19x2605, o19x2766, o19x2608, o19x2613, o19x2614, o19x2650, o19x2586,
   o19x2767, o19x2587, o19x2768, o19x2769, o19x2745, o19x2770] q19x3f0Part0109 q19x3f0Part0114
    q19x3f0Part0119 q19x3f0Part0120)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0122 : Tree := (.split [o19x2653, o19x2696, o19x2697,
    o19x2623, o19x2602, o19x2603, o19x2698, o19x2649,
   o19x2570, o19x2699, o19x2607, o19x2610, o19x2634, o19x2700, o19x2583, o19x2625, o19x2701,
   o19x2651, o19x2639, o19x2702, o19x2703, o19x2652, o19x2704, o19x2705, o19x2630, o19x2706,
   o19x2620, o19x2707, o19x2708, o19x2709, o19x2710] q19x3f0Part0066 q19x3f0Part0087
    q19x3f0Part0108 q19x3f0Part0121)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0123 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0124 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0125 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0126 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0127 : Tree := (.split [o19x2621, o19x2563, o19x2713,
    o19x2771, o19x2772, o19x2773, o19x2774, o19x2606,
   o19x2775, o19x2776, o19x2720, o19x2611, o19x2574, o19x2777, o19x2634, o19x2657, o19x2778,
   o19x2579, o19x2742, o19x2583, o19x2779, o19x2590, o19x2619, o19x2780, o19x2781, o19x2620,
   o19x2782, o19x2596, o19x2783, o19x2784, o19x2785, o19x2675, o19x2626, o19x2786, o19x2787]
    q19x3f0Part0123 q19x3f0Part0124 q19x3f0Part0125 q19x3f0Part0126)
/-- Generated certificate helper. -/
noncomputable def q19x3f0Part0128 : Tree := (.split [] q19x3f0Part0000 q19x3f0Part0057
    q19x3f0Part0122 q19x3f0Part0127)

/-- Generated certificate tree. -/
noncomputable def q19x3f0 : Tree := q19x3f0Part0128
theorem okq19x3f0 : (covered 19 dirs19 (1, 2, 4) (1, 0, 0) (0, 1, 1) q19x3f0 |||
  (sunMask% [
      "804z110/74z15/1a0a041z23/11z17/8z202/4z49/80400000002z32/8z61/9z20/30002z91/8z",
      "12/2z59/c8z19/4808z70/98z19/1818004z19/22z20/2z262/22z20/202z23/88z20/8z119/22",
      "z20/2z60/1z46/5cz32/3800304z41/e000c1z330/1z72/11z16/7800304z155/200000081z20/",
      "1z64/bz30/18004z11/4c8z19/8900000064000121z304/1z27/4z103/40cz17/18z14/1z94/8z",
      "63/1z25/e000c1z35/4z273/4z28/5002z13/4008000001z53/1201z180/4z16/4z74/12642640",
      "0000180000484z27/409009z281/1z16/1z170/408008z17/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
