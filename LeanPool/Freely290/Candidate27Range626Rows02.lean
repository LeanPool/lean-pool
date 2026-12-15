/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Range626Core

/-! # Candidate 27 range 626 rows 02

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The candidate 27 range 626 active part 6 entry in the finite verification table. -/
def candidate27Range626ActivePart6 : List ℕ :=
  [1726, 1746, 1750, 1754, 1766, 1778, 1786, 1798, 1802, 1806, 1810, 1814, 1834, 1842,
    1846, 1858, 1862, 1870, 1874, 1878, 1882, 1886, 1890, 1894, 1902, 1914, 1918, 1922,
    1938, 1942, 1946, 1966, 1974, 1998, 2002, 2030, 2038, 2046, 2050, 2054, 2058, 2062,
    2086, 2090, 2094, 2102, 2106, 2114, 2118, 2126, 2130, 2134, 2142, 2166, 2170, 2182,
    2194, 2198, 2210, 2214, 2218, 2226, 2234, 2246]

theorem candidate27Range626ActivePart6Word :
    normResidueBits candidate27Range626ActivePart6 =
      ((freelyPackedNat%[
          0x100,
          0x1010111001100100110000010111011011011100000111110101000000110000,
          0x0101000011100011100101111111011001101000011111001010010011100001
        ] :
          ℕ) <<<
        1726) :=
  by decide +kernel

theorem candidate27Range626ActivePart6Valid :
    candidate27Range626ActivePart6.all candidate27Range626ActiveTest = true := by
  decide +kernel

/-- The candidate 27 range 626 active part 7 entry in the finite verification table. -/
def candidate27Range626ActivePart7 : List ℕ :=
  [2250, 2254, 2282, 2294, 2298, 2306, 2310, 2318, 2338, 2366, 2374, 2378, 2382, 2386,
    2390, 2394, 2402, 2410, 2418, 2422, 2430, 2434, 2438, 2442, 2450, 2458, 2466, 2478,
    2494, 2498, 2502, 2506, 2530, 2534, 2538, 2542, 2562, 2578, 2586, 2590, 2606, 2614,
    2618, 2622, 2634, 2646, 2654, 2666, 2670, 2674, 2678, 2694, 2702, 2706, 2714, 2730,
    2738, 2746, 2750, 2758, 2786, 2790, 2802, 2810]

theorem candidate27Range626ActivePart7Word :
    normResidueBits candidate27Range626ActivePart7 =
      ((freelyPackedNat%[
          0x1010011000000,
          0x1011010100010110100011110010100100111010001101000100001111000001,
          0x1110001001010101111011010101111110100000010000101101100100000011
        ] :
          ℕ) <<<
        2250) :=
  by decide +kernel

theorem candidate27Range626ActivePart7Valid :
    candidate27Range626ActivePart7.all candidate27Range626ActiveTest = true := by
  decide +kernel

/-- The candidate 27 range 626 active part 8 entry in the finite verification table. -/
def candidate27Range626ActivePart8 : List ℕ :=
  [2814, 2822, 2842, 2850, 2862, 2870, 2882, 2886, 2890, 2894, 2898, 2914, 2926, 2954,
    2982, 2994, 3010, 3026, 3034, 3038, 3050, 3054, 3066, 3078, 3086, 3094, 3122, 3134,
    3146, 3150, 3154, 3162, 3178, 3198, 3202, 3206, 3234, 3242, 3250, 3254, 3262, 3282,
    3286, 3290, 3314, 3318, 3322, 3346, 3358, 3362, 3366, 3370, 3374, 3398, 3402, 3410,
    3430, 3454, 3458, 3482, 3486, 3490, 3498, 3502]

theorem candidate27Range626ActivePart8Word :
    normResidueBits candidate27Range626ActivePart8 =
      ((freelyPackedNat%[
          0x110111000001100000100001011000001111100100000,
          0x1110000011100001011010100000011100001000101110010010000001010100,
          0x1001100110100010001001000000100000010010001111100101001010000101
        ] :
          ℕ) <<<
        2814) :=
  by decide +kernel

theorem candidate27Range626ActivePart8Valid :
    candidate27Range626ActivePart8.all candidate27Range626ActiveTest = true := by
  decide +kernel

end Freely290
