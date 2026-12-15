/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Range414Core

/-! # Candidate 27 range 414 rows 02

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The candidate 27 range 414 active part 6 entry in the finite verification table. -/
def candidate27Range414ActivePart6 : List ℕ :=
  [2278, 2282, 2298, 2306, 2310, 2338, 2342, 2366, 2374, 2378, 2390, 2394, 2422, 2430,
    2450, 2454, 2466, 2470, 2478, 2490, 2506, 2514, 2518, 2534, 2542, 2554, 2558, 2562,
    2566, 2570, 2586, 2590, 2610, 2618, 2622, 2634, 2638, 2646, 2658, 2674, 2690, 2702,
    2706, 2730, 2734, 2758, 2766, 2774, 2786, 2798, 2814, 2822, 2834, 2862, 2870, 2874,
    2886, 2898, 2906, 2918, 2922, 2926, 2934, 2942]

theorem candidate27Range414ActivePart6Word :
    normResidueBits candidate27Range414ActivePart6 =
      ((freelyPackedNat%[
          0x101011100101001001101000000100101000100,
          0x1001010100000110000011001000100010010110011010000110001111100101,
          0x0001101000100101100110000101000000110011010000011000000110100011
        ] :
          ℕ) <<<
        2278) :=
  by decide +kernel

theorem candidate27Range414ActivePart6Valid :
    candidate27Range414ActivePart6.all candidate27Range414ActiveTest = true := by
  decide +kernel

/-- The candidate 27 range 414 active part 7 entry in the finite verification table. -/
def candidate27Range414ActivePart7 : List ℕ :=
  [2962, 2982, 2986, 3014, 3030, 3034, 3082, 3094, 3106, 3110, 3122, 3134, 3146, 3150,
    3170, 3178, 3194, 3198, 3214, 3230, 3234, 3238, 3246, 3258, 3262, 3278, 3290, 3314,
    3318, 3346, 3362, 3382, 3386, 3402, 3430, 3434, 3458, 3474, 3486, 3490, 3510, 3514,
    3522, 3526, 3542, 3570, 3598, 3606, 3626, 3654, 3670, 3690, 3698, 3718, 3754, 3766,
    3806, 3822, 3850, 3854, 3878, 3882, 3890, 3898]

theorem candidate27Range414ActivePart7Word :
    normResidueBits candidate27Range414ActivePart7 =
      ((freelyPackedNat%[
          0x1010110000011000000100010000000001001000000,
          0x0010000101000010001000000100001010000001000000100011011000011001,
          0x0001000001100000010001100001000100000011000001001000110010111000,
          0x1000110001010000110010010011001001000000000001100010000001100001
        ] :
          ℕ) <<<
        2962) :=
  by decide +kernel

theorem candidate27Range414ActivePart7Valid :
    candidate27Range414ActivePart7.all candidate27Range414ActiveTest = true := by
  decide +kernel

/-- The candidate 27 range 414 active part 8 entry in the finite verification table. -/
def candidate27Range414ActivePart8 : List ℕ :=
  [3926, 3934, 3962, 3966, 3990, 3994, 4002, 4006, 4018, 4034, 4042, 4046, 4066, 4074,
    4098, 4102, 4158, 4182, 4202, 4218, 4226, 4230, 4242, 4254, 4258, 4270, 4282, 4298,
    4310, 4326, 4346, 4354, 4358, 4382, 4406, 4410, 4426, 4438, 4466, 4494, 4502, 4510,
    4522, 4530, 4546, 4550, 4566, 4578, 4582, 4622, 4634, 4638, 4662, 4674, 4678, 4710,
    4718, 4746, 4750, 4774, 4802, 4818, 4838, 4842]

theorem candidate27Range414ActivePart8Word :
    normResidueBits candidate27Range414ActivePart8 =
      ((freelyPackedNat%[
          0x11000010001000000100000110000001010000,
          0x0001100100000110010000000001100100011000101001010100000010000001,
          0x0010001100000100000110100001000100100010010011001001101000100001,
          0x0000010000000000000110000010100001101000100110110000011000000101
        ] :
          ℕ) <<<
        3926) :=
  by decide +kernel

theorem candidate27Range414ActivePart8Valid :
    candidate27Range414ActivePart8.all candidate27Range414ActiveTest = true := by
  decide +kernel

end Freely290
