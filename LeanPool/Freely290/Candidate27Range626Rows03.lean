/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Range626Core

/-! # Candidate 27 range 626 rows 03

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The candidate 27 range 626 active part 9 entry in the finite verification table. -/
def candidate27Range626ActivePart9 : List ℕ :=
  [3514, 3518, 3522, 3526, 3530, 3534, 3542, 3546, 3550, 3558, 3570, 3590, 3598, 3606,
    3610, 3618, 3622, 3626, 3654, 3658, 3682, 3690, 3702, 3710, 3734, 3738, 3754, 3766,
    3782, 3786, 3794, 3810, 3822, 3826, 3846, 3850, 3854, 3858, 3862, 3866, 3878, 3906,
    3910, 3934, 3950, 3962, 3970, 3978, 3998, 4006, 4018, 4022, 4030, 4042, 4046, 4062,
    4074, 4102, 4110, 4126, 4130, 4154, 4182, 4186]

theorem candidate27Range626ActivePart9Word :
    normResidueBits candidate27Range626ActivePart9 =
      ((freelyPackedNat%[
          0x11000000100000110001010000001001000110010,
          0x1100101000010101001000100000110000001001111110000110010001011000,
          0x1001000110000010100101000001100000011101101010000100101110111111
        ] :
          ℕ) <<<
        3514) :=
  by decide +kernel

theorem candidate27Range626ActivePart9Valid :
    candidate27Range626ActivePart9.all candidate27Range626ActiveTest = true := by
  decide +kernel

/-- The candidate 27 range 626 active part 10 entry in the finite verification table. -/
def candidate27Range626ActivePart10 : List ℕ :=
  [4190, 4214, 4242, 4250, 4266, 4270, 4278, 4294, 4306, 4326, 4342, 4346, 4354, 4358,
    4370, 4390, 4394, 4398, 4402, 4410, 4414, 4430, 4438, 4458, 4474, 4478, 4494, 4510,
    4514, 4526, 4542, 4550, 4570, 4578, 4598, 4634, 4650, 4666, 4674, 4678, 4686, 4690,
    4694, 4706, 4714, 4734, 4738, 4774, 4786, 4802, 4830, 4838, 4846, 4854, 4858, 4882,
    4886, 4890, 4898, 4902, 4914, 4942, 4950, 4954]

theorem candidate27Range626ActivePart10Word :
    normResidueBits candidate27Range626ActivePart10 =
      ((freelyPackedNat%[
          0x1101000000100110111000001101010100000010001001000000001100001010,
          0x0111011010001000100000000100001010000101000100110001000110001000,
          0x0101000110111100001001101100010000100100010110001010000001000001
        ] :
          ℕ) <<<
        4190) :=
  by decide +kernel

theorem candidate27Range626ActivePart10Valid :
    candidate27Range626ActivePart10.all candidate27Range626ActiveTest = true := by
  decide +kernel

/-- The candidate 27 range 626 active part 11 entry in the finite verification table. -/
def candidate27Range626ActivePart11 : List ℕ :=
  [4998, 5002, 5022, 5026, 5034, 5054, 5082, 5110, 5114, 5118, 5134, 5138, 5146, 5166,
    5170, 5174, 5182, 5190, 5194, 5222, 5226, 5246, 5250, 5258, 5262, 5270, 5278, 5282,
    5298, 5306, 5330, 5342, 5358, 5362, 5382, 5390, 5394, 5410, 5418, 5442, 5482, 5490,
    5494, 5502, 5518, 5534, 5538, 5546, 5574, 5586, 5642, 5654, 5658, 5666, 5670, 5674,
    5698, 5714, 5726, 5742, 5750, 5754, 5766, 5782]

theorem candidate27Range626ActivePart11Word :
    normResidueBits candidate27Range626ActivePart11 =
      ((freelyPackedNat%[
          0x10001,
          0x0011010001001000100000111011001000000000000010010000001011000100,
          0x0101101000000000100000101000110100001100010010000010100011010110,
          0x1100001100000011010111000010110001110000001000000100001011000011
        ] :
          ℕ) <<<
        4998) :=
  by decide +kernel

theorem candidate27Range626ActivePart11Valid :
    candidate27Range626ActivePart11.all candidate27Range626ActiveTest = true := by
  decide +kernel

end Freely290
