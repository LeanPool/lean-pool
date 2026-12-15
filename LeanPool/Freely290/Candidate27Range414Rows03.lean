/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Range414Core

/-! # Candidate 27 range 414 rows 03

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The candidate 27 range 414 active part 9 entry in the finite verification table. -/
def candidate27Range414ActivePart9 : List ℕ :=
  [4846, 4858, 4866, 4874, 4886, 4906, 4910, 4914, 4962, 4970, 5002, 5026, 5034, 5070,
    5082, 5090, 5094, 5110, 5118, 5122, 5138, 5150, 5166, 5170, 5194, 5214, 5218, 5222,
    5278, 5306, 5314, 5330, 5362, 5366, 5378, 5390, 5402, 5418, 5430, 5446, 5490, 5494,
    5502, 5506, 5522, 5526, 5530, 5554, 5558, 5574, 5586, 5590, 5610, 5614, 5618, 5642,
    5658, 5698, 5726, 5754, 5770, 5782, 5806, 5810]

theorem candidate27Range414ActivePart9Word :
    normResidueBits candidate27Range414ActivePart9 =
      ((freelyPackedNat%[
          0x11000001001000100000010000001000000000100010000011,
          0x1000011001000110000011100011011000000000010001001000100100100110,
          0x0000001000101000000100000000000001110000100000110001001000110100,
          0x0110100100000000101000001000000010100000000000111000010010101001
        ] :
          ℕ) <<<
        4846) :=
  by decide +kernel

theorem candidate27Range414ActivePart9Valid :
    candidate27Range414ActivePart9.all candidate27Range414ActiveTest = true := by
  decide +kernel

/-- The candidate 27 range 414 active part 10 entry in the finite verification table. -/
def candidate27Range414ActivePart10 : List ℕ :=
  [5822, 5838, 5842, 5894, 5922, 5950, 5986, 6002, 6006, 6034, 6062, 6070, 6090, 6110,
    6118, 6122, 6146, 6150, 6174, 6214, 6230, 6258, 6278, 6314, 6322, 6358, 6370, 6394,
    6454, 6462, 6478, 6486, 6506, 6526, 6538, 6566, 6594, 6622, 6642, 6650, 6678, 6694,
    6706, 6762, 6770, 6790, 6798, 6806, 6826, 6830, 6846, 6874, 6902, 6930, 6958, 6970,
    7014, 7034, 7042, 7070, 7098, 7114, 7126, 7134]

theorem candidate27Range414ActivePart10Word :
    normResidueBits candidate27Range414ActivePart10 =
      ((freelyPackedNat%[
          0x101001000,
          0x1000000100000010100001000000000010010000001000000100000010000001,
          0x0001100001010100001010000000000000100100010000001010000100000010,
          0x0000010000001001000010000101000101000000000000001000001001000000,
          0x0010100000000100001000000100010000000001000001100000110100001000,
          0x0101000000100000011000100000000100000010000001000000000000110001
        ] :
          ℕ) <<<
        5822) :=
  by decide +kernel

theorem candidate27Range414ActivePart10Valid :
    candidate27Range414ActivePart10.all candidate27Range414ActiveTest = true := by
  decide +kernel

/-- The candidate 27 range 414 active part 11 entry in the finite verification table. -/
def candidate27Range414ActivePart11 : List ℕ :=
  [7162, 7226, 7238, 7262, 7266, 7298, 7322, 7354, 7378, 7386, 7406, 7462, 7490, 7494,
    7518, 7538, 7574, 7610, 7618, 7626, 7630, 7686, 7698, 7714, 7742, 7770, 7790, 7798,
    7802, 7826, 7854, 7882, 7910, 7938, 7954, 7966, 7990, 7994, 8022, 8078, 8082, 8106,
    8118, 8190, 8218, 8246, 8282, 8330, 8358, 8374, 8386, 8414, 8442, 8446, 8454, 8470,
    8498, 8514, 8526, 8554, 8558, 8610, 8622, 8638]

theorem candidate27Range414ActivePart11Word :
    normResidueBits candidate27Range414ActivePart11 =
      ((freelyPackedNat%[
          0x10001001000000000000110000001001000100000010001011,
          0x0000001000000100100010000001000000000001000000001000000100000010,
          0x0000000000000000100100000110000000000000100000011000001001000100,
          0x0000100000010000001000000100000110100001000000100000010001001000,
          0x0000000000110101000000001000000001000010000011000000100000000000,
          0x0010000101000001000000010000010000000110000010010000000000000001
        ] :
          ℕ) <<<
        7162) :=
  by decide +kernel

theorem candidate27Range414ActivePart11Valid :
    candidate27Range414ActivePart11.all candidate27Range414ActiveTest = true := by
  decide +kernel

end Freely290
