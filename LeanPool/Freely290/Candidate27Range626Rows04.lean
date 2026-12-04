/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Range626Core

/-! # Candidate 27 range 626 rows 04

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The candidate 27 range 626 active part 12 entry in the finite verification table. -/
def candidate27Range626ActivePart12 : List ℕ :=
  [5790, 5810, 5822, 5826, 5838, 5878, 5890, 5922, 5950, 5970, 5978, 5986, 6002, 6006,
    6014, 6034, 6050, 6062, 6090, 6094, 6122, 6138, 6146, 6150, 6174, 6194, 6206, 6210,
    6230, 6234, 6258, 6262, 6286, 6314, 6322, 6342, 6350, 6358, 6370, 6374, 6386, 6398,
    6426, 6442, 6478, 6494, 6510, 6538, 6566, 6622, 6634, 6642, 6678, 6686, 6694, 6710,
    6734, 6758, 6790, 6806, 6818, 6846, 6850, 6874]

theorem candidate27Range626ActivePart12Word :
    normResidueBits candidate27Range626ActivePart12 =
      ((freelyPackedNat%[
          0x1000001100000010,
          0x0100010000000100000100000100010101000000001010010000000000000100,
          0x0000100000010001000100000000100010000001001001100101010000101000,
          0x0001000001100000110000110010000100000110100010000001100000010010,
          0x0010000101100010101000010000001000000010010000000001001100100001
        ] :
          ℕ) <<<
        5790) :=
  by decide +kernel

theorem candidate27Range626ActivePart12Valid :
    candidate27Range626ActivePart12.all candidate27Range626ActiveTest = true := by
  decide +kernel

/-- The candidate 27 range 626 active part 13 entry in the finite verification table. -/
def candidate27Range626ActivePart13 : List ℕ :=
  [6882, 6886, 6898, 6930, 6958, 6970, 6986, 7002, 7006, 7014, 7018, 7030, 7042, 7062,
    7082, 7130, 7134, 7138, 7154, 7182, 7198, 7202, 7210, 7214, 7218, 7238, 7254, 7270,
    7294, 7298, 7322, 7378, 7390, 7406, 7434, 7462, 7466, 7470, 7490, 7502, 7546, 7574,
    7586, 7626, 7658, 7686, 7714, 7742, 7750, 7782, 7790, 7798, 7826, 7834, 7842, 7870,
    7874, 7882, 7886, 7910, 7934, 7938, 7950, 7954]

theorem candidate27Range626ActivePart13Word :
    normResidueBits candidate27Range626ActivePart13 =
      ((freelyPackedNat%[
          0x1100110000010,
          0x0000110110000001010100000010101000000010100000010000001000000100,
          0x0000010000000001001000000100000000001001000011100000010000001000,
          0x1001000000000000010000011000001000100010000111011000100000010001,
          0x1100000000000100001000010010011011000100010010000001000000010011
        ] :
          ℕ) <<<
        6882) :=
  by decide +kernel

theorem candidate27Range626ActivePart13Valid :
    candidate27Range626ActivePart13.all candidate27Range626ActiveTest = true := by
  decide +kernel

/-- The candidate 27 range 626 active part 14 entry in the finite verification table. -/
def candidate27Range626ActivePart14 : List ℕ :=
  [7994, 7998, 8022, 8078, 8106, 8118, 8122, 8134, 8182, 8202, 8246, 8274, 8282, 8302,
    8318, 8330, 8358, 8366, 8370, 8414, 8442, 8446, 8462, 8470, 8494, 8526, 8554, 8582,
    8606, 8610, 8618, 8638, 8642, 8666, 8690, 8694, 8722, 8742, 8750, 8774, 8778, 8786,
    8806, 8834, 8862, 8866, 8870, 8890, 8938, 8950, 8974, 8990, 9030, 9086, 9102, 9114,
    9142, 9170, 9186, 9194, 9226, 9238, 9266, 9274]

theorem candidate27Range626ActivePart14Word :
    normResidueBits candidate27Range626ActivePart14 =
      ((freelyPackedNat%[
          0x1,
          0x0100000010010000000101000100000010000001001000100000000000001000,
          0x0000001000100000100100000000000100001110000001000000100001011000,
          0x0010100001000000110000010000011000010110000010000001000000100000,
          0x0010000010100011000000100000000001101000000100100010000101000000,
          0x1000000000010000100000000000100110010000001000000000000010000011
        ] :
          ℕ) <<<
        7994) :=
  by decide +kernel

theorem candidate27Range626ActivePart14Valid :
    candidate27Range626ActivePart14.all candidate27Range626ActiveTest = true := by
  decide +kernel

end Freely290
