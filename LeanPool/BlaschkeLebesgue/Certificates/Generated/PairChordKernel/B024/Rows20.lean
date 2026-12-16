/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B024.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 20 through 23 of parameter rectangle B024. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B024

open FixedPoint

-- Use the direct evaluator for the kernel-checked block sums in this file.
@[instance_reducible] private def replayBlockDecision
    (count row : ℕ) (column : ℕ → ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (fun j ↦ term row (column j)) = some result) :=
  directSumDecision 52 24 masks params
    (directCell_eq 52 24 masks params) count row column result

@[instance_reducible] private def replayPrefixDecision (count row : ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (term row) = some result) :=
  replayBlockDecision count row id result

attribute [local instance] replayPrefixDecision replayBlockDecision

private theorem b20_0 : sumRange 4 (term 20) = some ⟨21702218178, 29906445320, 24903439311,
    34007300425⟩ := by
  decide +kernel
private theorem part20_4 : sumRange 4 (term 20) = some ⟨21702218178, 29906445320, 24903439311,
    34007300425⟩ := b20_0
private theorem b20_4 : sumRange 4 (fun j ↦ term 20 (4 + j)) = some ⟨22627160755, 30660340815,
    25730082707, 34631097306⟩ := by
  decide +kernel
private theorem part20_8 : sumRange 8 (term 20) = some ⟨44329378933, 60566786135, 50633522018,
    68638397731⟩ := appendBlock (f := term 20) (n := 4) (k := 4) part20_4 b20_4
private theorem b20_8 : sumRange 4 (fun j ↦ term 20 (8 + j)) = some ⟨24085742121, 31784361072,
    27007364552, 35516361177⟩ := by
  decide +kernel
private theorem part20_12 : sumRange 12 (term 20) = some ⟨68415121054, 92351147207, 77640886570,
    104154758908⟩ := appendBlock (f := term 20) (n := 8) (k := 4) part20_8 b20_8
private theorem b20_12 : sumRange 4 (fun j ↦ term 20 (12 + j)) = some ⟨25356334757, 32575632896,
    28040900552, 35997131605⟩ := by
  decide +kernel
private theorem part20_16 : sumRange 16 (term 20) = some ⟨93771455811, 124926780103, 105681787122,
    140151890513⟩ := appendBlock (f := term 20) (n := 12) (k := 4) part20_12 b20_12
private theorem b20_16 : sumRange 4 (fun j ↦ term 20 (16 + j)) = some ⟨12888962317, 16282056469,
    14133839484, 17865579500⟩ := by
  decide +kernel
private theorem part20_20 : sumRange 20 (term 20) = some ⟨106660418128, 141208836572, 119815626606,
    158017470013⟩ := appendBlock (f := term 20) (n := 16) (k := 4) part20_16 b20_16
private theorem b20_20 : sumRange 4 (fun j ↦ term 20 (20 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row20 : row 20 = some ⟨106660418128, 141208836572, 119815626606, 158017470013⟩ :=
    appendBlock (f := term 20) (n := 20) (k := 4) part20_20 b20_20
private theorem b21_0 : sumRange 4 (term 21) = some ⟨8670562182, 15499663068, 11460837625,
    19227526512⟩ := by
  decide +kernel
private theorem part21_4 : sumRange 4 (term 21) = some ⟨8670562182, 15499663068, 11460837625,
    19227526512⟩ := b21_0
private theorem b21_4 : sumRange 4 (fun j ↦ term 21 (4 + j)) = some ⟨10223258229, 16961564058,
    12939177046, 20575323285⟩ := by
  decide +kernel
private theorem part21_8 : sumRange 8 (term 21) = some ⟨18893820411, 32461227126, 24400014671,
    39802849797⟩ := appendBlock (f := term 21) (n := 4) (k := 4) part21_4 b21_4
private theorem b21_8 : sumRange 4 (fun j ↦ term 21 (8 + j)) = some ⟨12848822788, 19387969225,
    15422037144, 22788432363⟩ := by
  decide +kernel
private theorem part21_12 : sumRange 12 (term 21) = some ⟨31742643199, 51849196351, 39822051815,
    62591282160⟩ := appendBlock (f := term 21) (n := 8) (k := 4) part21_8 b21_8
private theorem b21_12 : sumRange 4 (fun j ↦ term 21 (12 + j)) = some ⟨11501829178, 16200143403,
    13305071180, 18566578446⟩ := by
  decide +kernel
private theorem part21_16 : sumRange 16 (term 21) = some ⟨43244472377, 68049339754, 53127122995,
    81157860606⟩ := appendBlock (f := term 21) (n := 12) (k := 4) part21_12 b21_12
private theorem b21_16 : sumRange 4 (fun j ↦ term 21 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part21_20 : sumRange 20 (term 21) = some ⟨43244472377, 68049339754, 53127122995,
    81157860606⟩ := appendBlock (f := term 21) (n := 16) (k := 4) part21_16 b21_16
private theorem b21_20 : sumRange 4 (fun j ↦ term 21 (20 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row21 : row 21 = some ⟨43244472377, 68049339754, 53127122995, 81157860606⟩ := appendBlock
    (f := term 21) (n := 20) (k := 4) part21_20 b21_20
private theorem b22_0 : sumRange 4 (term 22) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part22_4 : sumRange 4 (term 22) = some ⟨0, 0, 0, 0⟩ := b22_0
private theorem b22_4 : sumRange 4 (fun j ↦ term 22 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part22_8 : sumRange 8 (term 22) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 22)
    (n := 4) (k := 4) part22_4 b22_4
private theorem b22_8 : sumRange 4 (fun j ↦ term 22 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part22_12 : sumRange 12 (term 22) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 22)
    (n := 8) (k := 4) part22_8 b22_8
private theorem b22_12 : sumRange 4 (fun j ↦ term 22 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part22_16 : sumRange 16 (term 22) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 22)
    (n := 12) (k := 4) part22_12 b22_12
private theorem b22_16 : sumRange 4 (fun j ↦ term 22 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part22_20 : sumRange 20 (term 22) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 22)
    (n := 16) (k := 4) part22_16 b22_16
private theorem b22_20 : sumRange 4 (fun j ↦ term 22 (20 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row22 : row 22 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 22) (n := 20) (k := 4)
    part22_20 b22_20
private theorem b23_0 : sumRange 4 (term 23) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part23_4 : sumRange 4 (term 23) = some ⟨0, 0, 0, 0⟩ := b23_0
private theorem b23_4 : sumRange 4 (fun j ↦ term 23 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part23_8 : sumRange 8 (term 23) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 23)
    (n := 4) (k := 4) part23_4 b23_4
private theorem b23_8 : sumRange 4 (fun j ↦ term 23 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part23_12 : sumRange 12 (term 23) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 23)
    (n := 8) (k := 4) part23_8 b23_8
private theorem b23_12 : sumRange 4 (fun j ↦ term 23 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part23_16 : sumRange 16 (term 23) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 23)
    (n := 12) (k := 4) part23_12 b23_12
private theorem b23_16 : sumRange 4 (fun j ↦ term 23 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part23_20 : sumRange 20 (term 23) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 23)
    (n := 16) (k := 4) part23_16 b23_16
private theorem b23_20 : sumRange 4 (fun j ↦ term 23 (20 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row23 : row 23 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 23) (n := 20) (k := 4)
    part23_20 b23_20

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B024
