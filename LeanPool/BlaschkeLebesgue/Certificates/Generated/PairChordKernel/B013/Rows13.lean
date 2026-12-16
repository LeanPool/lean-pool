/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B013.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 13 through 19 of parameter rectangle B013. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B013

open FixedPoint

-- Use the direct evaluator for the kernel-checked block sums in this file.
@[instance_reducible] private def replayBlockDecision
    (count row : ℕ) (column : ℕ → ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (fun j ↦ term row (column j)) = some result) :=
  directSumDecision 52 20 masks params
    (directCell_eq 52 20 masks params) count row column result

@[instance_reducible] private def replayPrefixDecision (count row : ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (term row) = some result) :=
  replayBlockDecision count row id result

attribute [local instance] replayPrefixDecision replayBlockDecision

private theorem b13_0 : sumRange 4 (term 13) = some ⟨37744167857, 49756513429, 37258021133,
    49973884036⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨37744167857, 49756513429, 37258021133,
    49973884036⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨36470733755, 48188277507,
    35996914110, 48401604653⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨74214901612, 97944790936, 73254935243,
    98375488689⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨74214901612, 97944790936, 73254935243,
    98375488689⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨74214901612, 97944790936, 73254935243,
    98375488689⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 4 (fun j ↦ term 13 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨74214901612, 97944790936, 73254935243, 98375488689⟩ := appendBlock
    (f := term 13) (n := 16) (k := 4) part13_16 b13_16
private theorem b14_0 : sumRange 4 (term 14) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part14_4 : sumRange 4 (term 14) = some ⟨0, 0, 0, 0⟩ := b14_0
private theorem b14_4 : sumRange 4 (fun j ↦ term 14 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part14_8 : sumRange 8 (term 14) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 14)
    (n := 4) (k := 4) part14_4 b14_4
private theorem b14_8 : sumRange 4 (fun j ↦ term 14 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part14_12 : sumRange 12 (term 14) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 14)
    (n := 8) (k := 4) part14_8 b14_8
private theorem b14_12 : sumRange 4 (fun j ↦ term 14 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part14_16 : sumRange 16 (term 14) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 14)
    (n := 12) (k := 4) part14_12 b14_12
private theorem b14_16 : sumRange 4 (fun j ↦ term 14 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row14 : row 14 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 14) (n := 16) (k := 4)
    part14_16 b14_16
private theorem b15_0 : sumRange 4 (term 15) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part15_4 : sumRange 4 (term 15) = some ⟨0, 0, 0, 0⟩ := b15_0
private theorem b15_4 : sumRange 4 (fun j ↦ term 15 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part15_8 : sumRange 8 (term 15) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 15)
    (n := 4) (k := 4) part15_4 b15_4
private theorem b15_8 : sumRange 4 (fun j ↦ term 15 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part15_12 : sumRange 12 (term 15) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 15)
    (n := 8) (k := 4) part15_8 b15_8
private theorem b15_12 : sumRange 4 (fun j ↦ term 15 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part15_16 : sumRange 16 (term 15) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 15)
    (n := 12) (k := 4) part15_12 b15_12
private theorem b15_16 : sumRange 4 (fun j ↦ term 15 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row15 : row 15 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 15) (n := 16) (k := 4)
    part15_16 b15_16
private theorem b16_0 : sumRange 4 (term 16) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part16_4 : sumRange 4 (term 16) = some ⟨0, 0, 0, 0⟩ := b16_0
private theorem b16_4 : sumRange 4 (fun j ↦ term 16 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part16_8 : sumRange 8 (term 16) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16)
    (n := 4) (k := 4) part16_4 b16_4
private theorem b16_8 : sumRange 4 (fun j ↦ term 16 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part16_12 : sumRange 12 (term 16) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16)
    (n := 8) (k := 4) part16_8 b16_8
private theorem b16_12 : sumRange 4 (fun j ↦ term 16 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part16_16 : sumRange 16 (term 16) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16)
    (n := 12) (k := 4) part16_12 b16_12
private theorem b16_16 : sumRange 4 (fun j ↦ term 16 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row16 : row 16 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16) (n := 16) (k := 4)
    part16_16 b16_16
private theorem b17_0 : sumRange 4 (term 17) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part17_4 : sumRange 4 (term 17) = some ⟨0, 0, 0, 0⟩ := b17_0
private theorem b17_4 : sumRange 4 (fun j ↦ term 17 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part17_8 : sumRange 8 (term 17) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 17)
    (n := 4) (k := 4) part17_4 b17_4
private theorem b17_8 : sumRange 4 (fun j ↦ term 17 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part17_12 : sumRange 12 (term 17) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 17)
    (n := 8) (k := 4) part17_8 b17_8
private theorem b17_12 : sumRange 4 (fun j ↦ term 17 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part17_16 : sumRange 16 (term 17) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 17)
    (n := 12) (k := 4) part17_12 b17_12
private theorem b17_16 : sumRange 4 (fun j ↦ term 17 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row17 : row 17 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 17) (n := 16) (k := 4)
    part17_16 b17_16
private theorem b18_0 : sumRange 4 (term 18) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part18_4 : sumRange 4 (term 18) = some ⟨0, 0, 0, 0⟩ := b18_0
private theorem b18_4 : sumRange 4 (fun j ↦ term 18 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part18_8 : sumRange 8 (term 18) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 18)
    (n := 4) (k := 4) part18_4 b18_4
private theorem b18_8 : sumRange 4 (fun j ↦ term 18 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part18_12 : sumRange 12 (term 18) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 18)
    (n := 8) (k := 4) part18_8 b18_8
private theorem b18_12 : sumRange 4 (fun j ↦ term 18 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part18_16 : sumRange 16 (term 18) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 18)
    (n := 12) (k := 4) part18_12 b18_12
private theorem b18_16 : sumRange 4 (fun j ↦ term 18 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row18 : row 18 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 18) (n := 16) (k := 4)
    part18_16 b18_16
private theorem b19_0 : sumRange 4 (term 19) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part19_4 : sumRange 4 (term 19) = some ⟨0, 0, 0, 0⟩ := b19_0
private theorem b19_4 : sumRange 4 (fun j ↦ term 19 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part19_8 : sumRange 8 (term 19) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 19)
    (n := 4) (k := 4) part19_4 b19_4
private theorem b19_8 : sumRange 4 (fun j ↦ term 19 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part19_12 : sumRange 12 (term 19) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 19)
    (n := 8) (k := 4) part19_8 b19_8
private theorem b19_12 : sumRange 4 (fun j ↦ term 19 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part19_16 : sumRange 16 (term 19) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 19)
    (n := 12) (k := 4) part19_12 b19_12
private theorem b19_16 : sumRange 4 (fun j ↦ term 19 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row19 : row 19 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 19) (n := 16) (k := 4)
    part19_16 b19_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B013
