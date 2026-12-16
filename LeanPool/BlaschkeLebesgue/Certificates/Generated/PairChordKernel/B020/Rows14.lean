/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B020.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 14 through 17 of parameter rectangle B020. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B020

open FixedPoint

-- Use the direct evaluator for the kernel-checked block sums in this file.
@[instance_reducible] private def replayBlockDecision
    (count row : ℕ) (column : ℕ → ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (fun j ↦ term row (column j)) = some result) :=
  directSumDecision 52 18 masks params
    (directCell_eq 52 18 masks params) count row column result

@[instance_reducible] private def replayPrefixDecision (count row : ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (term row) = some result) :=
  replayBlockDecision count row id result

attribute [local instance] replayPrefixDecision replayBlockDecision

private theorem b14_0 : sumRange 4 (term 14) = some ⟨38327208027, 45090438747, 41741016793,
    49145070724⟩ := by
  decide +kernel
private theorem part14_4 : sumRange 4 (term 14) = some ⟨38327208027, 45090438747, 41741016793,
    49145070724⟩ := b14_0
private theorem b14_4 : sumRange 4 (fun j ↦ term 14 (4 + j)) = some ⟨39420114588, 45967986814,
    42659138516, 49814348843⟩ := by
  decide +kernel
private theorem part14_8 : sumRange 8 (term 14) = some ⟨77747322615, 91058425561, 84400155309,
    98959419567⟩ := appendBlock (f := term 14) (n := 4) (k := 4) part14_4 b14_4
private theorem b14_8 : sumRange 4 (fun j ↦ term 14 (8 + j)) = some ⟨40216222474, 46343984314,
    43160752463, 49838271774⟩ := by
  decide +kernel
private theorem part14_12 : sumRange 12 (term 14) = some ⟨117963545089, 137402409875, 127560907772,
    148797691341⟩ := appendBlock (f := term 14) (n := 8) (k := 4) part14_8 b14_8
private theorem b14_12 : sumRange 4 (fun j ↦ term 14 (12 + j)) = some ⟨19682579733, 22533798111,
    21030091108, 24130642077⟩ := by
  decide +kernel
private theorem part14_16 : sumRange 16 (term 14) = some ⟨137646124822, 159936207986, 148590998880,
    172928333418⟩ := appendBlock (f := term 14) (n := 12) (k := 4) part14_12 b14_12
private theorem b14_16 : sumRange 2 (fun j ↦ term 14 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row14 : row 14 = some ⟨137646124822, 159936207986, 148590998880, 172928333418⟩ :=
    appendBlock (f := term 14) (n := 16) (k := 2) part14_16 b14_16
private theorem b15_0 : sumRange 4 (term 15) = some ⟨3061031519, 4295163367, 3746503045,
    5137519395⟩ := by
  decide +kernel
private theorem part15_4 : sumRange 4 (term 15) = some ⟨3061031519, 4295163367, 3746503045,
    5137519395⟩ := b15_0
private theorem b15_4 : sumRange 4 (fun j ↦ term 15 (4 + j)) = some ⟨14727164062, 19632958973,
    17381671605, 22883370610⟩ := by
  decide +kernel
private theorem part15_8 : sumRange 8 (term 15) = some ⟨17788195581, 23928122340, 21128174650,
    28020890005⟩ := appendBlock (f := term 15) (n := 4) (k := 4) part15_4 b15_4
private theorem b15_8 : sumRange 4 (fun j ↦ term 15 (8 + j)) = some ⟨9127516030, 11535844515,
    10380898889, 13062456172⟩ := by
  decide +kernel
private theorem part15_12 : sumRange 12 (term 15) = some ⟨26915711611, 35463966855, 31509073539,
    41083346177⟩ := appendBlock (f := term 15) (n := 8) (k := 4) part15_8 b15_8
private theorem b15_12 : sumRange 4 (fun j ↦ term 15 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part15_16 : sumRange 16 (term 15) = some ⟨26915711611, 35463966855, 31509073539,
    41083346177⟩ := appendBlock (f := term 15) (n := 12) (k := 4) part15_12 b15_12
private theorem b15_16 : sumRange 2 (fun j ↦ term 15 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row15 : row 15 = some ⟨26915711611, 35463966855, 31509073539, 41083346177⟩ := appendBlock
    (f := term 15) (n := 16) (k := 2) part15_16 b15_16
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
private theorem b16_16 : sumRange 2 (fun j ↦ term 16 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row16 : row 16 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16) (n := 16) (k := 2)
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
private theorem b17_16 : sumRange 2 (fun j ↦ term 17 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row17 : row 17 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 17) (n := 16) (k := 2)
    part17_16 b17_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B020
