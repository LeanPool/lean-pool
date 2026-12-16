/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B036.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 14 through 17 of parameter rectangle B036. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B036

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

private theorem b14_0 : sumRange 4 (term 14) = some ⟨57155280913, 65379164911, 61590137834,
    70463285160⟩ := by
  decide +kernel
private theorem part14_4 : sumRange 4 (term 14) = some ⟨57155280913, 65379164911, 61590137834,
    70463285160⟩ := b14_0
private theorem b14_4 : sumRange 4 (fun j ↦ term 14 (4 + j)) = some ⟨57559427087, 65469512916,
    61762977300, 70289752629⟩ := by
  decide +kernel
private theorem part14_8 : sumRange 8 (term 14) = some ⟨114714708000, 130848677827, 123353115134,
    140753037789⟩ := appendBlock (f := term 14) (n := 4) (k := 4) part14_4 b14_4
private theorem b14_8 : sumRange 4 (fun j ↦ term 14 (8 + j)) = some ⟨57069243964, 64396249253,
    60881785715, 68769196932⟩ := by
  decide +kernel
private theorem part14_12 : sumRange 12 (term 14) = some ⟨171783951964, 195244927080, 184234900849,
    209522234721⟩ := appendBlock (f := term 14) (n := 8) (k := 4) part14_8 b14_8
private theorem b14_12 : sumRange 4 (fun j ↦ term 14 (12 + j)) = some ⟨53620851083, 60175604044,
    56988561995, 64036139654⟩ := by
  decide +kernel
private theorem part14_16 : sumRange 16 (term 14) = some ⟨225404803047, 255420531124, 241223462844,
    273558374375⟩ := appendBlock (f := term 14) (n := 12) (k := 4) part14_12 b14_12
private theorem b14_16 : sumRange 2 (fun j ↦ term 14 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row14 : row 14 = some ⟨225404803047, 255420531124, 241223462844, 273558374375⟩ :=
    appendBlock (f := term 14) (n := 16) (k := 2) part14_16 b14_16
private theorem b15_0 : sumRange 4 (term 15) = some ⟨26178839454, 32870126653, 30108416911,
    37480970014⟩ := by
  decide +kernel
private theorem part15_4 : sumRange 4 (term 15) = some ⟨26178839454, 32870126653, 30108416911,
    37480970014⟩ := b15_0
private theorem b15_4 : sumRange 4 (fun j ↦ term 15 (4 + j)) = some ⟨29104726839, 35606178385,
    32831477054, 39970313412⟩ := by
  decide +kernel
private theorem part15_8 : sumRange 8 (term 15) = some ⟨55283566293, 68476305038, 62939893965,
    77451283426⟩ := appendBlock (f := term 15) (n := 4) (k := 4) part15_4 b15_4
private theorem b15_8 : sumRange 4 (fun j ↦ term 15 (8 + j)) = some ⟨32974788502, 39082155202,
    36346806581, 43018488490⟩ := by
  decide +kernel
private theorem part15_12 : sumRange 12 (term 15) = some ⟨88258354795, 107558460240, 99286700546,
    120469771916⟩ := appendBlock (f := term 15) (n := 8) (k := 4) part15_8 b15_8
private theorem b15_12 : sumRange 4 (fun j ↦ term 15 (12 + j)) = some ⟨17358948126, 20203043761,
    18888138581, 21983192006⟩ := by
  decide +kernel
private theorem part15_16 : sumRange 16 (term 15) = some ⟨105617302921, 127761504001, 118174839127,
    142452963922⟩ := appendBlock (f := term 15) (n := 12) (k := 4) part15_12 b15_12
private theorem b15_16 : sumRange 2 (fun j ↦ term 15 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row15 : row 15 = some ⟨105617302921, 127761504001, 118174839127, 142452963922⟩ :=
    appendBlock (f := term 15) (n := 16) (k := 2) part15_16 b15_16
private theorem b16_0 : sumRange 4 (term 16) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part16_4 : sumRange 4 (term 16) = some ⟨0, 0, 0, 0⟩ := b16_0
private theorem b16_4 : sumRange 4 (fun j ↦ term 16 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part16_8 : sumRange 8 (term 16) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16)
    (n := 4) (k := 4) part16_4 b16_4
private theorem b16_8 : sumRange 4 (fun j ↦ term 16 (8 + j)) = some ⟨3319448379, 4474371693,
    3989009539, 5279280702⟩ := by
  decide +kernel
private theorem part16_12 : sumRange 12 (term 16) = some ⟨3319448379, 4474371693, 3989009539,
    5279280702⟩ := appendBlock (f := term 16) (n := 8) (k := 4) part16_8 b16_8
private theorem b16_12 : sumRange 4 (fun j ↦ term 16 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part16_16 : sumRange 16 (term 16) = some ⟨3319448379, 4474371693, 3989009539,
    5279280702⟩ := appendBlock (f := term 16) (n := 12) (k := 4) part16_12 b16_12
private theorem b16_16 : sumRange 2 (fun j ↦ term 16 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row16 : row 16 = some ⟨3319448379, 4474371693, 3989009539, 5279280702⟩ := appendBlock (f :=
    term 16) (n := 16) (k := 2) part16_16 b16_16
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

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B036
