/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B023.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 14 through 17 of parameter rectangle B023. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B023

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

private theorem b14_0 : sumRange 4 (term 14) = some ⟨59923285831, 67792266580, 65349761779,
    73941249686⟩ := by
  decide +kernel
private theorem part14_4 : sumRange 4 (term 14) = some ⟨59923285831, 67792266580, 65349761779,
    73941249686⟩ := b14_0
private theorem b14_4 : sumRange 4 (fun j ↦ term 14 (4 + j)) = some ⟨60282774651, 67847302915,
    65430265286, 73681034551⟩ := by
  decide +kernel
private theorem part14_8 : sumRange 8 (term 14) = some ⟨120206060482, 135639569495, 130780027065,
    147622284237⟩ := appendBlock (f := term 14) (n := 4) (k := 4) part14_4 b14_4
private theorem b14_8 : sumRange 4 (fun j ↦ term 14 (8 + j)) = some ⟨59668151950, 66668339816,
    64341720896, 71965452860⟩ := by
  decide +kernel
private theorem part14_12 : sumRange 12 (term 14) = some ⟨179874212432, 202307909311, 195121747961,
    219587737097⟩ := appendBlock (f := term 14) (n := 8) (k := 4) part14_8 b14_8
private theorem b14_12 : sumRange 4 (fun j ↦ term 14 (12 + j)) = some ⟨55971858844, 62227044321,
    60101049434, 66904447397⟩ := by
  decide +kernel
private theorem part14_16 : sumRange 16 (term 14) = some ⟨235846071276, 264534953632, 255222797395,
    286492184494⟩ := appendBlock (f := term 14) (n := 12) (k := 4) part14_12 b14_12
private theorem b14_16 : sumRange 2 (fun j ↦ term 14 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row14 : row 14 = some ⟨235846071276, 264534953632, 255222797395, 286492184494⟩ :=
    appendBlock (f := term 14) (n := 16) (k := 2) part14_16 b14_16
private theorem b15_0 : sumRange 4 (term 15) = some ⟨28024912293, 34463696081, 32834844273,
    40032027272⟩ := by
  decide +kernel
private theorem part15_4 : sumRange 4 (term 15) = some ⟨28024912293, 34463696081, 32834844273,
    40032027272⟩ := b15_0
private theorem b15_4 : sumRange 4 (fun j ↦ term 15 (4 + j)) = some ⟨30996580164, 37245283593,
    35561461568, 42519808579⟩ := by
  decide +kernel
private theorem part15_8 : sumRange 8 (term 15) = some ⟨59021492457, 71708979674, 68396305841,
    82551835851⟩ := appendBlock (f := term 15) (n := 4) (k := 4) part15_4 b15_4
private theorem b15_8 : sumRange 4 (fun j ↦ term 15 (8 + j)) = some ⟨34886212012, 40744763710,
    39021134403, 45508052903⟩ := by
  decide +kernel
private theorem part15_12 : sumRange 12 (term 15) = some ⟨93907704469, 112453743384, 107417440244,
    128059888754⟩ := appendBlock (f := term 15) (n := 8) (k := 4) part15_8 b15_8
private theorem b15_12 : sumRange 4 (fun j ↦ term 15 (12 + j)) = some ⟨18288930943, 21012688206,
    20165248832, 23168443090⟩ := by
  decide +kernel
private theorem part15_16 : sumRange 16 (term 15) = some ⟨112196635412, 133466431590, 127582689076,
    151228331844⟩ := appendBlock (f := term 15) (n := 12) (k := 4) part15_12 b15_12
private theorem b15_16 : sumRange 2 (fun j ↦ term 15 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row15 : row 15 = some ⟨112196635412, 133466431590, 127582689076, 151228331844⟩ :=
    appendBlock (f := term 15) (n := 16) (k := 2) part15_16 b15_16
private theorem b16_0 : sumRange 4 (term 16) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part16_4 : sumRange 4 (term 16) = some ⟨0, 0, 0, 0⟩ := b16_0
private theorem b16_4 : sumRange 4 (fun j ↦ term 16 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part16_8 : sumRange 8 (term 16) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16)
    (n := 4) (k := 4) part16_4 b16_4
private theorem b16_8 : sumRange 4 (fun j ↦ term 16 (8 + j)) = some ⟨3632454079, 4747791961,
    4457468270, 5723711390⟩ := by
  decide +kernel
private theorem part16_12 : sumRange 12 (term 16) = some ⟨3632454079, 4747791961, 4457468270,
    5723711390⟩ := appendBlock (f := term 16) (n := 8) (k := 4) part16_8 b16_8
private theorem b16_12 : sumRange 4 (fun j ↦ term 16 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part16_16 : sumRange 16 (term 16) = some ⟨3632454079, 4747791961, 4457468270,
    5723711390⟩ := appendBlock (f := term 16) (n := 12) (k := 4) part16_12 b16_12
private theorem b16_16 : sumRange 2 (fun j ↦ term 16 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row16 : row 16 = some ⟨3632454079, 4747791961, 4457468270, 5723711390⟩ := appendBlock (f :=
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

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B023
