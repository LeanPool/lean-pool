/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B038.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 4 of parameter rectangle B038. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B038

open FixedPoint

-- Use the direct evaluator for the kernel-checked block sums in this file.
@[instance_reducible] private def replayBlockDecision
    (count row : ℕ) (column : ℕ → ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (fun j ↦ term row (column j)) = some result) :=
  directSumDecision 52 22 masks params
    (directCell_eq 52 22 masks params) count row column result

@[instance_reducible] private def replayPrefixDecision (count row : ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (term row) = some result) :=
  replayBlockDecision count row id result

attribute [local instance] replayPrefixDecision replayBlockDecision

private theorem b0_0 : sumRange 4 (term 0) = some ⟨13497991815, 13983458613, 13444167729,
    13940942471⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨13497991815, 13983458613, 13444167729,
    13940942471⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨13489969755, 13975447474,
    13436165894, 13932952149⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨26987961570, 27958906087, 26880333623,
    27873894620⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨13475162726, 13960662282,
    13421399316, 13918208593⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨40463124296, 41919568369, 40301732939,
    41792103213⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨13453501448, 13939033747,
    13399798699, 13896642496⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨53916625744, 55858602116, 53701531638,
    55688745709⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 4 (fun j ↦ term 0 (16 + j)) = some ⟨13424884094, 13910460029,
    13371262205, 13868152007⟩ := by
  decide +kernel
private theorem part0_20 : sumRange 20 (term 0) = some ⟨67341509838, 69769062145, 67072793843,
    69556897716⟩ := appendBlock (f := term 0) (n := 16) (k := 4) part0_16 b0_16
private theorem b0_20 : sumRange 2 (fun j ↦ term 0 (20 + j)) = some ⟨6699500873, 6942308602,
    6672726558, 6921192295⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨74041010711, 76711370747, 73745520401, 76478090011⟩ := appendBlock (f
    := term 0) (n := 20) (k := 2) part0_20 b0_20
private theorem b1_0 : sumRange 4 (term 1) = some ⟨40221989497, 41685283401, 40071180383,
    41568892748⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨40221989497, 41685283401, 40071180383,
    41568892748⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨40192694485, 41656269060,
    40042419655, 41540428510⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨80414683982, 83341552461, 80113600038,
    83109321258⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨40137128507, 41601263323,
    39987921127, 41486521849⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨120551812489, 124942815784, 120101521165,
    124595843107⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨40055082165, 41520054602,
    39907473177, 41406958917⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨160606894654, 166462870386, 160008994342,
    166002802024⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 4 (fun j ↦ term 1 (16 + j)) = some ⟨39946261854, 41412346007,
    39800778863, 41301439447⟩ := by
  decide +kernel
private theorem part1_20 : sumRange 20 (term 1) = some ⟨200553156508, 207875216393, 199809773205,
    207304241471⟩ := appendBlock (f := term 1) (n := 16) (k := 4) part1_16 b1_16
private theorem b1_20 : sumRange 2 (fun j ↦ term 1 (20 + j)) = some ⟨19923835700, 20657379166,
    19852055150, 20602915401⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨220476992208, 228532595559, 219661828355, 227907156872⟩ := appendBlock
    (f := term 1) (n := 20) (k := 2) part1_20 b1_20
private theorem b2_0 : sumRange 4 (term 2) = some ⟨65733557144, 68194382818, 65517015130,
    68036841725⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨65733557144, 68194382818, 65517015130,
    68036841725⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨65637249376, 68099246414,
    65423073585, 67944143061⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨131370806520, 136293629232, 130940088715,
    135980984786⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨65449821251, 67914147793,
    65240364252, 67763906049⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨196820627771, 204207777025, 196180452967,
    203744890835⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨65171315407, 67639103290,
    64968902575, 67496119427⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨261991943178, 271846880315, 261149355542,
    271241010262⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 4 (fun j ↦ term 2 (16 + j)) = some ⟨64801745675, 67274087651,
    64608661928, 67140716861⟩ := by
  decide +kernel
private theorem part2_20 : sumRange 20 (term 2) = some ⟨326793688853, 339120967966, 325758017470,
    338381727123⟩ := appendBlock (f := term 2) (n := 16) (k := 4) part2_16 b2_16
private theorem b2_20 : sumRange 2 (fun j ↦ term 2 (20 + j)) = some ⟨32233875922, 33472082445,
    32141532247, 33409723484⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨359027564775, 372593050411, 357899549717, 371791450607⟩ := appendBlock
    (f := term 2) (n := 20) (k := 2) part2_20 b2_20
private theorem b3_0 : sumRange 4 (term 3) = some ⟨89276512858, 92764526405, 89043914347,
    92617923959⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨89276512858, 92764526405, 89043914347,
    92617923959⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨89044035186, 92534757930,
    88817503244, 92394410912⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨178320548044, 185299284335, 177861417591,
    185012334871⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨88587469907, 92083546930,
    88373003006, 91955641499⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨266908017951, 277382831265, 266234420597,
    276967976370⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨87908851833, 91412801379,
    87712313504, 91303386429⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨354816869784, 368795632644, 353946734101,
    368271362799⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 4 (fun j ↦ term 3 (16 + j)) = some ⟨87011205213, 90525358786,
    86838259698, 90440280388⟩ := by
  decide +kernel
private theorem part3_20 : sumRange 20 (term 3) = some ⟨441828074997, 459320991430, 440784993799,
    458711643187⟩ := appendBlock (f := term 3) (n := 16) (k := 4) part3_16 b3_16
private theorem b3_20 : sumRange 2 (fun j ↦ term 3 (20 + j)) = some ⟨43101525014, 44863091998,
    43025600112, 44831435121⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨484929600011, 504184083428, 483810593911, 503543078308⟩ := appendBlock
    (f := term 3) (n := 20) (k := 2) part3_20 b3_20
private theorem b4_0 : sumRange 4 (term 4) = some ⟨110167952091, 114718215201, 109983943275,
    114650487892⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨110167952091, 114718215201, 109983943275,
    114650487892⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨109716236027, 114270910223,
    109543971532, 114215306790⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨219884188118, 228989125424, 219527914807,
    228865794682⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨108826708540, 113390010358,
    108677717130, 113358434807⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨328710896658, 342379135782, 328205631937,
    342224229489⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨107507456539, 112083220505,
    107392842337, 112087143570⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨436218353197, 454462356287, 435598474274,
    454311373059⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 4 (fun j ↦ term 4 (16 + j)) = some ⟨105770526199, 110362031149,
    105700772245, 110412289510⟩ := by
  decide +kernel
private theorem part4_20 : sumRange 20 (term 4) = some ⟨541988879396, 564824387436, 541299246519,
    564723662569⟩ := appendBlock (f := term 4) (n := 16) (k := 4) part4_16 b4_16
private theorem b4_20 : sumRange 2 (fun j ↦ term 4 (20 + j)) = some ⟨52107478493, 54409968181,
    52092485924, 54455640808⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨594096357889, 619234355617, 593391732443, 619179303377⟩ := appendBlock
    (f := term 4) (n := 20) (k := 2) part4_20 b4_20

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B038
