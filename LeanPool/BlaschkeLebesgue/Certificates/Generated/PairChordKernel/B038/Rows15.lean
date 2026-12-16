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

/-! Checked quadrature rows 15 through 21 of parameter rectangle B038. -/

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

private theorem b15_0 : sumRange 4 (term 15) = some ⟨92047213801, 105589312384, 95764411915,
    110069258583⟩ := by
  decide +kernel
private theorem part15_4 : sumRange 4 (term 15) = some ⟨92047213801, 105589312384, 95764411915,
    110069258583⟩ := b15_0
private theorem b15_4 : sumRange 4 (fun j ↦ term 15 (4 + j)) = some ⟨90122858900, 103353594792,
    93755387395, 107736358527⟩ := by
  decide +kernel
private theorem part15_8 : sumRange 8 (term 15) = some ⟨182170072701, 208942907176, 189519799310,
    217805617110⟩ := appendBlock (f := term 15) (n := 4) (k := 4) part15_4 b15_4
private theorem b15_8 : sumRange 4 (fun j ↦ term 15 (8 + j)) = some ⟨86260656524, 98905309093,
    89740568306, 103111619518⟩ := by
  decide +kernel
private theorem part15_12 : sumRange 12 (term 15) = some ⟨268430729225, 307848216269, 279260367616,
    320917236628⟩ := appendBlock (f := term 15) (n := 8) (k := 4) part15_8 b15_8
private theorem b15_12 : sumRange 4 (fun j ↦ term 15 (12 + j)) = some ⟨80379904604, 92226741268,
    83666307982, 96206471291⟩ := by
  decide +kernel
private theorem part15_16 : sumRange 16 (term 15) = some ⟨348810633829, 400074957537, 362926675598,
    417123707919⟩ := appendBlock (f := term 15) (n := 12) (k := 4) part15_12 b15_12
private theorem b15_16 : sumRange 4 (fun j ↦ term 15 (16 + j)) = some ⟨72463208105, 83373972170,
    75543221553, 87107532014⟩ := by
  decide +kernel
private theorem part15_20 : sumRange 20 (term 15) = some ⟨421273841934, 483448929707, 438469897151,
    504231239933⟩ := appendBlock (f := term 15) (n := 16) (k := 4) part15_16 b15_16
private theorem b15_20 : sumRange 2 (fun j ↦ term 15 (20 + j)) = some ⟨32670415079, 37750782706,
    34135047124, 39525866487⟩ := by
  decide +kernel
theorem row15 : row 15 = some ⟨453944257013, 521199712413, 472604944275, 543757106420⟩ :=
    appendBlock (f := term 15) (n := 20) (k := 2) part15_20 b15_20
private theorem b16_0 : sumRange 4 (term 16) = some ⟨73177906357, 86351273597, 77054523527,
    91065791849⟩ := by
  decide +kernel
private theorem part16_4 : sumRange 4 (term 16) = some ⟨73177906357, 86351273597, 77054523527,
    91065791849⟩ := b16_0
private theorem b16_4 : sumRange 4 (fun j ↦ term 16 (4 + j)) = some ⟨72039029455, 84870228090,
    75802133705, 89452133673⟩ := by
  decide +kernel
private theorem part16_8 : sumRange 8 (term 16) = some ⟨145216935812, 171221501687, 152856657232,
    180517925522⟩ := appendBlock (f := term 16) (n := 4) (k := 4) part16_4 b16_4
private theorem b16_8 : sumRange 4 (fun j ↦ term 16 (8 + j)) = some ⟨69595252040, 81785370667,
    73154683671, 86127976087⟩ := by
  decide +kernel
private theorem part16_12 : sumRange 12 (term 16) = some ⟨214812187852, 253006872354, 226011340903,
    266645901609⟩ := appendBlock (f := term 16) (n := 8) (k := 4) part16_8 b16_8
private theorem b16_12 : sumRange 4 (fun j ↦ term 16 (12 + j)) = some ⟨65484460889, 76808608757,
    68787752173, 80847215733⟩ := by
  decide +kernel
private theorem part16_16 : sumRange 16 (term 16) = some ⟨280296648741, 329815481111, 294799093076,
    347493117342⟩ := appendBlock (f := term 16) (n := 12) (k := 4) part16_12 b16_12
private theorem b16_16 : sumRange 4 (fun j ↦ term 16 (16 + j)) = some ⟨59473076696, 69791899861,
    62506625332, 73505471595⟩ := by
  decide +kernel
private theorem part16_20 : sumRange 20 (term 16) = some ⟨339769725437, 399607380972, 357305718408,
    420998588937⟩ := appendBlock (f := term 16) (n := 16) (k := 4) part16_16 b16_16
private theorem b16_20 : sumRange 2 (fun j ↦ term 16 (20 + j)) = some ⟨26879437361, 31640352743,
    28299159031, 33378219192⟩ := by
  decide +kernel
theorem row16 : row 16 = some ⟨366649162798, 431247733715, 385604877439, 454376808129⟩ :=
    appendBlock (f := term 16) (n := 20) (k := 2) part16_20 b16_20
private theorem b17_0 : sumRange 4 (term 17) = some ⟨53895158480, 66316493662, 57779047914,
    71110367490⟩ := by
  decide +kernel
private theorem part17_4 : sumRange 4 (term 17) = some ⟨53895158480, 66316493662, 57779047914,
    71110367490⟩ := b17_0
private theorem b17_4 : sumRange 4 (fun j ↦ term 17 (4 + j)) = some ⟨53682928342, 65759050850,
    57433004692, 70391785556⟩ := by
  decide +kernel
private theorem part17_8 : sumRange 8 (term 17) = some ⟨107578086822, 132075544512, 115212052606,
    141502153046⟩ := appendBlock (f := term 17) (n := 4) (k := 4) part17_4 b17_4
private theorem b17_8 : sumRange 4 (fun j ↦ term 17 (8 + j)) = some ⟨52903535958, 64332339870,
    56414031396, 68675555491⟩ := by
  decide +kernel
private theorem part17_12 : sumRange 12 (term 17) = some ⟨160481622780, 196407884382, 171626084002,
    210177708537⟩ := appendBlock (f := term 17) (n := 8) (k := 4) part17_8 b17_8
private theorem b17_12 : sumRange 4 (fun j ↦ term 17 (12 + j)) = some ⟨50920621748, 61474835878,
    54131199944, 65453129821⟩ := by
  decide +kernel
private theorem part17_16 : sumRange 16 (term 17) = some ⟨211402244528, 257882720260, 225757283946,
    275630838358⟩ := appendBlock (f := term 17) (n := 12) (k := 4) part17_12 b17_12
private theorem b17_16 : sumRange 4 (fun j ↦ term 17 (16 + j)) = some ⟨47165524006, 56705929116,
    50062870514, 60298756415⟩ := by
  decide +kernel
private theorem part17_20 : sumRange 20 (term 17) = some ⟨258567768534, 314588649376, 275820154460,
    335929594773⟩ := appendBlock (f := term 17) (n := 16) (k := 4) part17_16 b17_16
private theorem b17_20 : sumRange 2 (fun j ↦ term 17 (20 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row17 : row 17 = some ⟨258567768534, 314588649376, 275820154460, 335929594773⟩ :=
    appendBlock (f := term 17) (n := 20) (k := 2) part17_20 b17_20
private theorem b18_0 : sumRange 4 (term 18) = some ⟨34918983049, 46170144627, 38632143289,
    50860287401⟩ := by
  decide +kernel
private theorem part18_4 : sumRange 4 (term 18) = some ⟨34918983049, 46170144627, 38632143289,
    50860287401⟩ := b18_0
private theorem b18_4 : sumRange 4 (fun j ↦ term 18 (4 + j)) = some ⟨35736754843, 46680644783,
    39311203824, 51194842943⟩ := by
  decide +kernel
private theorem part18_8 : sumRange 8 (term 18) = some ⟨70655737892, 92850789410, 77943347113,
    102055130344⟩ := appendBlock (f := term 18) (n := 4) (k := 4) part18_4 b18_4
private theorem b18_8 : sumRange 4 (fun j ↦ term 18 (8 + j)) = some ⟨36808250475, 47167957755,
    40133190646, 51366008328⟩ := by
  decide +kernel
private theorem part18_12 : sumRange 12 (term 18) = some ⟨107463988367, 140018747165, 118076537759,
    153421138672⟩ := appendBlock (f := term 18) (n := 8) (k := 4) part18_8 b18_8
private theorem b18_12 : sumRange 4 (fun j ↦ term 18 (12 + j)) = some ⟨37148061697, 46704326032,
    40159116559, 50504467355⟩ := by
  decide +kernel
private theorem part18_16 : sumRange 16 (term 18) = some ⟨144612050064, 186723073197, 158235654318,
    203925606027⟩ := appendBlock (f := term 18) (n := 12) (k := 4) part18_12 b18_12
private theorem b18_16 : sumRange 4 (fun j ↦ term 18 (16 + j)) = some ⟨18210001756, 22638787712,
    19591530749, 24381175712⟩ := by
  decide +kernel
private theorem part18_20 : sumRange 20 (term 18) = some ⟨162822051820, 209361860909, 177827185067,
    228306781739⟩ := appendBlock (f := term 18) (n := 16) (k := 4) part18_16 b18_16
private theorem b18_20 : sumRange 2 (fun j ↦ term 18 (20 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row18 : row 18 = some ⟨162822051820, 209361860909, 177827185067, 228306781739⟩ :=
    appendBlock (f := term 18) (n := 20) (k := 2) part18_20 b18_20
private theorem b19_0 : sumRange 4 (term 19) = some ⟨17081580766, 26715300540, 20423161974,
    31093695372⟩ := by
  decide +kernel
private theorem part19_4 : sumRange 4 (term 19) = some ⟨17081580766, 26715300540, 20423161974,
    31093695372⟩ := b19_0
private theorem b19_4 : sumRange 4 (fun j ↦ term 19 (4 + j)) = some ⟨18917594936, 28337727981,
    22138848052, 32547013459⟩ := by
  decide +kernel
private theorem part19_8 : sumRange 8 (term 19) = some ⟨35999175702, 55053028521, 42562010026,
    63640708831⟩ := appendBlock (f := term 19) (n := 4) (k := 4) part19_4 b19_4
private theorem b19_8 : sumRange 4 (fun j ↦ term 19 (8 + j)) = some ⟨21837761827, 30828044197,
    24837361110, 34730244263⟩ := by
  decide +kernel
private theorem part19_12 : sumRange 12 (term 19) = some ⟨57836937529, 85881072718, 67399371136,
    98370953094⟩ := appendBlock (f := term 19) (n := 8) (k := 4) part19_8 b19_8
private theorem b19_12 : sumRange 4 (fun j ↦ term 19 (12 + j)) = some ⟨18196390154, 24533374327,
    20259532237, 27205445214⟩ := by
  decide +kernel
private theorem part19_16 : sumRange 16 (term 19) = some ⟨76033327683, 110414447045, 87658903373,
    125576398308⟩ := appendBlock (f := term 19) (n := 12) (k := 4) part19_12 b19_12
private theorem b19_16 : sumRange 4 (fun j ↦ term 19 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part19_20 : sumRange 20 (term 19) = some ⟨76033327683, 110414447045, 87658903373,
    125576398308⟩ := appendBlock (f := term 19) (n := 16) (k := 4) part19_16 b19_16
private theorem b19_20 : sumRange 2 (fun j ↦ term 19 (20 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row19 : row 19 = some ⟨76033327683, 110414447045, 87658903373, 125576398308⟩ := appendBlock
    (f := term 19) (n := 20) (k := 2) part19_20 b19_20
private theorem b20_0 : sumRange 4 (term 20) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part20_4 : sumRange 4 (term 20) = some ⟨0, 0, 0, 0⟩ := b20_0
private theorem b20_4 : sumRange 4 (fun j ↦ term 20 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part20_8 : sumRange 8 (term 20) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 20)
    (n := 4) (k := 4) part20_4 b20_4
private theorem b20_8 : sumRange 4 (fun j ↦ term 20 (8 + j)) = some ⟨4842925986, 8480262570,
    6088463594, 10170656304⟩ := by
  decide +kernel
private theorem part20_12 : sumRange 12 (term 20) = some ⟨4842925986, 8480262570, 6088463594,
    10170656304⟩ := appendBlock (f := term 20) (n := 8) (k := 4) part20_8 b20_8
private theorem b20_12 : sumRange 4 (fun j ↦ term 20 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part20_16 : sumRange 16 (term 20) = some ⟨4842925986, 8480262570, 6088463594,
    10170656304⟩ := appendBlock (f := term 20) (n := 12) (k := 4) part20_12 b20_12
private theorem b20_16 : sumRange 4 (fun j ↦ term 20 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part20_20 : sumRange 20 (term 20) = some ⟨4842925986, 8480262570, 6088463594,
    10170656304⟩ := appendBlock (f := term 20) (n := 16) (k := 4) part20_16 b20_16
private theorem b20_20 : sumRange 2 (fun j ↦ term 20 (20 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row20 : row 20 = some ⟨4842925986, 8480262570, 6088463594, 10170656304⟩ := appendBlock (f
    := term 20) (n := 20) (k := 2) part20_20 b20_20
private theorem b21_0 : sumRange 4 (term 21) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part21_4 : sumRange 4 (term 21) = some ⟨0, 0, 0, 0⟩ := b21_0
private theorem b21_4 : sumRange 4 (fun j ↦ term 21 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part21_8 : sumRange 8 (term 21) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 21)
    (n := 4) (k := 4) part21_4 b21_4
private theorem b21_8 : sumRange 4 (fun j ↦ term 21 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part21_12 : sumRange 12 (term 21) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 21)
    (n := 8) (k := 4) part21_8 b21_8
private theorem b21_12 : sumRange 4 (fun j ↦ term 21 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part21_16 : sumRange 16 (term 21) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 21)
    (n := 12) (k := 4) part21_12 b21_12
private theorem b21_16 : sumRange 4 (fun j ↦ term 21 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part21_20 : sumRange 20 (term 21) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 21)
    (n := 16) (k := 4) part21_16 b21_16
private theorem b21_20 : sumRange 2 (fun j ↦ term 21 (20 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row21 : row 21 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 21) (n := 20) (k := 2)
    part21_20 b21_20

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B038
