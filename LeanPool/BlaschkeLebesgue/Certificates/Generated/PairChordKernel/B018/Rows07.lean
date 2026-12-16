/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B018.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 7 through 13 of parameter rectangle B018. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B018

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

private theorem b7_0 : sumRange 4 (term 7) = some ⟨190656043611, 198162292323, 190554151322,
    198420136973⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨190656043611, 198162292323, 190554151322,
    198420136973⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨185659478216, 193113296180,
    185649641412, 193462541689⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨376315521827, 391275588503, 376203792734,
    391882678662⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨176045008053, 183394445238,
    176210760652, 183917841959⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨552360529880, 574670033741, 552414553386,
    575800520621⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨162335150565, 169529291082,
    162744174808, 170293507095⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨714695680445, 744199324823, 715158728194,
    746094027716⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 2 (fun j ↦ term 7 (16 + j)) = some ⟨74936429850, 78459804301,
    75247658050, 78947314178⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨789632110295, 822659129124, 790406386244, 825041341894⟩ := appendBlock
    (f := term 7) (n := 16) (k := 2) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨181458975942, 189721949544, 181914420632,
    190591010784⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨181458975942, 189721949544, 181914420632,
    190591010784⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨175742380769, 183908728055,
    176283803471, 184861535326⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨357201356711, 373630677599, 358198224103,
    375452546110⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨164791758460, 172769945885,
    165496536902, 173881570238⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨521993115171, 546400623484, 523694761005,
    549334116348⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨149275870022, 156983557623,
    150205194391, 158312767576⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨671268985193, 703384181107, 673899955396,
    707646883924⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 2 (fun j ↦ term 8 (16 + j)) = some ⟨67634916127, 71364770454,
    68197052447, 72123453233⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨738903901320, 774748951561, 742097007843, 779770337157⟩ := appendBlock
    (f := term 8) (n := 16) (k := 2) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨164494109957, 173299827744, 165548238647,
    174818376765⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨164494109957, 173299827744, 165548238647,
    174818376765⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨158551168733, 167204408598,
    159667129795, 168780019662⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨323045278690, 340504236342, 325215368442,
    343598396427⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨147184775814, 155546743028,
    148419776192, 157232007737⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨470230054504, 496050979370, 473635144634,
    500830404164⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨131094940974, 139050532990,
    132496182936, 140888348225⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨601324995478, 635101512360, 606131327570,
    641718752389⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 2 (fun j ↦ term 9 (16 + j)) = some ⟨58305115595, 62102248349,
    59078666734, 63087726863⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨659630111073, 697203760709, 665209994304, 704806479252⟩ := appendBlock
    (f := term 9) (n := 16) (k := 2) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨141248882290, 150312458728, 142876978853,
    152449879925⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨141248882290, 150312458728, 142876978853,
    152449879925⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨135707406179, 144558523548,
    137355973460, 146708047011⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨276956288469, 294870982276, 280232952313,
    299157926936⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨125053543948, 133505634428,
    126747877917, 135684877680⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨402009832417, 428376616704, 406980830230,
    434842804616⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨109842056171, 117751978332,
    111611871921, 119984206119⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨511851888588, 546128595036, 518592702151,
    554827010735⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 2 (fun j ↦ term 10 (16 + j)) = some ⟨47997478761, 51717846158,
    48919635585, 52861168711⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨559849367349, 597846441194, 567512337736, 607688179446⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 2) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨113593708818, 122559090624, 115699224776,
    125209740930⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨113593708818, 122559090624, 115699224776,
    125209740930⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨109122068125, 117824201264,
    111195383746, 120429680481⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨222715776943, 240383291888, 226894608522,
    245639421411⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨100365710263, 108580009824,
    102394095192, 111116289787⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨323081487206, 348963301712, 329288703714,
    356755711198⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨87357362185, 94922626273,
    89354184029, 97394572021⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨410438849391, 443885927985, 418642887743,
    454150283219⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 2 (fun j ↦ term 11 (16 + j)) = some ⟨37592778697, 41100603779,
    38588630511, 42319930540⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨448031628088, 484986531764, 457231518254, 496470213759⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 2) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨83676808514, 92120492464, 86090100438,
    95102206527⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨83676808514, 92120492464, 86090100438,
    95102206527⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨80837551838, 88995793696,
    83166236314, 91874586327⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨164514360352, 181116286160, 169256336752,
    186976792854⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨74906774721, 82538944647,
    77102215420, 85251086998⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨239421135073, 263655230807, 246358552172,
    272227879852⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨65362701718, 72301647775,
    67426308515, 74838522912⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨304783836791, 335956878582, 313784860687,
    347066402764⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 2 (fun j ↦ term 12 (16 + j)) = some ⟨14406767841, 16021259250,
    14906145748, 16631494690⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨319190604632, 351978137832, 328691006435, 363697897454⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 2) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨53596866043, 61035156243, 56078112564,
    64092085361⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨53596866043, 61035156243, 56078112564,
    64092085361⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨52845824429, 60030267294,
    55207590824, 62943829990⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨106442690472, 121065423537, 111285703388,
    127035915351⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨50543051696, 57251472836,
    52712468738, 59930288620⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨156985742168, 178316896373, 163998172126,
    186966203971⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨23532401228, 26654086203,
    24540612021, 27897478987⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨180518143396, 204970982576, 188538784147,
    214863682958⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 2 (fun j ↦ term 13 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨180518143396, 204970982576, 188538784147, 214863682958⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 2) part13_16 b13_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B018
