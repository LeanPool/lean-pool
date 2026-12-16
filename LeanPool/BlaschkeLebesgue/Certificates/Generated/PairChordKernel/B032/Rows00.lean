/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B032.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 6 of parameter rectangle B032. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B032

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨21602108606, 22117066569, 21415120483,
    21947879262⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨21602108606, 22117066569, 21415120483,
    21947879262⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨21566641488, 22081618499,
    21379729167, 21912507976⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨43168750094, 44198685068, 42794849650,
    43860387238⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨21501000439, 22016015520,
    21314239678, 21847058527⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨64669750533, 66214700588, 64109089328,
    65707445765⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨21404388950, 21919461078,
    21217855433, 21750734276⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨86074139483, 88134161666, 85326944761,
    87458180041⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 2 (fun j ↦ term 0 (16 + j)) = some ⟨10655976499, 10913539866,
    10562818574, 10829286712⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨96730115982, 99047701532, 95889763335, 98287466753⟩ := appendBlock (f
    := term 0) (n := 16) (k := 2) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨64056398959, 65608040992, 63520964459,
    65126521213⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨64056398959, 65608040992, 63520964459,
    65126521213⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨63929962591, 65482067649,
    63396508040, 65002553143⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨127986361550, 131090108641, 126917472499,
    130129074356⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨63690172413, 65243197970,
    63160668377, 64767684506⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨191676533963, 196333306611, 190078140876,
    194896758862⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨63334661565, 64889054060,
    62811059924, 64419518461⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨255011195528, 261222360671, 252889200800,
    259316277323⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 2 (fun j ↦ term 1 (16 + j)) = some ⟨31496890476, 32274734490,
    31237905650, 32042818685⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨286508086004, 293497095161, 284127106450, 291359096008⟩ := appendBlock
    (f := term 1) (n := 16) (k := 2) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨103093093144, 105699273010, 102283065093,
    104980747842⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨103093093144, 105699273010, 102283065093,
    104980747842⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨102689136098, 105297006335,
    101887678323, 104587157402⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨205782229242, 210996279345, 204170743416,
    209567905244⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨101905409708, 104516597543,
    101120981158, 103823988224⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨307687638950, 315512876888, 305291724574,
    313391893468⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨100741530919, 103357539097,
    99982370394, 102690509557⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨408429169869, 418870415985, 405274094968,
    416082403025⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 2 (fun j ↦ term 2 (16 + j)) = some ⟨49815448757, 51125681720,
    49447832716, 50804278555⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨458244618626, 469996097705, 454721927684, 466886681580⟩ := appendBlock
    (f := term 2) (n := 16) (k := 2) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨136691201483, 140373798257, 135720831856,
    139534771205⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨136691201483, 140373798257, 135720831856,
    139534771205⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨135748782306, 139434292971,
    134799615987, 138616714840⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨272439983789, 279808091228, 270520447843,
    278151486045⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨133908704709, 137599764418,
    133001416312, 136824547779⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨406348688498, 417407855646, 403521864155,
    414976033824⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨131189509728, 134888211732,
    130343739067, 134175219225⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨537538198226, 552296067378, 533865603222,
    549151253049⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 2 (fun j ↦ term 3 (16 + j)) = some ⟨64307027867, 66159692493,
    63912951178, 65832333502⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨601845226093, 618455759871, 597778554400, 614983586551⟩ := appendBlock
    (f := term 3) (n := 16) (k := 2) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨163183289404, 167957370763, 162194938813,
    167142933496⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨163183289404, 167957370763, 162194938813,
    167142933496⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨161430213297, 166206127964,
    160480897117, 165431124416⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨324613502701, 334163498727, 322675835930,
    332574057912⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨158008830451, 162787684464,
    157136021580, 162089962936⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨482622333152, 496951183191, 479811857510,
    494664020848⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨152990410613, 157771922903,
    152228564822, 157186267792⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨635612743765, 654723106094, 632040422332,
    651850288640⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 2 (fun j ↦ term 4 (16 + j)) = some ⟨74141450322, 76532601640,
    73811766803, 76291511942⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨709754194087, 731255707734, 705852189135, 728141800582⟩ := appendBlock
    (f := term 4) (n := 16) (k := 2) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨181358876299, 187219342518, 180507600496,
    186587366031⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨181358876299, 187219342518, 180507600496,
    186587366031⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨178583326475, 184438616372,
    177790987197, 183866041202⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨359942202774, 371657958890, 358298587693,
    370453407233⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨173185357149, 179029039357,
    172507513437, 178571834642⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨533127559923, 550686998247, 530806101130,
    549025241875⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨165337841466, 171161152524,
    164823620074, 170868749907⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨698465401389, 721848150771, 695629721204,
    719893991782⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 2 (fun j ↦ term 5 (16 + j)) = some ⟨79026497830, 81926944641,
    78843718640, 81855573089⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨777491899219, 803775095412, 774473439844, 801749564871⟩ := appendBlock
    (f := term 5) (n := 16) (k := 2) part5_16 b5_16
private theorem b6_0 : sumRange 4 (term 6) = some ⟨190533599552, 197440816706, 189970117707,
    197144448808⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨190533599552, 197440816706, 189970117707,
    197144448808⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨186650249908, 193535159989,
    186162775837, 193315082625⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨377183849460, 390975976695, 376132893544,
    390459531433⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨179134869938, 185973899093,
    178793681091, 185900575802⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨556318719398, 576949875788, 554926574635,
    576360107235⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨168314728756, 175082051924,
    168179341368, 175215003763⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨724633448154, 752031927712, 723105916003,
    751575110998⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 2 (fun j ↦ term 6 (16 + j)) = some ⟨79189327063, 82537282251,
    79213507807, 82695746232⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨803822775217, 834569209963, 802319423810, 834270857230⟩ := appendBlock
    (f := term 6) (n := 16) (k := 2) part6_16 b6_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B032
