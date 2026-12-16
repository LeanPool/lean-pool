/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B019.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 6 of parameter rectangle B019. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B019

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨22293455485, 22777643413, 22113857660,
    22617423327⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨22293455485, 22777643413, 22113857660,
    22617423327⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨22257518033, 22741724424,
    22078005059, 22581590321⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨44550973518, 45519367837, 44191862719,
    45199013648⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨22190998306, 22675241597,
    22011654984, 22515279418⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨66741971824, 68194609434, 66203517703,
    67714293066⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨22093096717, 22577395300,
    21914007762, 22417690893⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨88835068541, 90772004734, 88117525465,
    90131983959⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 2 (fun j ↦ term 0 (16 + j)) = some ⟨10999716827, 11241892582,
    10910294172, 11162163832⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨99834785368, 102013897316, 99027819637, 101294147791⟩ := appendBlock
    (f := term 0) (n := 16) (k := 2) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨66112889561, 67572105593, 65602653100,
    67120591544⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨66112889561, 67572105593, 65602653100,
    67120591544⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨65984029547, 67443695470,
    65476007975, 66994425580⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨132096919108, 135015801063, 131078661075,
    134115017124⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨65739536103, 67200096503,
    65235933634, 66755304115⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨197836455211, 202215897566, 196314594709,
    200870321239⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨65377041880, 66838930801,
    64880041468, 66400827707⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨263213497091, 269054828367, 261194636177,
    267271148946⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 2 (fun j ↦ term 1 (16 + j)) = some ⟨32514745564, 33246319706,
    32269394922, 33030459336⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨295728242655, 302301148073, 293464031099, 300301608282⟩ := appendBlock
    (f := term 1) (n := 16) (k := 2) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨106450003260, 108901899305, 105691671450,
    108243333759⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨106450003260, 108901899305, 105691671450,
    108243333759⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨106037223678, 108490772908,
    105288466107, 107841904476⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨212487226938, 217392672213, 210980137557,
    216085238235⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨105236139756, 107692934971,
    104506404093, 107063332412⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨317723366694, 325085607184, 315486541650,
    323148570647⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨104046434656, 106507949606,
    103344918281, 105906927864⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨421769801350, 431593556790, 418831459931,
    429055498511⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 2 (fun j ↦ term 2 (16 + j)) = some ⟨51455616067, 52688557735,
    51118216634, 52401576537⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨473225417417, 484282114525, 469949676565, 481457075048⟩ := appendBlock
    (f := term 2) (n := 16) (k := 2) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨141242923229, 144709510029, 140363970748,
    143973974822⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨141242923229, 144709510029, 140363970748,
    143973974822⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨140278584182, 143748071523,
    139423265829, 143036456964⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨281521507411, 288457581552, 279787236577,
    287010431786⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨138395298539, 141870319810,
    137586647933, 141205937184⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨419916805950, 430327901362, 417373884510,
    428216368970⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨135612168379, 139094837559,
    134872043972, 138499805495⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨555528974329, 569422738921, 552245928482,
    566716174465⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 2 (fun j ↦ term 3 (16 + j)) = some ⟨66488111373, 68232776716,
    66150125431, 67967720568⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨622017085702, 637655515637, 618396053913, 634683895033⟩ := appendBlock
    (f := term 3) (n := 16) (k := 2) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨168786535600, 173283987747, 167945326777,
    172633036629⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨168786535600, 173283987747, 167945326777,
    172633036629⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨166990487069, 171489963462,
    166192637597, 170882842884⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨335777022669, 344773951209, 334137964374,
    343515879513⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨163484605986, 167987431136,
    162771704426, 167466173177⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨499261628655, 512761382345, 496909668800,
    510982052690⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨158342175743, 162848339352,
    157752390181, 162451501533⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨657603804398, 675609721697, 654662058981,
    673433554223⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 2 (fun j ↦ term 4 (16 + j)) = some ⟨76759208086, 79013044009,
    76521120390, 78872020180⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨734363012484, 754622765706, 731183179371, 752305574403⟩ := appendBlock
    (f := term 4) (n := 16) (k := 2) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨187836932383, 193363018718, 187205117977,
    192971641598⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨187836932383, 193363018718, 187205117977,
    192971641598⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨184989411145, 190511083932,
    184422718500, 190185391731⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨372826343528, 383874102650, 371627836477,
    383157033329⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨179450265453, 184961894080,
    179009995999, 184763687961⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨552276608981, 568835996730, 550637832476,
    567920721290⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨171397554368, 176891245794,
    171137737432, 176874932870⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨723674163349, 745727242524, 721775569908,
    744795654160⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 2 (fun j ↦ term 5 (16 + j)) = some ⟨81961500019, 84698346045,
    81913457762, 84772668437⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨805635663368, 830425588569, 803689027670, 829568322597⟩ := appendBlock
    (f := term 5) (n := 16) (k := 2) part5_16 b5_16
private theorem b6_0 : sumRange 4 (term 6) = some ⟨197680470514, 204201025656, 197423547567,
    204237693086⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨197680470514, 204201025656, 197423547567,
    204237693086⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨193689713111, 200189852316,
    193516078720, 200310192040⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨391370183625, 404390877972, 390939626287,
    404547885126⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨185965632922, 192423681527,
    185952122066, 192704799585⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨577335816547, 596814559499, 576891748353,
    597252684711⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨174845125113, 181237167285,
    175056462432, 181743848127⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨752180941660, 778051726784, 751948210785,
    778996532838⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 2 (fun j ↦ term 6 (16 + j)) = some ⟨82316549056, 85479598496,
    82522378232, 85833309806⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨834497490716, 863531325280, 834470589017, 864829842644⟩ := appendBlock
    (f := term 6) (n := 16) (k := 2) part6_16 b6_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B019
