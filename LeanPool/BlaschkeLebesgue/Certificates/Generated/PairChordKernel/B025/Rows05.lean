/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B025.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 5 through 9 of parameter rectangle B025. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B025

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

private theorem b5_0 : sumRange 4 (term 5) = some ⟨133278471230, 138542565227, 133467864239,
    138889561369⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨133278471230, 138542565227, 133467864239,
    138889561369⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨132506084454, 137775577868,
    132716957658, 138144801676⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨265784555684, 276318143095, 266184821897,
    277034363045⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨130984801709, 136264677741,
    131238044985, 136677752708⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨396769357393, 412582820836, 397422866882,
    413712115753⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨128736233521, 134030665235,
    129051581958, 134508032457⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨525505590914, 546613486071, 526474448840,
    548220148210⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 4 (fun j ↦ term 5 (16 + j)) = some ⟨125791510860, 131103510239,
    126187030249, 131663900352⟩ := by
  decide +kernel
private theorem part5_20 : sumRange 20 (term 5) = some ⟨651297101774, 677716996310, 652661479089,
    679884048562⟩ := appendBlock (f := term 5) (n := 16) (k := 4) part5_16 b5_16
private theorem b5_20 : sumRange 2 (fun j ↦ term 5 (20 + j)) = some ⟨61584576163, 64247714553,
    61817478158, 64564314652⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨712881677937, 741964710863, 714478957247, 744448363214⟩ := appendBlock
    (f := term 5) (n := 20) (k := 2) part5_20 b5_20
private theorem b6_0 : sumRange 4 (term 6) = some ⟨148073221871, 154394069489, 148542758075,
    155063238449⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨148073221871, 154394069489, 148542758075,
    155063238449⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨146911746421, 153236722332,
    147411559862, 153937285710⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨294984968292, 307630791821, 295954317937,
    309000524159⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨144626546414, 150959041156,
    145185769299, 151721215633⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨439611514706, 458589832977, 441140087236,
    460721739792⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨141263367076, 147605350854,
    141908909281, 148457066129⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨580874881782, 606195183831, 583048996517,
    609178805921⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 4 (fun j ↦ term 6 (16 + j)) = some ⟨136888217935, 143239663028,
    137643819194, 144205583573⟩ := by
  decide +kernel
private theorem part6_20 : sumRange 20 (term 6) = some ⟨717763099717, 749434846859, 720692815711,
    753384389494⟩ := appendBlock (f := term 6) (n := 16) (k := 4) part6_16 b6_16
private theorem b6_20 : sumRange 2 (fun j ↦ term 6 (20 + j)) = some ⟨66509541445, 69688147026,
    66934972756, 70220548833⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨784272641162, 819122993885, 787627788467, 823604938327⟩ := appendBlock
    (f := term 6) (n := 20) (k := 2) part6_20 b6_20
private theorem b7_0 : sumRange 4 (term 7) = some ⟨158747722899, 166141435533, 159588091705,
    167229521844⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨158747722899, 166141435533, 159588091705,
    167229521844⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨157142786606, 164535244621,
    158021243557, 165662916207⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨315890509505, 330676680154, 317609335262,
    332892438051⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨153993580064, 161382484304,
    154946330672, 162587377240⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨469884089569, 492059164458, 472555665934,
    495479815291⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨149380907879, 156761975133,
    150440534120, 158077971847⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨619264997448, 648821139591, 622996200054,
    653557787138⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 4 (fun j ↦ term 7 (16 + j)) = some ⟨143420610302, 150786830718,
    144614597339, 152242529093⟩ := by
  decide +kernel
private theorem part7_20 : sumRange 20 (term 7) = some ⟨762685607750, 799607970309, 767610797393,
    805800316231⟩ := appendBlock (f := term 7) (n := 16) (k := 4) part7_16 b7_16
private theorem b7_20 : sumRange 2 (fun j ↦ term 7 (20 + j)) = some ⟨69093705919, 72768188721,
    69747998757, 73555624176⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨831779313669, 872376159030, 837358796150, 879355940407⟩ := appendBlock
    (f := term 7) (n := 20) (k := 2) part7_20 b7_20
private theorem b8_0 : sumRange 4 (term 8) = some ⟨165098432686, 173561079940, 166392512868,
    175157434420⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨165098432686, 173561079940, 166392512868,
    175157434420⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨163031351959, 171481267266,
    164368389264, 173122379440⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨328129784645, 345042347206, 330760902132,
    348279813860⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨158985603241, 167408948965,
    160405890667, 169136792996⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨487115387886, 512451296171, 491166792799,
    517416606856⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨153089769426, 161470645316,
    154628512660, 163321878211⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨640205157312, 673921941487, 645795305459,
    680738485067⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 4 (fun j ↦ term 8 (16 + j)) = some ⟨145526571170, 153846333227,
    147211915958, 155850228636⟩ := by
  decide +kernel
private theorem part8_20 : sumRange 20 (term 8) = some ⟨785731728482, 827768274714, 793007221417,
    836588713703⟩ := appendBlock (f := term 8) (n := 16) (k := 4) part8_16 b8_16
private theorem b8_20 : sumRange 2 (fun j ↦ term 8 (20 + j)) = some ⟨69466983810, 73597284184,
    70371145918, 74663240605⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨855198712292, 901365558898, 863378367335, 911251954308⟩ := appendBlock
    (f := term 8) (n := 20) (k := 2) part8_20 b8_20
private theorem b9_0 : sumRange 4 (term 9) = some ⟨167064197671, 176565188147, 168880388723,
    178744862169⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨167064197671, 176565188147, 168880388723,
    178744862169⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨164559433435, 174028333262,
    166418470388, 176252755102⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨331623631106, 350593521409, 335298859111,
    354997617271⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨159671473739, 169075638804,
    161612986059, 171386149521⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨491295104845, 519669160213, 496911845170,
    526383766792⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨152582571253, 161888371421,
    154640080173, 164319844446⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨643877676098, 681557531634, 651551925343,
    690703611238⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 4 (fun j ↦ term 9 (16 + j)) = some ⟨143550079033, 152722691839,
    145748711640, 155301116603⟩ := by
  decide +kernel
private theorem part9_20 : sumRange 20 (term 9) = some ⟨787427755131, 834280223473, 797300636983,
    846004727841⟩ := appendBlock (f := term 9) (n := 16) (k := 4) part9_16 b9_16
private theorem b9_20 : sumRange 2 (fun j ↦ term 9 (20 + j)) = some ⟨67865430116, 72390599629,
    69022842282, 73740207891⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨855293185247, 906670823102, 866323479265, 919744935732⟩ := appendBlock
    (f := term 9) (n := 20) (k := 2) part9_20 b9_20

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B025
