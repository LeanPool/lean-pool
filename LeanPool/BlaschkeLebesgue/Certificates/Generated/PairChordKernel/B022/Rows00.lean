/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B022.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 6 of parameter rectangle B022. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B022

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨23728703611, 24183173356, 23603559365,
    24073769265⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨23728703611, 24183173356, 23603559365,
    24073769265⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨23694336418, 24148826000,
    23569280558, 24039511552⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨47423040029, 48331999356, 47172839923,
    48113280817⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨23630720272, 24085249504,
    23505841137, 23976114298⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨71053760301, 72417248860, 70678681060,
    72089395115⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨23537141477, 23991730130,
    23412527311, 23882863665⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨94590901778, 96408978990, 94091208371,
    95972258780⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 2 (fun j ↦ term 0 (16 + j)) = some ⟨11723837264, 11951160035,
    11661657083, 11896855511⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨106314739042, 108360139025, 105752865454, 107869114291⟩ := appendBlock
    (f := term 0) (n := 16) (k := 2) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨70418180959, 71789394765, 70073174810,
    71492292150⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨70418180959, 71789394765, 70073174810,
    71492292150⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨70293086644, 71664790852,
    69950387060, 71370027731⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨140711267603, 143454185617, 140023561870,
    142862319881⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨70055506283, 71428186273,
    69717408753, 71138090941⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨210766773886, 214882371890, 209740970623,
    214000410822⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨69703341832, 71077472977,
    69372119773, 70794351429⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨280470115718, 285959844867, 279113090396,
    284794762251⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 2 (fun j ↦ term 1 (16 + j)) = some ⟨34682940780, 35370695151,
    34520609793, 35232461376⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨315153056498, 321330540018, 313633700189, 320027223627⟩ := appendBlock
    (f := term 1) (n := 16) (k := 2) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨113682427782, 115991691214, 113205526905,
    115596857702⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨113682427782, 115991691214, 113205526905,
    115596857702⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨113278232917, 115589365813,
    112811295847, 115204638900⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨226960660699, 231581057027, 226016822752,
    230801496602⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨112493072606, 114807886659,
    112045931537, 114443239843⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨339453733305, 346388943686, 338062754289,
    345244736445⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨111326851075, 113647044008,
    110909077869, 113312187478⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨450780584380, 460035987694, 448971832158,
    458556923923⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 2 (fun j ↦ term 2 (16 + j)) = some ⟨55107111558, 56269711311,
    54912127495, 56116386044⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨505887695938, 516305699005, 503883959653, 514673309967⟩ := appendBlock
    (f := term 2) (n := 16) (k := 2) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨151475250800, 154751282854, 151002360254,
    154397795446⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨151475250800, 154751282854, 151002360254,
    154397795446⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨150524866160, 153804492478,
    150076537948, 153475919557⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨302000116960, 308555775332, 301078898202,
    307873715003⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨148667049071, 151953604394,
    148267219456, 151674226545⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨450667166031, 460509379726, 449346117658,
    459547941548⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨145920212079, 149216525761,
    145591591562, 149009382222⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨596587378110, 609725905487, 594937709220,
    608557323770⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 2 (fun j ↦ term 3 (16 + j)) = some ⟨71658908447, 73311415907,
    71527927030, 73241654046⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨668246286557, 683037321394, 666465636250, 681798977816⟩ := appendBlock
    (f := term 3) (n := 16) (k := 2) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨182077508995, 186347053337, 181777540111,
    186207925493⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨182077508995, 186347053337, 181777540111,
    186207925493⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨180295039943, 184568301434,
    180040016030, 184474755233⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨362372548938, 370915354771, 361817556141,
    370682680726⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨176811825461, 181091823292,
    176644838949, 181087561569⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨539184374399, 552007178063, 538462395090,
    551770242295⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨171698323459, 175986741498,
    171658886119, 176111834726⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨710882697858, 727993919561, 710121281209,
    727882077021⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 2 (fun j ↦ term 4 (16 + j)) = some ⟨83448931603, 85596327502,
    83488038692, 85718531607⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨794331629461, 813590247063, 793609319901, 813600608628⟩ := appendBlock
    (f := term 4) (n := 16) (k := 2) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨204194573429, 209470736525, 204250646204,
    209733788410⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨204194573429, 209470736525, 204250646204,
    209733788410⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨201344416324, 206619582447,
    201467659443, 206950715398⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨405538989753, 416090318972, 405718305647,
    416684503808⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨195793145690, 201065040495,
    196046716008, 201528256425⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨601332135443, 617155359467, 601765021655,
    618212760233⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨187713078798, 192977040522,
    188152488737, 193628569668⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨789045214241, 810132399989, 789917510392,
    811841329901⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 2 (fun j ↦ term 5 (16 + j)) = some ⟨90102234739, 92728925598,
    90406149550, 93140003733⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨879147448980, 902861325587, 880323659942, 904981333634⟩ := appendBlock
    (f := term 5) (n := 16) (k := 2) part5_16 b5_16
private theorem b6_0 : sumRange 4 (term 6) = some ⟨217023079119, 223292638591, 217611639552,
    224139200604⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨217023079119, 223292638591, 217611639552,
    224139200604⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨212985737961, 219240800715,
    213659387915, 220173469391⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨430008817080, 442533439306, 431271027467,
    444312669995⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨205159910139, 211384459608,
    205996927660, 212482399319⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨635168727219, 653917898914, 637267955127,
    656795069314⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨193876886424, 200052160911,
    194942766034, 201381504978⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨829045613643, 853970059825, 832210721161,
    858176574292⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 2 (fun j ↦ term 6 (16 + j)) = some ⟨91750815063, 94813175625,
    92385416809, 95580571930⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨920796428706, 948783235450, 924596137970, 953757146222⟩ := appendBlock
    (f := term 6) (n := 16) (k := 2) part6_16 b6_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B022
