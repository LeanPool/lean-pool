/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B021.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 6 of parameter rectangle B021. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B021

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨23260280822, 23724544640, 23118204787,
    23599400394⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨23260280822, 23724544640, 23118204787,
    23599400394⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨23225396530, 23689679747,
    23083407662, 23564623887⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨46485677352, 47414224387, 46201612449,
    47164024281⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨23160824403, 23625146396,
    23019009818, 23500267261⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨69646501755, 71039370783, 69220622267,
    70664291542⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨23065823236, 23530203336,
    22924269961, 23405589169⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨92712324991, 94569574119, 92144892228,
    94069880711⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 2 (fun j ↦ term 0 (16 + j)) = some ⟨11487488278, 11719706141,
    11416836789, 11657525960⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨104199813269, 106289280260, 103561729017, 105727406671⟩ := appendBlock
    (f := term 0) (n := 16) (k := 2) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨69012557144, 70412792567, 68616099844,
    70067786416⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨69012557144, 70412792567, 68616099844,
    70067786416⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨68886206130, 70286919031,
    68492023583, 69944219448⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨137898763274, 140699711598, 137108123427,
    140012005864⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨68646315960, 70047978705,
    68256671970, 69709881174⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨206545079234, 210747690303, 205364795397,
    209721887038⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨68290702493, 69693777263,
    67907839041, 69362555204⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨274835781727, 280441467566, 273272634438,
    279084442242⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 2 (fun j ↦ term 1 (16 + j)) = some ⟨33974938455, 34677145773,
    33786741450, 34514814787⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨308810720182, 315118613339, 307059375888, 313599257029⟩ := appendBlock
    (f := term 1) (n := 16) (k := 2) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨111319336011, 113675703389, 110754552196,
    113198802512⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨111319336011, 113675703389, 110754552196,
    113198802512⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨110912226634, 113270394245,
    110357269963, 112803457176⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨222231562645, 226946097634, 221111822159,
    226002259688⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨110121646450, 112483355892,
    109586214034, 112036214821⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨332353209095, 339429453526, 330698036193,
    338038474509⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨108947430979, 111314308189,
    108440962765, 110896534984⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨441300640074, 450743761715, 439138998958,
    448935009493⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 2 (fun j ↦ term 2 (16 + j)) = some ⟨53913562620, 55099402275,
    53674039701, 54904418212⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨495214202694, 505843163990, 492813038659, 503839427705⟩ := appendBlock
    (f := term 2) (n := 16) (k := 2) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨148128154902, 151467264829, 147527944142,
    150994374285⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨148128154902, 151467264829, 147527944142,
    150994374285⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨147172914874, 150515396086,
    146596934673, 150067067873⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨295301069776, 301982660915, 294124878815,
    301061442158⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨145306188158, 148655149817,
    144778051194, 148255320202⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨440607257934, 450637810732, 438902930009,
    449316762360⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨142546624978, 145904666052,
    142088734392, 145576045535⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨583153882912, 596542476784, 580991664401,
    594892807895⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 2 (fun j ↦ term 3 (16 + j)) = some ⟨69966221718, 71649264590,
    69770154560, 71518283173⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨653120104630, 668191741374, 650761818961, 666411091068⟩ := appendBlock
    (f := term 3) (n := 16) (k := 2) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨177723235698, 182068499273, 177252678786,
    181768530390⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨177723235698, 182068499273, 177252678786,
    181768530390⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨175935712284, 180284146332,
    175509515563, 180029122420⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨353658947982, 362352645605, 352762194349,
    361797652810⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨172443869612, 176797945562,
    172104567536, 176630959051⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨526102817594, 539150591167, 524866761885,
    538428611861⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨167319121111, 171679974247,
    167105720125, 171640536904⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨693421938705, 710830565414, 691972482010,
    710069148765⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 2 (fun j ↦ term 4 (16 + j)) = some ⟨81254689165, 83437515422,
    81206058821, 83476622511⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨774676627870, 794268080836, 773178540831, 793545771276⟩ := appendBlock
    (f := term 4) (n := 16) (k := 2) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨198825240374, 204184912001, 198663165926,
    204240984774⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨198825240374, 204184912001, 198663165926,
    204240984774⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨195974870536, 201332435874,
    195879165810, 201455678992⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨394800110910, 405517347875, 394542331736,
    405696663766⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨190425472661, 195777566249,
    190458559116, 196031136566⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨585225583571, 601294914124, 585000890852,
    601727800332⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨182351283222, 187692190178,
    182568063966, 188131600117⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨767576866793, 788987104302, 767568954818,
    789859400449⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 2 (fun j ↦ term 5 (16 + j)) = some ⟨87425499977, 90089130108,
    87617152863, 90393044919⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨855002366770, 879076234410, 855186107681, 880252445368⟩ := appendBlock
    (f := term 5) (n := 16) (k := 2) part5_16 b5_16
private theorem b6_0 : sumRange 4 (term 6) = some ⟨210658827845, 217013038752, 210977376292,
    217601599185⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨210658827845, 217013038752, 210977376292,
    217601599185⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨206635104687, 212972883760,
    207037928458, 213646533713⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨417293932532, 429985922512, 418015304750,
    431248132898⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨198839422555, 205142900356,
    199404111129, 205979917876⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨616133355087, 635128822868, 617419415879,
    637228050774⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨187605139402, 193853860541,
    188396735740, 194919740151⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨803738494489, 828982683409, 805816151619,
    832147790925⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 2 (fun j ↦ term 6 (16 + j)) = some ⟨88639746831, 91736306061,
    89136419386, 92370907806⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨892378241320, 920718989470, 894952571005, 924518698731⟩ := appendBlock
    (f := term 6) (n := 16) (k := 2) part6_16 b6_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B021
