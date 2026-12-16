/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B020.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 6 of parameter rectangle B020. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B020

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨22781902948, 23256071797, 22621682861,
    23113995764⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨22781902948, 23256071797, 22621682861,
    23113995764⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨22746495271, 23220683062,
    22586361170, 23078694192⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨45528398219, 46476754859, 45208044031,
    46192689956⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨22680955351, 23155180999,
    22520993173, 23013366414⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨68209353570, 69631935858, 67729037204,
    69206056370⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨22584513372, 23058795752,
    22424808965, 22917242475⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨90793866942, 92690731610, 90153846169,
    92123298845⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 2 (fun j ↦ term 0 (16 + j)) = some ⟨11246134060, 11483302404,
    11166405311, 11412650914⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨102040001002, 104174034014, 101320251480, 103535949759⟩ := appendBlock
    (f := term 0) (n := 16) (k := 2) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨67577565731, 69007132510, 67126051681,
    68610675210⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨67577565731, 69007132510, 67126051681,
    68610675210⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨67449959407, 68879990168,
    67000689519, 68485807622⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨135027525138, 137887122678, 134126741200,
    137096482832⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨67207764679, 68638718194,
    66762972291, 68249074204⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨202235289817, 206525840872, 200889713491,
    205345557036⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨66848707730, 68281032408,
    66410604636, 67898168955⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨269083997547, 274806873280, 267300318127,
    273243725991⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 2 (fun j ↦ term 1 (16 + j)) = some ⟨33252259248, 33969071824,
    33036398878, 33780874818⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨302336256795, 308775945104, 300336717005, 307024600809⟩ := appendBlock
    (f := term 1) (n := 16) (k := 2) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨108908676196, 111312584522, 108250110651,
    110747800710⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨108908676196, 111312584522, 108250110651,
    110747800710⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨108498704492, 110904340986,
    107849836058, 110349384314⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨217407380688, 222216925508, 216099946709,
    221097185024⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨107702814890, 110111848212,
    107073212332, 109576415797⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨325110195578, 332328773720, 323173159041,
    330673600821⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨106520769315, 108934750772,
    105919747573, 108428282557⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨431630964893, 441263524492, 429092906614,
    439101883378⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 2 (fun j ↦ term 2 (16 + j)) = some ⟨52696468348, 53905753798,
    52409487150, 53666230881⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨484327433241, 495169278290, 481502393764, 492768114259⟩ := appendBlock
    (f := term 2) (n := 16) (k := 2) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨144717526149, 148120152537, 143981990943,
    147519941780⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨144717526149, 148120152537, 143981990943,
    147519941780⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨143757632214, 147163398717,
    143046017655, 146587418517⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨288475158363, 295283551254, 287028008598,
    294107360297⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨141882411043, 145294193104,
    141218028417, 144766056139⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨430357569406, 440577744358, 428246037015,
    438873416436⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨139110741537, 142530899737,
    138515709473, 142073009151⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨569468310943, 583108644095, 566761746488,
    580946425587⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 2 (fun j ↦ term 3 (16 + j)) = some ⟨68242685532, 69956447105,
    67977629385, 69760379948⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨637710996475, 653065091200, 634739375873, 650706805535⟩ := appendBlock
    (f := term 3) (n := 16) (k := 2) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨173292991566, 177714227057, 172642040447,
    177243670145⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨173292991566, 177714227057, 172642040447,
    177243670145⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨171500936265, 175924778041,
    170893815687, 175498581319⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨344793927831, 353639005098, 343535856134,
    352742251464⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨168001527266, 172429881969,
    167480269309, 172090579893⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨512795455097, 526068887067, 511016125443,
    524832831357⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨162867120319, 167300558602,
    162470282500, 167087157615⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨675662575416, 693369445669, 673486407943,
    691919988972⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 2 (fun j ↦ term 4 (16 + j)) = some ⟨79024805484, 81243113533,
    78883781655, 81194483190⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨754687380900, 774612559202, 752370189598, 773114472162⟩ := appendBlock
    (f := term 4) (n := 16) (k := 2) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨193372617359, 198815607795, 192981240238,
    198653533348⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨193372617359, 198815607795, 192981240238,
    198653533348⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨190523117049, 195962862417,
    190197424849, 195867157689⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨383895734408, 394778470212, 383178665087,
    394520691037⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨184977736313, 190409752457,
    184779530193, 190442838914⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨568873470721, 585188222669, 567958195280,
    584963529951⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨176912646984, 182330141945,
    176896334061, 182546922688⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨745786117705, 767518364614, 744854529341,
    767510452639⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 2 (fun j ↦ term 5 (16 + j)) = some ⟨84711846417, 87412200704,
    84786168810, 87603853589⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨830497964122, 854930565318, 829640698151, 855114306228⟩ := appendBlock
    (f := term 5) (n := 16) (k := 2) part5_16 b5_16
private theorem b6_0 : sumRange 4 (term 6) = some ⟨204210944590, 210648845193, 204247612019,
    210967393638⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨204210944590, 210648845193, 204247612019,
    210967393638⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨200202737930, 206622233411,
    200323077654, 207025057183⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨404413682520, 417271078604, 404570689673,
    417992450821⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨192440950010, 198822284655,
    192722068066, 199386973228⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨596854632530, 616093363259, 597292757739,
    617379424049⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨181260825107, 187581825189,
    181767505951, 188373421528⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨778115457637, 803675188448, 779060263690,
    805752845577⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 2 (fun j ↦ term 6 (16 + j)) = some ⟨85494881456, 88625014785,
    85848592766, 89121687339⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨863610339093, 892300203233, 864908856456, 894874532916⟩ := appendBlock
    (f := term 6) (n := 16) (k := 2) part6_16 b6_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B020
