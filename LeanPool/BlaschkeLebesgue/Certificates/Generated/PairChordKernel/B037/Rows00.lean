/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B037.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 6 of parameter rectangle B037. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B037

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨24086388489, 24545740566, 23976546514,
    24447876831⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨24086388489, 24545740566, 23976546514,
    24447876831⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨24053659606, 24513033229,
    23943898757, 24415251789⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨48140048095, 49058773795, 47920445271,
    48863128620⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨23993082133, 24452498825,
    23883483494, 24354881931⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨72133130228, 73511272620, 71803928765,
    73218010551⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨23904005971, 24363487214,
    23794650542, 24266117034⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨96037136199, 97874759834, 95598579307,
    97484127585⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 2 (fun j ↦ term 0 (16 + j)) = some ⟨11909440293, 12139211816,
    11854879061, 12090644887⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨107946576492, 110013971650, 107453458368, 109574772472⟩ := appendBlock
    (f := term 0) (n := 16) (k := 2) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨71510026130, 72896932166, 71208910073,
    72632402313⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨71510026130, 72896932166, 71208910073,
    72632402313⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨71390205524, 72777648272,
    71091208126, 72515267924⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨142900231654, 145674580438, 142300118199,
    145147670237⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨71162570358, 72551081487,
    70867800355, 72292990147⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨214062802012, 218225661925, 213167918554,
    217440660384⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨70825216690, 72215317822,
    70536763059, 71963635067⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨284888018702, 290440979747, 283704681613,
    289404295451⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 2 (fun j ↦ term 1 (16 + j)) = some ⟨35251030292, 35946836163,
    35109817131, 35824052514⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨320139048994, 326387815910, 318814498744, 325228347965⟩ := appendBlock
    (f := term 1) (n := 16) (k := 2) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨115619999033, 117958918738, 115209853446,
    117611889588⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨115619999033, 117958918738, 115209853446,
    117611889588⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨115231260053, 117572264128,
    114830280158, 117234536857⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨230851259086, 235531182866, 230040133604,
    234846426445⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨114475814466, 116820928981,
    114093047858, 116501686278⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨345327073552, 352352111847, 344133181462,
    351348112723⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨113353661863, 115704797798,
    112997922455, 115412986487⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨458680735415, 468056909645, 457131103917,
    466761099210⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 2 (fun j ↦ term 2 (16 + j)) = some ⟨56141565118, 57319943498,
    55976493709, 57187028374⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨514822300533, 525376853143, 513107597626, 523948127584⟩ := appendBlock
    (f := term 2) (n := 16) (k := 2) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨154426226904, 157751186219, 154034467852,
    157452169101⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨154426226904, 157751186219, 154034467852,
    157452169101⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨153508946819, 156838086495,
    153139834392, 156562061694⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨307935173723, 314589272714, 307174302244,
    314014230795⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨151714936784, 155052172834,
    151390553814, 154821562831⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨459650110507, 469641445548, 458564856058,
    468835793626⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨149061554051, 152410287107,
    148802878872, 152246397829⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨608711664558, 622051732655, 607367734930,
    621082191455⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 2 (fun j ↦ term 3 (16 + j)) = some ⟨73273535415, 74953078946,
    73174968684, 74902382617⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨681985199973, 697004811601, 680542703614, 695984574072⟩ := appendBlock
    (f := term 3) (n := 16) (k := 2) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨186241155138, 190586395148, 186026867829,
    190498577086⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨186241155138, 190586395148, 186026867829,
    190498577086⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨184513758834, 188863930909,
    184341043011, 188818337333⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨370754913972, 379450326057, 370367910840,
    379316914419⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨181135976485, 185495290614,
    181044726793, 185532447739⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨551890890457, 564945616671, 551412637633,
    564849362158⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨176174243702, 180545525701,
    176201110900, 180702673372⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨728065134159, 745491142372, 727613748533,
    745552035530⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 2 (fun j ↦ term 4 (16 + j)) = some ⟨85756773626, 87947269059,
    85824727500, 88081233271⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨813821907785, 833438411431, 813438476033, 833633268801⟩ := appendBlock
    (f := term 4) (n := 16) (k := 2) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨209771006747, 215159308716, 209907884598,
    215461253492⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨209771006747, 215159308716, 209907884598,
    215461253492⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨206994955425, 212384355722,
    207194224679, 212749692821⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨416765962172, 427543664438, 417102109277,
    428210946313⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨201583776923, 206974014303,
    201904170085, 207462420014⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨618349739095, 634517678741, 619006279362,
    635673366327⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨193701433308, 199089696772,
    194194706058, 199753759072⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨812051172403, 833607375513, 813200985420,
    835427125399⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 2 (fun j ↦ term 5 (16 + j)) = some ⟨93184699598, 95876291263,
    93509754630, 96287999913⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨905235872001, 929483666776, 906710740050, 931715125312⟩ := appendBlock
    (f := term 5) (n := 16) (k := 2) part5_16 b5_16
private theorem b6_0 : sumRange 4 (term 6) = some ⟨224180782322, 230610664779, 224838074006,
    231476950279⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨224180782322, 230610664779, 224838074006,
    231476950279⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨220223472378, 226641966344,
    220960238401, 227588993111⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨444404254700, 457252631123, 445798312407,
    459065943390⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨212545226397, 218939210756,
    213434667650, 220041324285⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨656949481097, 676191841879, 659232980057,
    679107267675⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨201462986634, 207816188025,
    202566517081, 209135713832⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨858412467731, 884008029904, 861799497138,
    888242981507⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 2 (fun j ↦ term 6 (16 + j)) = some ⟨95630547835, 98785682413,
    96277513850, 99542090933⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨954043015566, 982793712317, 958077010988, 987785072440⟩ := appendBlock
    (f := term 6) (n := 16) (k := 2) part6_16 b6_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B037
