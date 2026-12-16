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

/-! Checked quadrature rows 0 through 4 of parameter rectangle B025. -/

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨14021471174, 14472317674, 13983347934,
    14445812032⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨14021471174, 14472317674, 13983347934,
    14445812032⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨14013421031, 14464278149,
    13975320799, 14437796194⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨28034892205, 28936595823, 27958668733,
    28883608226⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨13998558924, 14449437274,
    13960504702, 14423002689⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨42033451129, 43386033097, 41919173435,
    43306610915⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨13976816777, 14427726962,
    13938831555, 14401363416⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨56010267906, 57813760059, 55858004990,
    57707974331⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 4 (fun j ↦ term 0 (16 + j)) = some ⟨13948094529, 14399047140,
    13910201283, 14372778291⟩ := by
  decide +kernel
private theorem part0_20 : sumRange 20 (term 0) = some ⟨69958362435, 72212807199, 69768206273,
    72080752622⟩ := appendBlock (f := term 0) (n := 16) (k := 4) part0_16 b0_16
private theorem b0_20 : sumRange 2 (fun j ↦ term 0 (20 + j)) = some ⟨6961059871, 7186555392,
    6942154913, 7173463864⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨76919422306, 79399362591, 76710361186, 79254216486⟩ := appendBlock (f
    := term 0) (n := 20) (k := 2) part0_20 b0_20
private theorem b1_0 : sumRange 4 (term 1) = some ⟨41786960168, 43146258205, 41684804736,
    43079515026⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨41786960168, 43146258205, 41684804736,
    43079515026⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨41757300036, 43116871496,
    41655752184, 43050754062⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨83544260204, 86263129701, 83340556920,
    86130269088⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨41701003547, 43061120816,
    41600669572, 42996253572⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨125245263751, 129324250517, 124941226492,
    129126522660⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨41617866787, 42978800175,
    41519350427, 42915804970⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨166863130538, 172303050692, 166460576919,
    172042327630⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 4 (fun j ↦ term 1 (16 + j)) = some ⟨41507601451, 42869618168,
    41411502608, 42809112967⟩ := by
  decide +kernel
private theorem part1_20 : sumRange 20 (term 1) = some ⟨208370731989, 215172668860, 207872079527,
    214851440597⟩ := appendBlock (f := term 1) (n := 16) (k := 4) part1_16 b1_16
private theorem b1_20 : sumRange 2 (fun j ↦ term 1 (20 + j)) = some ⟨20703855330, 21385352341,
    20656898591, 21356225232⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨229074587319, 236558021201, 228528978118, 236207665829⟩ := appendBlock
    (f := term 1) (n := 20) (k := 2) part1_20 b1_20
private theorem b2_0 : sumRange 4 (term 2) = some ⟨68323937024, 70611058131, 68193543419,
    70541537783⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨68323937024, 70611058131, 68193543419,
    70541537783⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨68226055531, 70514322748,
    68098351253, 70447574003⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨136549992555, 141125380879, 136291894672,
    140989111786⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨68035479060, 70326025978,
    67913137736, 70264804505⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨204585471615, 211451406857, 204205032408,
    211253916291⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨67752260205, 70046195505,
    67637924208, 69993225258⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨272337731820, 281497602362, 271842956616,
    281247141549⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 4 (fun j ↦ term 2 (16 + j)) = some ⟨67376433142, 69674828497,
    67272698339, 69632786226⟩ := by
  decide +kernel
private theorem part2_20 : sumRange 20 (term 2) = some ⟨339714164962, 351172430859, 339115654955,
    350879927775⟩ := appendBlock (f := term 2) (n := 16) (k := 4) part2_16 b2_16
private theorem b2_20 : sumRange 2 (fun j ↦ term 2 (20 + j)) = some ⟨33518397845, 34669589931,
    33471300726, 34653486650⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨373232562807, 385842020790, 372586955681, 385533414425⟩ := appendBlock
    (f := term 2) (n := 20) (k := 2) part2_20 b2_20
private theorem b3_0 : sumRange 4 (term 3) = some ⟨92865066940, 96109345580, 92763316288,
    96096665512⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨92865066940, 96109345580, 92763316288,
    96096665512⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨92628339795, 95875290636,
    92533477678, 95869717062⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨185493406735, 191984636216, 185296793966,
    191966382574⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨92163280411, 95415514798,
    92082117073, 95424074607⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨277656687146, 287400151014, 277378911039,
    287390457181⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨91471963326, 94731972215,
    91411153865, 94761534520⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨369128650472, 382132123229, 368790064904,
    382151991701⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 4 (fun j ↦ term 3 (16 + j)) = some ⟨90557460648, 93827557695,
    90523431027, 93884758516⟩ := by
  decide +kernel
private theorem part3_20 : sumRange 20 (term 3) = some ⟨459686111120, 475959680924, 459313495931,
    476036750217⟩ := appendBlock (f := term 3) (n := 16) (k := 4) part3_16 b3_16
private theorem b3_20 : sumRange 2 (fun j ↦ term 3 (20 + j)) = some ⟨44867059406, 46506552366,
    44862015211, 46547509620⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨504553170526, 522466233290, 504175511142, 522584259837⟩ := appendBlock
    (f := term 3) (n := 20) (k := 2) part3_20 b3_20
private theorem b4_0 : sumRange 4 (term 4) = some ⟨114715726903, 118952245515, 114716608360,
    119074137070⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨114715726903, 118952245515, 114716608360,
    119074137070⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨114255024382, 118495959930,
    114269222399, 118631608055⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨228970751285, 237448205445, 228985830759,
    237705745125⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨113347558699, 117597142797,
    113388141931, 117760051296⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨342318309984, 355045348242, 342373972690,
    355465796421⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨112001539088, 116263639386,
    112081087822, 116466813955⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨454319849072, 471308987628, 454455060512,
    471932610376⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 4 (fun j ↦ term 4 (16 + j)) = some ⟨110229192102, 114507146628,
    110359572348, 114762864053⟩ := by
  decide +kernel
private theorem part4_20 : sumRange 20 (term 4) = some ⟨564549041174, 585816134256, 564814632860,
    586695474429⟩ := appendBlock (f := term 4) (n := 16) (k := 4) part4_16 b4_16
private theorem b4_20 : sumRange 2 (fun j ↦ term 4 (20 + j)) = some ⟨54320873717, 56466658002,
    54408587522, 56617805310⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨618869914891, 642282792258, 619223220382, 643313279739⟩ := appendBlock
    (f := term 4) (n := 20) (k := 2) part4_20 b4_20

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B025
