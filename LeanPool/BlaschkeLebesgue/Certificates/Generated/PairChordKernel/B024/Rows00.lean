/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B024.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 4 of parameter rectangle B024. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B024

open FixedPoint

-- Use the direct evaluator for the kernel-checked block sums in this file.
@[instance_reducible] private def replayBlockDecision
    (count row : ℕ) (column : ℕ → ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (fun j ↦ term row (column j)) = some result) :=
  directSumDecision 52 24 masks params
    (directCell_eq 52 24 masks params) count row column result

@[instance_reducible] private def replayPrefixDecision (count row : ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (term row) = some result) :=
  replayBlockDecision count row id result

attribute [local instance] replayPrefixDecision replayBlockDecision

private theorem b0_0 : sumRange 4 (term 0) = some ⟨10448803768, 10811870995, 10408545930,
    10782442942⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨10448803768, 10811870995, 10408545930,
    10782442942⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨10444308977, 10807381791,
    10404063300, 10777966257⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨20893112745, 21619252786, 20812609230,
    21560409199⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨10436019423, 10799103412,
    10395798067, 10769712911⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨31329132168, 32418356198, 31208407297,
    32330122110⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨10423906965, 10787007710,
    10383722085, 10757654757⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨41753039133, 43205363908, 41592129382,
    43087776867⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 4 (fun j ↦ term 0 (16 + j)) = some ⟨10407930261, 10771053339,
    10367794005, 10741750438⟩ := by
  decide +kernel
private theorem part0_20 : sumRange 20 (term 0) = some ⟨52160969394, 53976417247, 51959923387,
    53829527305⟩ := appendBlock (f := term 0) (n := 16) (k := 4) part0_16 b0_16
private theorem b0_20 : sumRange 4 (fun j ↦ term 0 (20 + j)) = some ⟨10388034710, 10751185692,
    10347959218, 10721945341⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨62549004104, 64727602939, 62307882605, 64551472646⟩ := appendBlock (f
    := term 0) (n := 20) (k := 4) part0_20 b0_20
private theorem b1_0 : sumRange 4 (term 1) = some ⟨31165925705, 32259248640, 31052710616,
    32178871778⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨31165925705, 32259248640, 31052710616,
    32178871778⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨31149497009, 32242964458,
    31036604176, 32162919377⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨62315422714, 64502213098, 62089314792,
    64341791155⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨31118352066, 32212108130,
    31006103259, 32132726115⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨93433774780, 96714321228, 93095418051,
    96474517270⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨31072402335, 32166590281,
    30961118350, 32088201628⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨124506177115, 128880911509, 124056536401,
    128562718898⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 4 (fun j ↦ term 1 (16 + j)) = some ⟨31011531802, 32106293647,
    30901531978, 32029227174⟩ := by
  decide +kernel
private theorem part1_20 : sumRange 20 (term 1) = some ⟨155517708917, 160987205156, 154958068379,
    160591946072⟩ := appendBlock (f := term 1) (n := 16) (k := 4) part1_16 b1_16
private theorem b1_20 : sumRange 4 (fun j ↦ term 1 (20 + j)) = some ⟨30935572609, 32031048721,
    30827174353, 31955631278⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨186453281526, 193018253877, 185785242732, 192547577350⟩ := appendBlock
    (f := term 1) (n := 20) (k := 4) part1_20 b1_20
private theorem b2_0 : sumRange 4 (term 2) = some ⟨51074789442, 52910210767, 50910840552,
    52802146026⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨51074789442, 52910210767, 50910840552,
    52802146026⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨51020505503, 52856538265,
    50857993076, 52749952998⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨102095294945, 105766749032, 101768833628,
    105552099024⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨50914825988, 52752076561,
    50755180481, 52648444136⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨153010120933, 158518825593, 152524014109,
    158200543160⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨50757776888, 52596841565,
    50602416800, 52497623172⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨203767897821, 211115667158, 203126430909,
    210698166332⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 4 (fun j ↦ term 2 (16 + j)) = some ⟨50549368386, 52390828432,
    50399694370, 52297467112⟩ := by
  decide +kernel
private theorem part2_20 : sumRange 20 (term 2) = some ⟨254317266207, 263506495590, 253526125279,
    262995633444⟩ := appendBlock (f := term 2) (n := 16) (k := 4) part2_16 b2_16
private theorem b2_20 : sumRange 4 (fun j ↦ term 2 (20 + j)) = some ⟨50289665394, 52134082237,
    50147054504, 52047997005⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨304606931601, 315640577827, 303673179783, 315043630449⟩ := appendBlock
    (f := term 2) (n := 20) (k := 4) part2_20 b2_20
private theorem b3_0 : sumRange 4 (term 3) = some ⟨69666422166, 72261973804, 69487297208,
    72163477418⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨69666422166, 72261973804, 69487297208,
    72163477418⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨69534508607, 72131509369,
    69359103782, 72036846611⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨139200930773, 144393483173, 138846400990,
    144200324029⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨69275191919, 71875065992,
    69107197089, 71788039644⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨208476122692, 216268549165, 207953598079,
    215988363673⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨68889318801, 71493440904,
    68732363684, 71417792455⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨277365441493, 287761990069, 276685961763,
    287406156128⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 4 (fun j ↦ term 3 (16 + j)) = some ⟨68378180156, 70987851792,
    68235805266, 70927231799⟩ := by
  decide +kernel
private theorem part3_20 : sumRange 20 (term 3) = some ⟨345743621649, 358749841861, 344921767029,
    358333387927⟩ := appendBlock (f := term 3) (n := 16) (k := 4) part3_16 b3_16
private theorem b3_20 : sumRange 4 (fun j ↦ term 3 (20 + j)) = some ⟨67743366858, 70359793738,
    67618995629, 70317733370⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨413486988507, 429109635599, 412540762658, 428651121297⟩ := appendBlock
    (f := term 3) (n := 20) (k := 4) part3_20 b3_20
private theorem b4_0 : sumRange 4 (term 4) = some ⟨86474064033, 89851514889, 86326517882,
    89811654616⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨86474064033, 89851514889, 86326517882,
    89811654616⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨86215552876, 89595468330,
    86075311727, 89563141175⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨172689616909, 179446983219, 172401829609,
    179374795791⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨85705655428, 89090422637,
    85579926876, 89073062257⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨258395272337, 268537405856, 257981756485,
    268447858048⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨84947768276, 88339621567,
    84843567236, 88344464818⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨343343040613, 356877027423, 342825323721,
    356792322866⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 4 (fun j ↦ term 4 (16 + j)) = some ⟨83946976217, 87347925706,
    83871033824, 87381919500⟩ := by
  decide +kernel
private theorem part4_20 : sumRange 20 (term 4) = some ⟨427290016830, 444224953129, 426696357545,
    444174242366⟩ := appendBlock (f := term 4) (n := 16) (k := 4) part4_16 b4_16
private theorem b4_20 : sumRange 4 (fun j ↦ term 4 (20 + j)) = some ⟨82709920633, 86121686693,
    82668599236, 86191400944⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨509999937463, 530346639822, 509364956781, 530365643310⟩ := appendBlock
    (f := term 4) (n := 20) (k := 4) part4_20 b4_20

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B024
