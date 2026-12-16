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

/-! Checked quadrature rows 7 through 13 of parameter rectangle B032. -/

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

private theorem b7_0 : sumRange 4 (term 7) = some ⟨190582610755, 198448596407, 190436235026,
    198618673251⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨190582610755, 198448596407, 190436235026,
    198618673251⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨185683823093, 193496723368,
    185622041718, 193751044043⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨376266433848, 391945319775, 376058276744,
    392369717294⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨176253566378, 183960647686,
    176353229196, 184375582777⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨552520000226, 575905967461, 552411505940,
    576745300071⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨162799242687, 170348574975,
    163122786995, 170985850877⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨715319242913, 746254542436, 715534292935,
    747731150948⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 2 (fun j ↦ term 7 (16 + j)) = some ⟨75282248727, 78981904856,
    75542336972, 79397980169⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨790601491640, 825236447292, 791076629907, 827129131117⟩ := appendBlock
    (f := term 7) (n := 16) (k := 2) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨181943621319, 190620211472, 182306621129,
    191349089723⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨181943621319, 190620211472, 182306621129,
    191349089723⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨176319652708, 184897384562,
    176762310034, 185704263133⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨358263274027, 375517596034, 359068931163,
    377053352856⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨165542094060, 173927127397,
    166136145667, 174881985114⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨523805368087, 549444723431, 525205076830,
    551935337970⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨150265933060, 158373506246,
    151068222933, 159531265560⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨674071301147, 707818229677, 676273299763,
    711466603530⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 2 (fun j ↦ term 8 (16 + j)) = some ⟨68234803400, 72161204187,
    68726422749, 72827909558⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨742306104547, 779979433864, 744999722512, 784294513088⟩ := appendBlock
    (f := term 8) (n := 16) (k := 2) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨165577397833, 174847535951, 166492016832,
    176175599354⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨165577397833, 174847535951, 166492016832,
    176175599354⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨159703962934, 168816852801,
    160676838632, 170199333773⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨325281360767, 343664388752, 327168855464,
    346374933127⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨148468408334, 157280639878,
    149553319602, 158767552824⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨473749769101, 500945028630, 476722175066,
    505142485951⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨132561844719, 140954010010,
    133803037943, 142586005374⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨606311613820, 641899038640, 610525213009,
    647728491325⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 2 (fun j ↦ term 9 (16 + j)) = some ⟨59119385510, 63128445639,
    59808504615, 64007715643⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨665430999330, 705027484279, 670333717624, 711736206968⟩ := appendBlock
    (f := term 9) (n := 16) (k := 2) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨142905344936, 152478246008, 144354332653,
    154383983951⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨142905344936, 152478246008, 144354332653,
    154383983951⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨137393532260, 146745605811,
    138863432230, 148665226029⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨280298877196, 299223851819, 283217764883,
    303049209980⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨126799588479, 135736588242,
    128315245748, 137688428150⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨407098465675, 434960440061, 411533010631,
    440737638130⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨111681682616, 120054016816,
    113271278586, 122060696004⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨518780148291, 555014456877, 524804289217,
    562798334134⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 2 (fun j ↦ term 10 (16 + j)) = some ⟨48974648174, 52916181299,
    49805490671, 53946989235⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨567754796465, 607930638176, 574609779888, 616745323369⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 2) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨115726356388, 125236872542, 117627476327,
    127631024386⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨115726356388, 125236872542, 117627476327,
    127631024386⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨111233998806, 120468295541,
    113107764685, 122823850326⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨226960355194, 245705168083, 230735241012,
    250454874712⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨102447896595, 111170091190,
    104284152380, 113467041731⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨329408251789, 356875259273, 335019393392,
    363921916443⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨89451696272, 97492084264,
    91263311981, 99735791908⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨418859948061, 454367343537, 426282705373,
    463657708351⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 2 (fun j ↦ term 11 (16 + j)) = some ⟨38647740755, 42379040784,
    39552807604, 43487808338⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨457507688816, 496746384321, 465835512977, 507145516689⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 2) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨86116700476, 95128806565, 88321285108,
    97852667685⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨86116700476, 95128806565, 88321285108,
    97852667685⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨83226656267, 91935006283,
    85354803762, 94566109105⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨169343356743, 187063812848, 173676088870,
    192418776790⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨77182204892, 85331076470,
    79190017085, 87812030446⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨246525561635, 272394889318, 252866105955,
    280230807236⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨67528260891, 74940475287,
    69417152757, 77263664818⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨314053822526, 347335364605, 322283258712,
    357494472054⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 2 (fun j ↦ term 12 (16 + j)) = some ⟨14935673235, 16661022177,
    15393027484, 17220267083⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨328989495761, 363996386782, 337676286196, 374714739137⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 2) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨56133970101, 64147942896, 58429253668,
    66975579998⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨56133970101, 64147942896, 58429253668,
    66975579998⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨55274471628, 63010710794,
    57458672484, 65705369207⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨111408441729, 127158653690, 115887926152,
    132680949205⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨52795373695, 60013193578,
    54800726479, 62490142596⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨164203815424, 187171847268, 170688652631,
    195171091801⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨36235230081, 41200363738,
    37616169031, 42903392400⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨200439045505, 228372211006, 208304821662,
    238074484201⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 2 (fun j ↦ term 13 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨200439045505, 228372211006, 208304821662, 238074484201⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 2) part13_16 b13_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B032
