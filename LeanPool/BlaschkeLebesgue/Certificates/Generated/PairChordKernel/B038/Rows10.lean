/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B038.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 10 through 14 of parameter rectangle B038. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B038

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

private theorem b10_0 : sumRange 4 (term 10) = some ⟨155990491394, 167122428399, 157650287108,
    169182728581⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨155990491394, 167122428399, 157650287108,
    169182728581⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨153224691539, 164289614637,
    154918350193, 166384965419⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨309215182933, 331412043036, 312568637301,
    335567694000⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨147842234905, 158774521862,
    149600869297, 160936997353⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨457057417838, 490186564898, 462169506598,
    496504691353⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨140068676850, 150805342050,
    141918152162, 153061352631⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨597126094688, 640991906948, 604087658760,
    649566043984⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 4 (fun j ↦ term 10 (16 + j)) = some ⟨130221494192, 140703200343,
    132180420832, 143071359177⟩ := by
  decide +kernel
private theorem part10_20 : sumRange 20 (term 10) = some ⟨727347588880, 781695107291, 736268079592,
    792637403161⟩ := appendBlock (f := term 10) (n := 16) (k := 4) part10_16 b10_16
private theorem b10_20 : sumRange 2 (fun j ↦ term 10 (20 + j)) = some ⟨60874181353, 66002075001,
    61898179985, 67231539493⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨788221770233, 847697182292, 798166259577, 859868942654⟩ :=
    appendBlock (f := term 10) (n := 20) (k := 2) part10_20 b10_20
private theorem b11_0 : sumRange 4 (term 11) = some ⟨149282034779, 161309906358, 151422114486,
    163916541211⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨149282034779, 161309906358, 151422114486,
    163916541211⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨146299751770, 158220293006,
    148461687920, 160849126167⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨295581786549, 319530199364, 299883802406,
    324765667378⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨140506161398, 152216951604,
    142710059690, 154888164169⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨436087947947, 471747150968, 442593862096,
    479653831547⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨132159923767, 143567543295,
    134422385060, 146297338315⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨568247871714, 615314694263, 577016247156,
    625951169862⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 4 (fun j ↦ term 11 (16 + j)) = some ⟨121626019608, 132648790648,
    123958474864, 135447619984⟩ := by
  decide +kernel
private theorem part11_20 : sumRange 20 (term 11) = some ⟨689873891322, 747963484911, 700974722020,
    761398789846⟩ := appendBlock (f := term 11) (n := 16) (k := 4) part11_16 b11_16
private theorem b11_20 : sumRange 2 (fun j ↦ term 11 (20 + j)) = some ⟨56298791224, 61643887768,
    57493078944, 63070535502⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨746172682546, 809607372679, 758467800964, 824469325348⟩ :=
    appendBlock (f := term 11) (n := 20) (k := 2) part11_20 b11_20
private theorem b12_0 : sumRange 4 (term 12) = some ⟨139006303670, 151769855963, 141621395024,
    154921881659⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨139006303670, 151769855963, 141621395024,
    154921881659⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨135974421826, 148581953071,
    138592264963, 151735495185⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨274980725496, 300351809034, 280213659987,
    306657376844⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨130085920449, 142391908560,
    132709859897, 145548840324⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨405066645945, 442743717594, 412923519884,
    452206217168⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨121600976166, 133478765948,
    124234873908, 136641084029⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨526667622111, 576222483542, 537158393792,
    588847301197⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 4 (fun j ↦ term 12 (16 + j)) = some ⟨110893140492, 122239844219,
    113540356565, 125408611740⟩ := by
  decide +kernel
private theorem part12_20 : sumRange 20 (term 12) = some ⟨637560762603, 698462327761, 650698750357,
    714255912937⟩ := appendBlock (f := term 12) (n := 16) (k := 4) part12_16 b12_16
private theorem b12_20 : sumRange 2 (fun j ↦ term 12 (20 + j)) = some ⟨50859193418, 56308109403,
    52188293908, 57894591259⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨688419956021, 754770437164, 702887044265, 772150504196⟩ :=
    appendBlock (f := term 12) (n := 20) (k := 2) part12_20 b12_20
private theorem b13_0 : sumRange 4 (term 13) = some ⟨125644327851, 138936715058, 128700672802,
    142603705175⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨125644327851, 138936715058, 128700672802,
    142603705175⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨122762848669, 135845233303,
    125796400307, 139485668134⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨248407176520, 274781948361, 254497073109,
    282089373309⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨117151704570, 129832272239,
    120144213203, 133424080454⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨365558881090, 404614220600, 374641286312,
    415513453763⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨109024662001, 121143722112,
    111965043986, 124671944106⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨474583543091, 525757942712, 486606330298,
    540185397869⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 4 (fun j ↦ term 13 (16 + j)) = some ⟨98704197937, 110141337466,
    101588310946, 113597993975⟩ := by
  decide +kernel
private theorem part13_20 : sumRange 20 (term 13) = some ⟨573287741028, 635899280178, 588194641244,
    653783391844⟩ := appendBlock (f := term 13) (n := 16) (k := 4) part13_16 b13_16
private theorem b13_20 : sumRange 2 (fun j ↦ term 13 (20 + j)) = some ⟨44911359803, 50347509585,
    46332298100, 52047832340⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨618199100831, 686246789763, 634526939344, 705831224184⟩ :=
    appendBlock (f := term 13) (n := 20) (k := 2) part13_20 b13_20
private theorem b14_0 : sumRange 4 (term 14) = some ⟨109773188225, 123340445807, 113207036537,
    127460714961⟩ := by
  decide +kernel
private theorem part14_4 : sumRange 4 (term 14) = some ⟨109773188225, 123340445807, 113207036537,
    127460714961⟩ := b14_0
private theorem b14_4 : sumRange 4 (fun j ↦ term 14 (4 + j)) = some ⟨107260804824, 120563873913,
    110641690115, 124623725271⟩ := by
  decide +kernel
private theorem part14_8 : sumRange 8 (term 14) = some ⟨217033993049, 243904319720, 223848726652,
    252084440232⟩ := appendBlock (f := term 14) (n := 4) (k := 4) part14_4 b14_4
private theorem b14_8 : sumRange 4 (fun j ↦ term 14 (8 + j)) = some ⟨102327353211, 115129441004,
    105612392588, 119078905718⟩ := by
  decide +kernel
private theorem part14_12 : sumRange 12 (term 14) = some ⟨319361346260, 359033760724, 329461119240,
    371163345950⟩ := appendBlock (f := term 14) (n := 8) (k := 4) part14_8 b14_8
private theorem b14_12 : sumRange 4 (fun j ↦ term 14 (12 + j)) = some ⟨95075253126, 107187221098,
    98237860412, 110993335518⟩ := by
  decide +kernel
private theorem part14_16 : sumRange 16 (term 14) = some ⟨414436599386, 466220981822, 427698979652,
    482156681468⟩ := appendBlock (f := term 14) (n := 12) (k := 4) part14_12 b14_12
private theorem b14_16 : sumRange 4 (fun j ↦ term 14 (16 + j)) = some ⟨85711424471, 97000888900,
    88741805456, 100648459418⟩ := by
  decide +kernel
private theorem part14_20 : sumRange 20 (term 14) = some ⟨500148023857, 563221870722, 516440785108,
    582805140886⟩ := appendBlock (f := term 14) (n := 16) (k := 4) part14_16 b14_16
private theorem b14_20 : sumRange 2 (fun j ↦ term 14 (20 + j)) = some ⟨38758648731, 44068833326,
    40224763602, 45832295182⟩ := by
  decide +kernel
theorem row14 : row 14 = some ⟨538906672588, 607290704048, 556665548710, 628637436068⟩ :=
    appendBlock (f := term 14) (n := 20) (k := 2) part14_20 b14_20

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B038
