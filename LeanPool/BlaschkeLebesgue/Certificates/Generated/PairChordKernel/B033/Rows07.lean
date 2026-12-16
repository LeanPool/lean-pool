/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B033.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 7 through 13 of parameter rectangle B033. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B033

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

private theorem b7_0 : sumRange 4 (term 7) = some ⟨198459195057, 206243883356, 198629271903,
    206719521845⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨198459195057, 206243883356, 198629271903,
    206719521845⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨193511450265, 201246442270,
    193765770938, 201806312745⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨391970645322, 407490325626, 392395042841,
    408525834590⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨183981486737, 191617168310,
    184396421828, 192337479986⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨575952132059, 599107493936, 576791464669,
    600863314576⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨170377143818, 177864209096,
    171014419721, 178806256121⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨746329275877, 776971703032, 747805884390,
    779669570697⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 2 (fun j ↦ term 7 (16 + j)) = some ⟨79001292751, 82673885797,
    79417368064, 83241891430⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨825330568628, 859645588829, 827223252454, 862911462127⟩ := appendBlock
    (f := term 7) (n := 16) (k := 2) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨190630941157, 199251452640, 191359819409,
    200336913956⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨190630941157, 199251452640, 191359819409,
    200336913956⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨184912675685, 193438679841,
    185719554257, 194600961762⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨375543616842, 392690132481, 377079373666,
    394937875718⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨173948720082, 182290209179,
    174903577800, 183597963705⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨549492336924, 574980341660, 551982951466,
    578535839423⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨158406432816, 166481565785,
    159564192131, 167988141225⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨707898769740, 741461907445, 711547143597,
    746523980648⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 2 (fun j ↦ term 8 (16 + j)) = some ⟨72183534210, 76098489749,
    72850239582, 76937505318⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨780082303950, 817560397194, 784397383179, 823461485966⟩ := appendBlock
    (f := term 8) (n := 16) (k := 2) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨174856799135, 184111965529, 176184862537,
    185847193327⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨174856799135, 184111965529, 176184862537,
    185847193327⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨168831533382, 177934043557,
    170214014355, 179720443304⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨343688332517, 362046009086, 346398876892,
    365567636631⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨157303945794, 166114223541,
    158790858738, 167998555820⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨500992278311, 528160232627, 505189735630,
    533566192451⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨140991066788, 149392261737,
    142623062151, 151411948691⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨641983345099, 677552494364, 647812797781,
    684978141142⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 2 (fun j ↦ term 9 (16 + j)) = some ⟨63152616521, 67170713379,
    64031886525, 68239199811⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨705135961620, 744723207743, 711844684306, 753217340953⟩ := appendBlock
    (f := term 9) (n := 16) (k := 2) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨152485486166, 162102574562, 154391224107,
    164463455725⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨152485486166, 162102574562, 154391224107,
    164463455725⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨146759566360, 156159093351,
    148679186580, 158527453130⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨299245052526, 318261667913, 303070410687,
    322990908855⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨135762861820, 144753116526,
    137714701728, 147141290842⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨435007914346, 463014784439, 440785112415,
    470132199697⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨120093398070, 128526144988,
    122100077258, 130951500629⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨555101312416, 591540929427, 562885189673,
    601083700326⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 2 (fun j ↦ term 10 (16 + j)) = some ⟨52952588448, 56927092616,
    53983396383, 58159240920⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨608053900864, 648468022043, 616868586056, 659242941246⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 2) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨125241621352, 134875254043, 127635773195,
    137767372315⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨125241621352, 134875254043, 127635773195,
    137767372315⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨120483520878, 129840190512,
    122839075663, 132682958353⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨245725142230, 264715444555, 250474848858,
    270450330668⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨111197140115, 120040285339,
    113494090656, 122804201779⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨356922282345, 384755729894, 363968939514,
    393254532447⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨97567399328, 105726712945,
    99811106972, 108409785183⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨454489681673, 490482442839, 463780046486,
    501664317630⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 2 (fun j ↦ term 11 (16 + j)) = some ⟨42425580937, 46215406860,
    43534348491, 47531880700⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨496915262610, 536697849699, 507314394977, 549196198330⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 2) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨95133172776, 104368236703, 97857033896,
    107624888466⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨95133172776, 104368236703, 97857033896,
    107624888466⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨91968920199, 100891444553,
    94600023020, 104039089016⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨187102092975, 205259681256, 192457056916,
    211663977482⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨85401396930, 93749316475,
    87882350904, 96717072698⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨272503489905, 299008997731, 280339407820,
    308381050180⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨75020526475, 82613791603,
    77343716005, 85384926240⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨347524016380, 381622789334, 357683123825,
    393765976420⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 2 (fun j ↦ term 12 (16 + j)) = some ⟨32423899978, 35905414224,
    33535083713, 37224397350⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨379947916358, 417528203558, 391218207538, 430990373770⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 2) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨64207338208, 72565504772, 67034975310,
    75949744093⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨64207338208, 72565504772, 67034975310,
    75949744093⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨63073392785, 71131467158,
    65768051199, 74360073048⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨127280730993, 143696971930, 132803026509,
    150309817141⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨60081773690, 67584271388,
    62558722709, 70554932975⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨187362504683, 211281243318, 195361749218,
    220864750116⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨53966288457, 60733962702,
    56209810242, 63420885869⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨241328793140, 272015206020, 251571559460,
    284285635985⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 2 (fun j ↦ term 13 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨241328793140, 272015206020, 251571559460, 284285635985⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 2) part13_16 b13_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B033
