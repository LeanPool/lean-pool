/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B035.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 7 through 13 of parameter rectangle B035. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B035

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

private theorem b7_0 : sumRange 4 (term 7) = some ⟨213965951986, 221579777873, 214735858379,
    222632293256⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨213965951986, 221579777873, 214735858379,
    222632293256⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨208929573501, 216500383163,
    209784030565, 217638089490⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨422895525487, 438080161036, 424519888944,
    440270382746⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨199218286211, 206702635858,
    200233653235, 208002346738⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨622113811698, 644782796894, 624753542179,
    648272729484⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨185341718897, 192695533185,
    186579133057, 194218499953⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨807455530595, 837478330079, 811332675236,
    842491229437⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 2 (fun j ↦ term 7 (16 + j)) = some ⟨86353181243, 89967230949,
    87068831900, 90826028177⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨893808711838, 927445561028, 898401507136, 933317257614⟩ := appendBlock
    (f := term 7) (n := 16) (k := 2) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨207831593401, 216325419136, 209263617701,
    218093321746⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨207831593401, 216325419136, 209263617701,
    218093321746⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨201938198479, 210346308190,
    203446339445, 212190095311⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨409769791880, 426671727326, 412709957146,
    430283417057⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨190625953236, 198866119232,
    192277967709, 200853082687⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨600395745116, 625537846558, 604987924855,
    631136499744⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨174580602994, 182576978454,
    176428616760, 184758375645⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨774976348110, 808114825012, 781416541615,
    815894875389⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 2 (fun j ↦ term 8 (16 + j)) = some ⟨80042660551, 83927978164,
    81050851761, 85101872758⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨855019008661, 892042803176, 862467393376, 900996748147⟩ := appendBlock
    (f := term 8) (n := 16) (k := 2) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨193363734169, 202566206540, 195498694661,
    205092405112⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨193363734169, 202566206540, 195498694661,
    205092405112⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨187048136207, 196107686579,
    189231633401, 198680408684⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨380411870376, 398673893119, 384730328062,
    403772813796⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨174958930676, 183744163281,
    177234999717, 186405260378⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨555370801052, 582418056400, 561965327779,
    590178074174⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨157866724758, 166266342644,
    160269945536, 169047953945⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨713237525810, 748684399044, 722235273315,
    759226028119⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 2 (fun j ↦ term 9 (16 + j)) = some ⟨71241172482, 75268196198,
    72497442769, 76710345402⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨784478698292, 823952595242, 794732716084, 835936373521⟩ := appendBlock
    (f := term 9) (n := 16) (k := 2) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨171768011610, 181440427714, 174580737084,
    184700130400⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨171768011610, 181440427714, 174580737084,
    184700130400⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨165622692350, 175085521497,
    168437174411, 178341985606⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨337390703960, 356525949211, 343017911495,
    363042116006⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨153835769022, 162903571747,
    156658897687, 166158838697⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨491226472982, 519429520958, 499676809182,
    529200954703⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨137086446120, 145614500655,
    139930682994, 148876509095⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨628312919102, 665044021613, 639607492176,
    678077463798⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 2 (fun j ↦ term 10 (16 + j)) = some ⟨60982954664, 65012063392,
    62417186105, 66648517198⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨689295873766, 730056085005, 702024678281, 744725980996⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 2) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨144627018819, 154461445690, 148019688997,
    158355068789⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨144627018819, 154461445690, 148019688997,
    158355068789⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨139332249830, 148891175889,
    142665428823, 152715884986⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨283959268649, 303352621579, 290685117820,
    311070953775⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨129043915926, 138091655156,
    132279065797, 141800419320⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨413003184575, 441444276735, 422964183617,
    452871373095⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨114115053967, 122481234961,
    117243043424, 126058056806⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨527118238542, 563925511696, 540207227041,
    578929429901⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 2 (fun j ↦ term 11 (16 + j)) = some ⟨50149752237, 54043575613,
    51677192133, 55784524546⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨577267990779, 617969087309, 591884419174, 634713954447⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 2) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨113812318707, 123433448024, 117612153416,
    127783946858⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨113812318707, 123433448024, 117612153416,
    127783946858⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨110038321762, 119334612831,
    113713202639, 123544715483⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨223850640469, 242768060855, 231325356055,
    251328662341⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨102395815046, 111096138168,
    105861542557, 115068650233⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨326246455515, 353864199023, 337186898612,
    366397312574⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨90531892536, 98451746729,
    93762607159, 102151749668⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨416778348051, 452315945752, 430949505771,
    468549062242⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 2 (fun j ↦ term 12 (16 + j)) = some ⟨39552385964, 43187229557,
    41085117365, 44938858994⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨456330734015, 495503175309, 472034623136, 513487921236⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 2) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨81352905614, 90323349418, 85313991839,
    94877784452⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨81352905614, 90323349418, 85313991839,
    94877784452⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨79608634896, 88242859984,
    83391062173, 92595584299⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨160961540510, 178566209402, 168705054012,
    187473368751⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨75486277116, 83504525505,
    78969799623, 87517239610⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨236447817626, 262070734907, 247674853635,
    274990608361⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨67878172659, 75093057988,
    71026628755, 78719022910⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨304325990285, 337163792895, 318701482390,
    353709631271⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 2 (fun j ↦ term 13 (16 + j)) = some ⟨29816461039, 33091360451,
    31273530568, 34766456645⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨334142451324, 370255153346, 349975012958, 388476087916⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 2) part13_16 b13_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B035
