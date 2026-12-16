/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B023.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 7 through 13 of parameter rectangle B023. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B023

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

private theorem b7_0 : sumRange 4 (term 7) = some ⟨227509302100, 234641125604, 229092653260,
    236525705036⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨227509302100, 234641125604, 229092653260,
    236525705036⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨222298318486, 229392598933,
    223973944490, 231370502170⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨449807620586, 464033724537, 453066597750,
    467896207206⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨212245318158, 219263842333,
    214096114716, 221418787134⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨662052938744, 683297566870, 667162712466,
    689314994340⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨197876104239, 204779573532,
    199967560923, 207177455133⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨859929042983, 888077140402, 867130273389,
    896492449473⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 2 (fun j ↦ term 7 (16 + j)) = some ⟨92394256816, 95790267572,
    93544501908, 97094559669⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨952323299799, 983867407974, 960674775297, 993587009142⟩ := appendBlock
    (f := term 7) (n := 16) (k := 2) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨222310021046, 230298280670, 224735366355,
    233084904676⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨222310021046, 230298280670, 224735366355,
    233084904676⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨216170538366, 224081687373,
    218675658099, 226948314759⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨438480559412, 454379968043, 443411024454,
    460033219435⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨204381647241, 212141397360,
    207036863196, 215158276587⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨642862206653, 666521365403, 650447887650,
    675191496022⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨187656393895, 195195646676,
    190514400485, 198414870713⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨830518600548, 861717012079, 840962288135,
    873606366735⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 2 (fun j ↦ term 8 (16 + j)) = some ⟨86275384763, 89942580392,
    87790604850, 91637881761⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨916793985311, 951659592471, 928752892985, 965244248496⟩ := appendBlock
    (f := term 8) (n := 16) (k := 2) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨208409150217, 217106319354, 211716666297,
    220838713541⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨208409150217, 217106319354, 211716666297,
    220838713541⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨201769002521, 210335145945,
    205120723777, 214110148796⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨410178152738, 427441465299, 416837390074,
    434948862337⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨189056301832, 197370617949,
    192491718187, 201225852806⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨599234454570, 624812083248, 609329108261,
    636174715143⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨171094376514, 179053916607,
    174643029633, 183016630700⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨770328831084, 803865999855, 783972137894,
    819191345843⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 2 (fun j ↦ term 9 (16 + j)) = some ⟨77468129850, 81288564473,
    79290111742, 83314581850⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨847796960934, 885154564328, 863262249636, 902505927693⟩ := appendBlock
    (f := term 9) (n := 16) (k := 2) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨186953679925, 196150609243, 191105757729,
    200793049907⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨186953679925, 196150609243, 191105757729,
    200793049907⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨180409103103, 189410812489,
    184546506560, 194033787658⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨367362783028, 385561421732, 375652264289,
    394826837565⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨167863921066, 176497363875,
    171978975838, 181088440682⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨535226704094, 562058785607, 547631240127,
    575915278247⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨150070778429, 158200321555,
    154164275783, 162755675256⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨685297482523, 720259107162, 701795515910,
    738670953503⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 2 (fun j ↦ term 10 (16 + j)) = some ⟨67016254250, 70861372530,
    69056257592, 73125634330⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨752313736773, 791120479692, 770851773502, 811796587833⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 2) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨159477530543, 168901364747, 164350879366,
    174330296692⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨159477530543, 168901364747, 164350879366,
    174330296692⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨153726364698, 162889223430,
    158508174581, 168216929817⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨313203895241, 331790588177, 322859053947,
    342547226509⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨142580689067, 151259203714,
    147205799359, 156411687678⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨455784584308, 483049791891, 470064853306,
    498958914187⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨126487784106, 134520251622,
    130928866853, 139462867400⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨582272368414, 617570043513, 600993720159,
    638421781587⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 2 (fun j ↦ term 11 (16 + j)) = some ⟨55841840796, 59583730665,
    57993620969, 61974809343⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨638114209210, 677153774178, 658987341128, 700396590930⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 2) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨127807337969, 137122852788, 133190147293,
    143123634326⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨127807337969, 137122852788, 133190147293,
    143123634326⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨123558918252, 132559958186,
    128767117331, 138369601640⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨251366256221, 269682810974, 261957264624,
    281493235966⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨115032422542, 123457117222,
    119942553987, 128938142346⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨366398678763, 393139928196, 381899818611,
    410431378312⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨101972889263, 109643915501,
    106535638611, 114737048949⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨468371568026, 502783843697, 488435457222,
    525168427261⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 2 (fun j ↦ term 12 (16 + j)) = some ⟨44743203315, 48265198755,
    46896661093, 50666743099⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨513114771341, 551049042452, 535332118315, 575835170360⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 2) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨93977257924, 102791369791, 99571193683,
    109059948986⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨93977257924, 102791369791, 99571193683,
    109059948986⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨91808901383, 100286201305,
    97157451727, 106283977666⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨185786159307, 203077571096, 196728645410,
    215343926652⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨86839770571, 94702679949,
    91772124729, 100238796722⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨272625929878, 297780251045, 288500770139,
    315582723374⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨78064602620, 85131000252,
    82517988113, 90130735549⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨350690532498, 382911251297, 371018758252,
    405713458923⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 2 (fun j ↦ term 13 (16 + j)) = some ⟨34402198251, 37607440037,
    36455536408, 39910833435⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨385092730749, 420518691334, 407474294660, 445624292358⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 2) part13_16 b13_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B023
