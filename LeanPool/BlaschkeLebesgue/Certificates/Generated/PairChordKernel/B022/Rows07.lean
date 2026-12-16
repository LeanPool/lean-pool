/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B022.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 7 through 13 of parameter rectangle B022. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B022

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

private theorem b7_0 : sumRange 4 (term 7) = some ⟨220288348407, 227499334840, 221558086847,
    229082686001⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨220288348407, 227499334840, 221558086847,
    229082686001⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨215114545985, 222285072865,
    216475833315, 223960698868⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨435402894392, 449784407705, 438033920162,
    453043384869⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨205138250063, 212227401155,
    206673466731, 214078197712⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨640541144455, 662011808860, 644707386893,
    667121582581⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨190885310732, 197851479539,
    192659816265, 199942936221⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨831426455187, 859863288399, 837367203158,
    867064518802⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 2 (fun j ↦ term 7 (16 + j)) = some ⟨88954685325, 92378492488,
    89946034280, 93528737579⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨920381140512, 952241780887, 927313237438, 960593256381⟩ := appendBlock
    (f := term 7) (n := 16) (k := 2) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨214249885344, 222300649247, 216302237640,
    224725994556⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨214249885344, 222300649247, 216302237640,
    224725994556⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨208187549164, 216157268446,
    210319930285, 218662388178⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨422437434508, 438457917693, 426622167925,
    443388382734⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨196551627204, 204362517180,
    198834875022, 207017733136⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨618989061712, 642820434873, 625457042947,
    650406115870⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨180049821656, 187630063112,
    182537600186, 190488069704⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨799038883368, 830450497985, 807994643133,
    840894185574⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 2 (fun j ↦ term 8 (16 + j)) = some ⟨82573887827, 86257180464,
    83905095513, 87772400551⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨881612771195, 916707678449, 891899738646, 928666586125⟩ := appendBlock
    (f := term 8) (n := 16) (k := 2) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨199669278501, 208400036354, 202542010782,
    211707552435⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨199669278501, 208400036354, 202542010782,
    211707552435⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨193160304314, 201755482443,
    196079493260, 205107203699⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨392829582815, 410155518797, 398621504042,
    416814756134⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨180702064580, 189037012298,
    183709640292, 192472428654⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨573531647395, 599192531095, 582331144334,
    609287184788⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨163095608132, 171064724055,
    166223837500, 174613377175⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨736627255527, 770257255150, 748554981834,
    783900561963⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 2 (fun j ↦ term 9 (16 + j)) = some ⟨73627324315, 77447947841,
    75242799197, 79269929733⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨810254579842, 847705202991, 823797781031, 863170491696⟩ := appendBlock
    (f := term 9) (n := 16) (k := 2) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨177759119380, 186946669197, 181414092650,
    191098747001⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨177759119380, 186946669197, 181414092650,
    191098747001⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨171408783807, 180396946194,
    175054672180, 184534349650⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨349167903187, 367343615391, 356468764830,
    375633096651⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨159231763050, 167844181436,
    162866311627, 171959236208⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨508399666237, 535187796827, 519335076457,
    547592332859⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨141939002356, 150038126893,
    145568049931, 154131624246⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨650338668593, 685225923720, 664903126388,
    701723957105⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 2 (fun j ↦ term 10 (16 + j)) = some ⟨63168804199, 66995001172,
    64984026036, 69035004514⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨713507472792, 752220924892, 729887152424, 770758961619⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 2) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨150117261939, 159473216164, 154433007035,
    164346564984⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨150117261939, 159473216164, 154433007035,
    164346564984⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨144623045856, 153716074211,
    148857790898, 158497884095⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨294740307795, 313189290375, 303290797933,
    322844449079⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨133953463867, 142558812133,
    138051538998, 147183922426⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨428693771662, 455748102508, 441342336931,
    470028371505⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨118490337371, 126445801913,
    122432075979, 130886884659⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨547184109033, 582193904421, 563774412910,
    600915256164⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 2 (fun j ↦ term 11 (16 + j)) = some ⟨52100879992, 55802918992,
    54015170286, 57954699165⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨599284989025, 637996823413, 617789583196, 658869955329⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 2) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨118633671829, 127806219101, 123402939918,
    133189028426⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨118633671829, 127806219101, 123402939918,
    133189028426⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨114687407670, 123548591391,
    119299326983, 128756790468⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨233321079499, 251354810492, 242702266901,
    261945818894⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨106711152973, 115001482310,
    111056787019, 119911613755⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨340032232472, 366356292802, 353759053920,
    381857432649⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨94360646193, 101904140014,
    98400795363, 106466889364⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨434392878665, 468260432816, 452159849283,
    488324322013⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 2 (fun j ↦ term 12 (16 + j)) = some ⟨41244080833, 44705044940,
    43153828803, 46858502718⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨475636959498, 512965477756, 495313678086, 535182824731⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 2) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨85371924945, 93950839291, 90303964446,
    99544775050⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨85371924945, 93950839291, 90303964446,
    99544775050⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨83502779733, 91757055403,
    88215189851, 97105605747⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨168874704678, 185707894694, 178519154297,
    196650380797⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨79121425357, 86781800915,
    83463576765, 91714155071⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨247996130035, 272489695609, 261982731062,
    288364535868⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨71112780870, 78000174129,
    75033734430, 82453559623⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨319108910905, 350489869738, 337016465492,
    370818095491⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 2 (fun j ↦ term 13 (16 + j)) = some ⟨31243219439, 34367551074,
    33053513560, 36420889231⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨350352130344, 384857420812, 370069979052, 407238984722⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 2) part13_16 b13_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B022
