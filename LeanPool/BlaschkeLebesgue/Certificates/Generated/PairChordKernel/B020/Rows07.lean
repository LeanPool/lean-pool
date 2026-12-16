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

/-! Checked quadrature rows 7 through 13 of parameter rectangle B020. -/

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

private theorem b7_0 : sumRange 4 (term 7) = some ⟨205617409596, 212980564301, 206224038125,
    213924615133⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨205617409596, 212980564301, 206224038125,
    213924615133⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨200526568320, 207843332493,
    201224300173, 208878538739⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨406143977916, 420823896794, 407448338298,
    422803153872⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨190720364178, 197944342817,
    191591500252, 199152884254⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨596864342094, 618768239611, 599039838550,
    621956038126⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨176722798690, 183807740458,
    177833283889, 185255126985⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨773587140784, 802575980069, 776873122439,
    807211165111⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 2 (fun j ↦ term 7 (16 + j)) = some ⟨81996020654, 85472037610,
    82655794536, 86299829259⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨855583161438, 888048017679, 859528916975, 893510994370⟩ := appendBlock
    (f := term 7) (n := 16) (k := 2) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨197957043221, 206121885877, 199230605612,
    207790103349⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨197957043221, 206121885877, 199230605612,
    207790103349⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨192059935330, 200135893701,
    193415508810, 201884884041⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨390016978551, 406257779578, 392646114422,
    409674987390⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨180751776547, 188654128298,
    182262572456, 190555691872⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨570768755098, 594911907876, 574908686878,
    600230679262⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨164725662869, 172377243893,
    166448385015, 174486381847⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨735494417967, 767289151769, 741357071893,
    774717061109⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 2 (fun j ↦ term 8 (16 + j)) = some ⟨75126812263, 78837088744,
    76079423521, 79980653974⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨810621230230, 846126240513, 817436495414, 854697715083⟩ := appendBlock
    (f := term 8) (n := 16) (k := 2) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨182112536974, 190893260158, 184089750864,
    193322226378⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨182112536974, 190893260158, 184089750864,
    193322226378⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨175878628730, 184515019949,
    177908739845, 186993343476⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨357991165704, 375408280107, 361998490709,
    380315569854⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨163952916103, 172312970128,
    166084419017, 174885586524⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨521944081807, 547721250235, 528082909726,
    555201156378⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨147085144988, 155058268384,
    149356999696, 157760588726⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨669029226795, 702779518619, 677439909422,
    712961745104⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 2 (fun j ↦ term 9 (16 + j)) = some ⟨65953069751, 69766962610,
    67149835637, 71173883486⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨734982296546, 772546481229, 744589745059, 784135628590⟩ := appendBlock
    (f := term 9) (n := 16) (k := 2) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨159432538741, 168576233644, 162078658502,
    171728730551⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨159432538741, 168576233644, 162078658502,
    171728730551⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨153481269882, 162418246222,
    156131738445, 165568012946⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨312913808623, 330994479866, 318210396947,
    337296743497⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨142056777801, 150604911920,
    144722027753, 153755741929⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨454970586424, 481599391786, 462932424700,
    491052485426⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨125790712404, 133809218315,
    128487853290, 136972400579⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨580761298828, 615408610101, 591420277990,
    628024886005⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 2 (fun j ↦ term 10 (16 + j)) = some ⟨55540913002, 59320404043,
    56907211666, 60910867577⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨636302211830, 674729014144, 648327489656, 688935753582⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 2) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨131647484371, 140833075380, 134849757718,
    144591111832⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨131647484371, 140833075380, 134849757718,
    144591111832⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨126667371523, 135588248818,
    129811933472, 139276593400⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨258314855894, 276421324198, 264661691190,
    283867705232⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨116955140096, 125385405027,
    120006973136, 128958462502⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨375269995990, 401806729225, 384668664326,
    412826167734⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨102738879365, 110516204037,
    105694468586, 113962263228⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨478008875355, 512322933262, 490363132912,
    526788430962⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 2 (fun j ↦ term 11 (16 + j)) = some ⟨44747688240, 48359760130,
    46195061597, 50039022309⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨522756563595, 560682693392, 536558194509, 576827453271⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 2) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨100776185358, 109617116166, 104342080028,
    113779834845⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨100776185358, 109617116166, 104342080028,
    113779834845⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨97417769433, 105957393280,
    100862359357, 109980594055⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨198193954791, 215574509446, 205204439385,
    223760428900⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨90483435896, 98469700865,
    93727798181, 102259339244⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨288677390687, 314044210311, 298932237566,
    326019768144⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨79552198321, 86812835194,
    82577554820, 90339914101⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨368229589008, 400857045505, 381509792386,
    416359682245⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 2 (fun j ↦ term 12 (16 + j)) = some ⟨34442093567, 37769850444,
    35880507230, 39440998506⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨402671682575, 438626895949, 417390299616, 455800680751⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 2) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨68898343524, 76948658466, 72558250178,
    81234849851⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨68898343524, 76948658466, 72558250178,
    81234849851⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨67624372417, 75380711033,
    71115999039, 79473081772⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨136522715941, 152329369499, 143674249217,
    160707931623⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨64344237407, 71557957169,
    67556900843, 75325993987⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨200866953348, 223887326668, 211231150060,
    236033925610⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨57784324196, 64283302250,
    60690095216, 67687706165⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨258651277544, 288170628918, 271921245276,
    303721631775⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 2 (fun j ↦ term 13 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨258651277544, 288170628918, 271921245276, 303721631775⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 2) part13_16 b13_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B020
