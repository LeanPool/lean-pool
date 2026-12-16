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

/-! Checked quadrature rows 10 through 14 of parameter rectangle B024. -/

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

private theorem b10_0 : sumRange 4 (term 10) = some ⟨132180743759, 140453716701, 133421914342,
    142036947121⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨132180743759, 140453716701, 133421914342,
    142036947121⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨130408305477, 138652373221,
    131678597795, 140265623560⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨262589049236, 279106089922, 265100512137,
    282302570681⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨126939124285, 135125318651,
    128265827866, 136796669762⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨389528173521, 414231408573, 393366340003,
    419099240443⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨121886989805, 129986252100,
    123293884405, 131740072703⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨511415163326, 544217660673, 516660224408,
    550839313146⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 4 (fun j ↦ term 10 (16 + j)) = some ⟨115413893545, 123397116358,
    116919864435, 125252603531⟩ := by
  decide +kernel
private theorem part10_20 : sumRange 20 (term 10) = some ⟨626829056871, 667614777031, 633580088843,
    676091916677⟩ := appendBlock (f := term 10) (n := 16) (k := 4) part10_16 b10_16
private theorem b10_20 : sumRange 4 (fun j ↦ term 10 (20 + j)) = some ⟨107720524230, 115558691752,
    109338577115, 117528837842⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨734549581101, 783173468783, 742918665958, 793620754519⟩ :=
    appendBlock (f := term 10) (n := 20) (k := 4) part10_20 b10_20
private theorem b11_0 : sumRange 4 (term 11) = some ⟨129403647766, 138398256402, 131033968977,
    140422962997⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨129403647766, 138398256402, 131033968977,
    140422962997⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨127420648471, 136366309922,
    129075571898, 138416154883⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨256824296237, 274764566324, 260109540875,
    278839117880⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨123546639894, 132395439293,
    125249047589, 134493704605⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨380370936131, 407160005617, 385358588464,
    413332822485⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨117921693617, 126627676327,
    119691154181, 128794077956⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨498292629748, 533787681944, 505049742645,
    542126900441⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 4 (fun j ↦ term 11 (16 + j)) = some ⟨110744823430, 119264747667,
    112596249898, 121514012120⟩ := by
  decide +kernel
private theorem part11_20 : sumRange 20 (term 11) = some ⟨609037453178, 653052429611, 617645992543,
    663640912561⟩ := appendBlock (f := term 11) (n := 16) (k := 4) part11_16 b11_16
private theorem b11_20 : sumRange 4 (fun j ↦ term 11 (20 + j)) = some ⟨102261365833, 110555261069,
    104204037977, 112896109033⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨711298819011, 763607690680, 721850030520, 776537021594⟩ :=
    appendBlock (f := term 11) (n := 20) (k := 4) part11_20 b11_20
private theorem b12_0 : sumRange 4 (term 12) = some ⟨123841783305, 133472025605, 125872875001,
    135953021091⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨123841783305, 133472025605, 125872875001,
    135953021091⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨121727675306, 131283507660,
    123774368177, 133779911142⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨245569458611, 264755533265, 249647243178,
    269732932233⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨117602702381, 127012690078,
    119679546177, 129538711111⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨363172160992, 391768223343, 369326789355,
    399271643344⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨111624007312, 120822238483,
    113743428639, 123389698991⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨474796168304, 512590461826, 483070217994,
    522661342335⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 4 (fun j ↦ term 12 (16 + j)) = some ⟨104015382396, 112943288250,
    106186624182, 115560494617⟩ := by
  decide +kernel
private theorem part12_20 : sumRange 20 (term 12) = some ⟨578811550700, 625533750076, 589256842176,
    638221836952⟩ := appendBlock (f := term 12) (n := 16) (k := 4) part12_16 b12_16
private theorem b12_20 : sumRange 4 (fun j ↦ term 12 (20 + j)) = some ⟨95053702089, 103661050900,
    97281877069, 106331836796⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨673865252789, 729194800976, 686538719245, 744553673748⟩ :=
    appendBlock (f := term 12) (n := 20) (k := 4) part12_20 b12_20
private theorem b13_0 : sumRange 4 (term 13) = some ⟨115751377874, 125903068639, 118175961732,
    128835640007⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨115751377874, 125903068639, 118175961732,
    128835640007⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨113609361693, 123656577104,
    116035933062, 126589730658⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨229360739567, 249559645743, 234211894794,
    255425370665⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨109430418602, 119274605137,
    111861339527, 122209183621⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨338791158169, 368834250880, 346073234321,
    377634554286⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨103371463466, 112924890836,
    105809478570, 115861926885⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨442162621635, 481759141716, 451882712891,
    493496481171⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 4 (fun j ↦ term 13 (16 + j)) = some ⟨95659764361, 104848711639,
    98107460189, 107788864968⟩ := by
  decide +kernel
private theorem part13_20 : sumRange 20 (term 13) = some ⟨537822385996, 586607853355, 549990173080,
    601285346139⟩ := appendBlock (f := term 13) (n := 16) (k := 4) part13_16 b13_16
private theorem b13_20 : sumRange 4 (fun j ↦ term 13 (20 + j)) = some ⟨86579100102, 95345135016,
    89037902573, 98287725104⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨624401486098, 681952988371, 639028075653, 699573071243⟩ :=
    appendBlock (f := term 13) (n := 20) (k := 4) part13_20 b13_20
private theorem b14_0 : sumRange 4 (term 14) = some ⟨105458245015, 115987857130, 108248463535,
    119345903984⟩ := by
  decide +kernel
private theorem part14_4 : sumRange 4 (term 14) = some ⟨105458245015, 115987857130, 108248463535,
    119345903984⟩ := b14_0
private theorem b14_4 : sumRange 4 (fun j ↦ term 14 (4 + j)) = some ⟨103409943146, 113802116898,
    106184353382, 117141136409⟩ := by
  decide +kernel
private theorem part14_8 : sumRange 8 (term 14) = some ⟨208868188161, 229789974028, 214432816917,
    236487040393⟩ := appendBlock (f := term 14) (n := 4) (k := 4) part14_4 b14_4
private theorem b14_8 : sumRange 4 (fun j ↦ term 14 (8 + j)) = some ⟨99405919524, 109533089313,
    102151403289, 112836744483⟩ := by
  decide +kernel
private theorem part14_12 : sumRange 12 (term 14) = some ⟨308274107685, 339323063341, 316584220206,
    349323784876⟩ := appendBlock (f := term 14) (n := 8) (k := 4) part14_8 b14_8
private theorem b14_12 : sumRange 4 (fun j ↦ term 14 (12 + j)) = some ⟨93577615962, 103330016915,
    96285444283, 106586386158⟩ := by
  decide +kernel
private theorem part14_16 : sumRange 16 (term 14) = some ⟨401851723647, 442653080256, 412869664489,
    455910171034⟩ := appendBlock (f := term 14) (n := 12) (k := 4) part14_12 b14_12
private theorem b14_16 : sumRange 4 (fun j ↦ term 14 (16 + j)) = some ⟨86124171474, 95414549231,
    88790163376, 98616346890⟩ := by
  decide +kernel
private theorem part14_20 : sumRange 20 (term 14) = some ⟨487975895121, 538067629487, 501659827865,
    554526517924⟩ := appendBlock (f := term 14) (n := 16) (k := 4) part14_16 b14_16
private theorem b14_20 : sumRange 4 (fun j ↦ term 14 (20 + j)) = some ⟨77306067645, 86070912006,
    79929301742, 89214287216⟩ := by
  decide +kernel
theorem row14 : row 14 = some ⟨565281962766, 624138541493, 581589129607, 643740805140⟩ :=
    appendBlock (f := term 14) (n := 20) (k := 4) part14_20 b14_20

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B024
