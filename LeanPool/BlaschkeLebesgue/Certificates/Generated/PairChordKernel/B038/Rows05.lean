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

/-! Checked quadrature rows 5 through 9 of parameter rectangle B038. -/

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

private theorem b5_0 : sumRange 4 (term 5) = some ⟨127822848782, 133469907515, 127762518033,
    133560219326⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨127822848782, 133469907515, 127762518033,
    133560219326⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨127066814251, 132719088569,
    127025468283, 132829025878⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨254889663033, 266188996084, 254787986316,
    266389245204⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨125578112016, 131240382951,
    125574222473, 131389045887⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨380467775049, 397429379035, 380362208789,
    397778291091⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨123378022680, 129054225728,
    123429057377, 129259686198⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨503845797729, 526483604763, 503791266166,
    527037977289⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 4 (fun j ↦ term 5 (16 + j)) = some ⟨120497848633, 126190708158,
    120619824216, 126469550543⟩ := by
  decide +kernel
private theorem part5_20 : sumRange 20 (term 5) = some ⟨624343646362, 652674312921, 624411090382,
    653507527832⟩ := appendBlock (f := term 5) (n := 16) (k := 4) part5_16 b5_16
private theorem b5_20 : sumRange 2 (fun j ↦ term 5 (20 + j)) = some ⟨58966898420, 61820018772,
    59059000980, 61991634726⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨683310544782, 714494331693, 683470091362, 715499162558⟩ := appendBlock
    (f := term 5) (n := 20) (k := 2) part5_20 b5_20
private theorem b6_0 : sumRange 4 (term 6) = some ⟨141774302026, 148545288068, 141917857321,
    148878583740⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨141774302026, 148545288068, 141917857321,
    148878583740⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨140639896802, 147414409316,
    140810299036, 147775501091⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨282414198828, 295959697384, 282728156357,
    296654084831⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨138409348429, 145190150328,
    138632449453, 145605810470⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨420823547257, 441149847712, 421360605810,
    442259895301⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨135125471886, 141913856885,
    135425192077, 142408869318⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨555949019143, 583063704597, 556785797887,
    584668764619⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 4 (fun j ↦ term 6 (16 + j)) = some ⟨130853363424, 137648560449,
    131250867434, 138244869779⟩ := by
  decide +kernel
private theorem part6_20 : sumRange 20 (term 6) = some ⟨686802382567, 720712265046, 688036665321,
    722913634398⟩ := appendBlock (f := term 6) (n := 16) (k := 4) part6_16 b6_16
private theorem b6_20 : sumRange 2 (fun j ↦ term 6 (20 + j)) = some ⟨63537973298, 66937207905,
    63779086445, 67279255880⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨750340355865, 787649472951, 751815751766, 790192890278⟩ := appendBlock
    (f := term 6) (n := 20) (k := 2) part6_20 b6_20
private theorem b7_0 : sumRange 4 (term 7) = some ⟨151685731562, 159592938547, 152112700595,
    160253985873⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨151685731562, 159592938547, 152112700595,
    160253985873⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨150121493530, 158026074007,
    150582407172, 158722321547⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨301807225092, 317619012554, 302695107767,
    318976307420⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨147052684420, 154950947641,
    147579851236, 155715901357⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨448859909512, 472569960195, 450274959003,
    474692208777⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨142558417424, 150444652964,
    143180996339, 151308555440⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨591418326936, 623014613159, 593455955342,
    626000764217⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 4 (fun j ↦ term 7 (16 + j)) = some ⟨136753484084, 144619210382,
    137496202079, 145607708253⟩ := by
  decide +kernel
private theorem part7_20 : sumRange 20 (term 7) = some ⟨728171811020, 767633823541, 730952157421,
    771608472470⟩ := appendBlock (f := term 7) (n := 16) (k := 4) part7_16 b7_16
private theorem b7_20 : sumRange 2 (fun j ↦ term 7 (20 + j)) = some ⟨65828909235, 69750549390,
    66251590261, 70298023338⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨794000720255, 837384372931, 797203747682, 841906495808⟩ := appendBlock
    (f := term 7) (n := 20) (k := 2) part7_20 b7_20
private theorem b8_0 : sumRange 4 (term 8) = some ⟨157363037794, 166396444757, 158146324019,
    167463698959⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨157363037794, 166396444757, 158146324019,
    167463698959⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨155354022467, 164372109312,
    156175913899, 165479448387⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨312717060261, 330768554069, 314322237918,
    332943147346⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨151423554171, 160409915025,
    152320339621, 161595003851⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨464140614432, 491178469094, 466642577539,
    494538151197⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨145696793850, 154633001513,
    146700336788, 155928880345⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨609837408282, 645811470607, 613342914327,
    650467031542⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 4 (fun j ↦ term 8 (16 + j)) = some ⟨138352128515, 147217077249,
    139488146242, 148650360101⟩ := by
  decide +kernel
private theorem part8_20 : sumRange 20 (term 8) = some ⟨748189536797, 793028547856, 752831060569,
    799117391643⟩ := appendBlock (f := term 8) (n := 16) (k := 4) part8_16 b8_16
private theorem b8_20 : sumRange 2 (fun j ↦ term 8 (20 + j)) = some ⟨65975661232, 70374005719,
    66599396640, 71148410435⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨814165198029, 863402553575, 819430457209, 870265802078⟩ := appendBlock
    (f := term 8) (n := 20) (k := 2) part8_20 b8_20
private theorem b9_0 : sumRange 4 (term 9) = some ⟨158764086392, 168884285171, 159964206053,
    170423902406⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨158764086392, 168884285171, 159964206053,
    170423902406⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨156338669506, 166422481436,
    157577880417, 168002696664⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨315102755898, 335306766607, 317542086470,
    338426599070⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨151606755493, 161617359413,
    152921346902, 163275805322⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨466709511391, 496924126020, 470463433372,
    501702404392⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨144745167680, 154644983839,
    146166102797, 156413659122⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨611454679071, 651569109859, 616629536169,
    658116063514⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 4 (fun j ↦ term 9 (16 + j)) = some ⟨136003788472, 145754361455,
    137554699955, 147657515457⟩ := by
  decide +kernel
private theorem part9_20 : sumRange 20 (term 9) = some ⟨747458467543, 797323471314, 754184236124,
    805773578971⟩ := appendBlock (f := term 9) (n := 16) (k := 4) part9_16 b9_16
private theorem b9_20 : sumRange 2 (fun j ↦ term 9 (20 + j)) = some ⟨64218947692, 69026044447,
    65048186760, 70033153731⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨811677415235, 866349515761, 819232422884, 875806732702⟩ := appendBlock
    (f := term 9) (n := 20) (k := 2) part9_20 b9_20

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B038
