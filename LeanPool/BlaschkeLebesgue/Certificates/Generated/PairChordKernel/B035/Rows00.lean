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

/-! Checked quadrature rows 0 through 6 of parameter rectangle B035. -/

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨23126339312, 23607534919, 22989152444,
    23484591916⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨23126339312, 23607534919, 22989152444,
    23484591916⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨23092536380, 23573752606,
    22955428394, 23450889590⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨46218875692, 47181287525, 45944580838,
    46935481506⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨23029973391, 23511230833,
    22893023126, 23388527750⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨69248849083, 70692518358, 68837603964,
    70324009256⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨22937945364, 23419264574,
    22801231579, 23296801286⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨92186794447, 94111782932, 91638835543,
    93620810542⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 2 (fun j ↦ term 0 (16 + j)) = some ⟨11424979649, 11665668821,
    11356736016, 11604552025⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨103611774096, 105777451753, 102995571559, 105225362567⟩ := appendBlock
    (f := term 0) (n := 16) (k := 2) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨68627903331, 70079589904, 68243513493,
    69738539374⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨68627903331, 70079589904, 68243513493,
    69738539374⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨68505433000, 69957628865,
    68123102925, 69618667047⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨137133336331, 140037218769, 136366616418,
    139357206421⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨68272919691, 69726128896,
    67894699412, 69391334673⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨205406256022, 209763347665, 204261315830,
    208748541094⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨67928287369, 69383003531,
    67556207536, 69054436202⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨273334543391, 279146351196, 271817523366,
    277802977296⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 2 (fun j ↦ term 1 (16 + j)) = some ⟨33799019300, 34527092638,
    33615908987, 34365779870⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨307133562691, 313673443834, 305433432353, 312168757166⟩ := appendBlock
    (f := term 1) (n := 16) (k := 2) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨110770204117, 113214454432, 110217219295,
    112735684280⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨110770204117, 113214454432, 110217219295,
    112735684280⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨110375205993, 112821393206,
    109831130079, 112351657593⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨221145410110, 226035847638, 220048349374,
    225087341873⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨109608084027, 112058084815,
    109081710269, 111606301361⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨330753494137, 338093932453, 329130059643,
    336693643234⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨108468701408, 110924273628,
    107968594262, 110499128629⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨439222195545, 449018206081, 437098653905,
    447192771863⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 2 (fun j ↦ term 2 (16 + j)) = some ⟨53690816317, 54921194827,
    53453199797, 54721235896⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨492913011862, 503939400908, 490551853702, 501914007759⟩ := appendBlock
    (f := term 2) (n := 16) (k := 2) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨147547392658, 151013822799, 146947437547,
    150521780355⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨147547392658, 151013822799, 146947437547,
    150521780355⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨146619389098, 150089522298,
    146041441814, 149619797841⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨294166781756, 301103345097, 292988879361,
    300141578196⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨144805575811, 148282844819,
    144271093458, 147857198912⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨438972357567, 449386189916, 437259972819,
    447998777108⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨142123806223, 145611117365,
    141653167461, 145250218785⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨581096163790, 594997307281, 578913140280,
    593248995893⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 2 (fun j ↦ term 3 (16 + j)) = some ⟨69791483941, 71539612554,
    69586059207, 71389482225⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨650887647731, 666536919835, 648499199487, 664638478118⟩ := appendBlock
    (f := term 3) (n := 16) (k := 2) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨177275659823, 181791511426, 176780278101,
    181441391005⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨177275659823, 181791511426, 176780278101,
    181441391005⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨175536255013, 180055861871,
    175081274563, 179746704138⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨352811914836, 361847373297, 351861552664,
    361188095143⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨172137502681, 176663894194,
    171761692653, 176435007078⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨524949417517, 538511267491, 523623245317,
    537623102221⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨167147840093, 171682656873,
    166886814001, 171570148030⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨692097257610, 710193924364, 690510059318,
    709193250251⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 2 (fun j ↦ term 4 (16 + j)) = some ⟨81231741107, 83502304797,
    81154208663, 83499765945⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨773328998717, 793696229161, 771664267981, 792693016196⟩ := appendBlock
    (f := term 4) (n := 16) (k := 2) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨198689233697, 204267052545, 198463390310,
    204228001125⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨198689233697, 204267052545, 198463390310,
    204228001125⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨195909777516, 201486290699,
    195744616180, 201508725352⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨394599011213, 405753343244, 394208006490,
    405736726477⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨190496674192, 196069251643,
    190449332373, 196211056786⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨585095685405, 601822594887, 584657338863,
    601947783263⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨182617762894, 188181299044,
    182738623350, 188493493653⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨767713448299, 790003893931, 767395962213,
    790441276916⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 2 (fun j ↦ term 5 (16 + j)) = some ⟨87647343344, 90423235400,
    87784093664, 90656629777⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨855360791643, 880427129331, 855180055877, 881097906693⟩ := appendBlock
    (f := term 5) (n := 16) (k := 2) part5_16 b5_16
private theorem b6_0 : sumRange 4 (term 6) = some ⟨211007204091, 217631426984, 211210943097,
    218067831087⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨211007204091, 217631426984, 211210943097,
    218067831087⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨207073100006, 213681705261,
    207354327659, 214196496647⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨418080304097, 431313132245, 418565270756,
    432264327734⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨199447615463, 206023422209,
    199877780406, 206688833574⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨617527919560, 637336554454, 618443051162,
    638953161308⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨188452357881, 194975362291,
    189091564671, 195852065190⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨805980277441, 832311916745, 807534615833,
    834805226498⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 2 (fun j ↦ term 6 (16 + j)) = some ⟨89170202330, 92404690750,
    89582867357, 92937045041⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨895150479771, 924716607495, 897117483190, 927742271539⟩ := appendBlock
    (f := term 6) (n := 16) (k := 2) part6_16 b6_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B035
