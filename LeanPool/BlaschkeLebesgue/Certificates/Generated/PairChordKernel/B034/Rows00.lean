/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B034.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 6 of parameter rectangle B034. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B034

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨22629620289, 23121933189, 22477025877,
    22984746323⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨22629620289, 23121933189, 22477025877,
    22984746323⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨22595269824, 23087602846,
    22442753227, 22950494861⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨45224890113, 46209536035, 44919779104,
    45935241184⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨22531694353, 23024067594,
    22379333340, 22887117330⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨67756584466, 69233603629, 67299112444,
    68822358514⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨22438159672, 22930593182,
    22286031935, 22793879398⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨90194744138, 92164196811, 89585144379,
    91616237912⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 2 (fun j ↦ term 0 (16 + j)) = some ⟨11174355979, 11420601583,
    11098403834, 11352357949⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨101369100117, 103584798394, 100683548213, 102968595861⟩ := appendBlock
    (f := term 0) (n := 16) (k := 2) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨67137555454, 68622178982, 66706362822,
    68237789144⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨67137555454, 68622178982, 66706362822,
    68237789144⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨67013761827, 68498879929,
    66584601110, 68116549856⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨134151317281, 137121058911, 133290963932,
    136354339000⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨66778816672, 68264918583,
    66353710163, 67886698306⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨200930133953, 205385977494, 199644674095,
    204241037306⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨66430552105, 67918116425,
    66011502927, 67546036593⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨267360686058, 273304093919, 265656177022,
    271787073899⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 2 (fun j ↦ term 1 (16 + j)) = some ⟨33048378944, 33792854884,
    32841744272, 33609744571⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨300409065002, 307096948803, 298497921294, 305396818470⟩ := appendBlock
    (f := term 1) (n := 16) (k := 2) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨108265353693, 110763043751, 107632479595,
    110210058929⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨108265353693, 110763043751, 107632479595,
    110210058929⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨107867309282, 110366857538,
    107243224481, 109822781625⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨216132662975, 221129901289, 214875704076,
    220032840554⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨107094525697, 109597729161,
    106487905185, 109071355403⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨323227188672, 330727630450, 321363609261,
    329104195957⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨105946789906, 108455324890,
    105366082587, 107955217744⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨429173978578, 439182955340, 426729691848,
    437059413701⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 2 (fun j ↦ term 2 (16 + j)) = some ⟨52425846809, 53682590539,
    52147762628, 53444974019⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨481599825387, 492865545879, 478877454476, 490504387720⟩ := appendBlock
    (f := term 2) (n := 16) (k := 2) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨144000917269, 147538868105, 143285330907,
    146938912993⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨144000917269, 147538868105, 143285330907,
    146938912993⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨143067877254, 146609278117,
    142374008518, 146031330831⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨287068794523, 294148146222, 285659339425,
    292970243824⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨141244832966, 144792860686,
    140593855787, 144258378336⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨428313627489, 438941006908, 426253195212,
    437228622160⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨138549873381, 142107173059,
    137961897200, 141636534298⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨566863500870, 581048179967, 564215092412,
    578865156458⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 2 (fun j ↦ term 3 (16 + j)) = some ⟨67998410429, 69781160991,
    67733922359, 69575736258⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨634861911299, 650829340958, 631949014771, 648440892716⟩ := appendBlock
    (f := term 3) (n := 16) (k := 2) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨172664384510, 177266014207, 172014250719,
    176770632484⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨172664384510, 177266014207, 172014250719,
    176770632484⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨170919824550, 175524590183,
    170309581253, 175069609733⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨343584209060, 352790604390, 342323831972,
    351840242217⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨167512313731, 172122624316,
    166980242439, 171746814286⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨511096522791, 524913228706, 509304074411,
    523587056503⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨162511269858, 167128144974,
    162092541957, 166867118882⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨673607792649, 692041373680, 671396616368,
    690454175385⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 2 (fun j ↦ term 4 (16 + j)) = some ⟨78908766551, 81219468086,
    78751722437, 81141935642⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨752516559200, 773260841766, 750148338805, 771596111027⟩ := appendBlock
    (f := term 4) (n := 16) (k := 2) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨193006557821, 198678850932, 192583067344,
    198453007544⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨193006557821, 198678850932, 192583067344,
    198453007544⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨190227169330, 195896902171,
    189863664012, 195731740835⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨383233727151, 394575753103, 382446731356,
    394184748379⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨184816655179, 190479963898,
    184569632194, 190432622081⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨568050382330, 585055717001, 567016363550,
    584617370460⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨176944679833, 182595268460,
    176863991165, 182716128918⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨744995062163, 767650985461, 743880354715,
    767333499378⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 2 (fun j ↦ term 5 (16 + j)) = some ⟨84815511873, 87633196653,
    84850662686, 87769946973⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨829810574036, 855284182114, 828731017401, 855103446351⟩ := appendBlock
    (f := term 5) (n := 16) (k := 2) part5_16 b5_16
private theorem b6_0 : sumRange 4 (term 6) = some ⟨204276550518, 210996332137, 204235981037,
    211200071143⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨204276550518, 210996332137, 204235981037,
    211200071143⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨200357215078, 207059194605,
    200393432522, 207340422259⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨404633765596, 418055526742, 404629413559,
    418540493402⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨192764294093, 199429199256,
    192948154869, 199859364199⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨597398059689, 617484725998, 597577568428,
    618399857601⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨181821477373, 188427392950,
    182212700556, 189066599740⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨779219537062, 805912118948, 779790268984,
    807466457341⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 2 (fun j ↦ term 6 (16 + j)) = some ⟨85881360580, 89154455153,
    86169359045, 89567120181⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨865100897642, 895066574101, 865959628029, 897033577522⟩ := appendBlock
    (f := term 6) (n := 16) (k := 2) part6_16 b6_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B034
