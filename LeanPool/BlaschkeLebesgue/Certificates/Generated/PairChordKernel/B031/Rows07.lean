/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B031.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 7 through 17 of parameter rectangle B031. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B031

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

private theorem b7_0 : sumRange 4 (term 7) = some ⟨182626552918, 190570837280, 182153277161,
    190424461549⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨182626552918, 190570837280, 182153277161,
    190424461549⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨177780187404, 185667970988,
    177392202460, 185606189615⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨360406740322, 376238808268, 359545479621,
    376030651164⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨168456631620, 176232044604,
    168231589976, 176331707421⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨528863371942, 552470852872, 527777069597,
    552362358585⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨155161175910, 162769663554,
    155162506963, 163093207864⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨684024547852, 715240516426, 682939576560,
    715455566449⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 2 (fun j ↦ term 7 (16 + j)) = some ⟨71536017147, 75261169125,
    71636306534, 75521257370⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨755560564999, 790501685551, 754575883094, 790976823819⟩ := appendBlock
    (f := term 7) (n := 16) (k := 2) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨173205630433, 181933070913, 173194245997,
    182296070722⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨173205630433, 181933070913, 173194245997,
    182296070722⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨167680089968, 176304368365,
    167750496826, 176747025691⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨340885720401, 358237439278, 340944742823,
    359043096413⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨157096798998, 165520296181,
    157322920065, 166114347787⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨497982519399, 523757735459, 498267662888,
    525157444200⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨142096246297, 150231342417,
    142537188431, 151033632290⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨640078765696, 673989077876, 640804851319,
    676191076490⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 2 (fun j ↦ term 8 (16 + j)) = some ⟨64276414958, 68211884744,
    64590553508, 68703504092⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨704355180654, 742200962620, 705395404827, 744894580582⟩ := appendBlock
    (f := term 8) (n := 16) (k := 2) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨156291386648, 165568346715, 156787528605,
    166482965715⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨156291386648, 165568346715, 156787528605,
    166482965715⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨150573948022, 159689289144,
    151132756638, 160662164841⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨306865334670, 325257635859, 307920285243,
    327145130556⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨139637192116, 148443871712,
    140316698863, 149528782980⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨446502526786, 473701507571, 448236984106,
    476673913536⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨124147642153, 132523858925,
    124996035463, 133765052148⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨570650168939, 606225366496, 573233019569,
    610438965684⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 2 (fun j ↦ term 9 (16 + j)) = some ⟨55097717721, 59094539973,
    55596276765, 59783659078⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨625747886660, 665319906469, 628829296334, 670222624762⟩ := appendBlock
    (f := term 9) (n := 16) (k := 2) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨133381445591, 142898359258, 134373901111,
    144347346973⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨133381445591, 142898359258, 134373901111,
    144347346973⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨128085294220, 137378667075,
    129106251771, 138848567045⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨261466739811, 280277026333, 263480152882,
    283195914018⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨117899261195, 126772764409,
    118980521674, 128288421676⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨379366001006, 407049790742, 382460674556,
    411484335694⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨103338265494, 111641241041,
    104513838303, 113230837010⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨482704266500, 518691031783, 486974512859,
    524715172704⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 2 (fun j ↦ term 10 (16 + j)) = some ⟨45022636629, 48927254259,
    45655550884, 49758096757⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨527726903129, 567618286042, 532630063743, 574473269461⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 2) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨106349828994, 115721044959, 107765377483,
    117622164899⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨106349828994, 115721044959, 107765377483,
    117622164899⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨102121463593, 111218310949,
    103521248143, 113092076829⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨208471292587, 226939355908, 211286625626,
    230714241728⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨93828357229, 102416457456,
    95212317483, 104252713242⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨302299649816, 329355813364, 306498943109,
    334966954970⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨81457141129, 89367794244,
    82845744706, 91179409953⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨383756790945, 418723607608, 389344687815,
    426146364923⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 2 (fun j ↦ term 11 (16 + j)) = some ⟨34932028653, 38600288444,
    35638176539, 39505355293⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨418688819598, 457323896052, 424982864354, 465651720216⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 2) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨77325656580, 86093534611, 79027826971,
    88298119243⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨77325656580, 86093534611, 79027826971,
    88298119243⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨74690530024, 83165389125,
    76332394820, 85293536619⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨152016186604, 169258923736, 155360221791,
    173591655862⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨69176391803, 77110174423,
    70727358114, 79117986616⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨221192578407, 246369098159, 226087579905,
    252709642478⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨60227939911, 67446775708,
    61698284493, 69335667573⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨281420518318, 313815873867, 287785864398,
    322045310051⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 2 (fun j ↦ term 12 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨281420518318, 313815873867, 287785864398, 322045310051⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 2) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨48429857684, 56072640455, 50221320532,
    58367924023⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨48429857684, 56072640455, 50221320532,
    58367924023⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨47818667010, 55209234012,
    49519748728, 57393434868⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨96248524694, 111281874467, 99741069260,
    115761358891⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨45811034449, 52725423103,
    47370034489, 54730775886⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨142059559143, 164007297570, 147111103749,
    170492134777⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨10839874615, 12472697346,
    11206678255, 12944110577⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨152899433758, 176479994916, 158317782004,
    183436245354⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 2 (fun j ↦ term 13 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨152899433758, 176479994916, 158317782004, 183436245354⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 2) part13_16 b13_16
private theorem b14_0 : sumRange 4 (term 14) = some ⟨22274259391, 28216985909, 23902322838,
    30331686447⟩ := by
  decide +kernel
private theorem part14_4 : sumRange 4 (term 14) = some ⟨22274259391, 28216985909, 23902322838,
    30331686447⟩ := b14_0
private theorem b14_4 : sumRange 4 (fun j ↦ term 14 (4 + j)) = some ⟨23688943301, 29512273228,
    25230222327, 31515654553⟩ := by
  decide +kernel
private theorem part14_8 : sumRange 8 (term 14) = some ⟨45963202692, 57729259137, 49132545165,
    61847341000⟩ := appendBlock (f := term 14) (n := 4) (k := 4) part14_4 b14_4
private theorem b14_8 : sumRange 4 (fun j ↦ term 14 (8 + j)) = some ⟨12505683673, 15326717013,
    13224530242, 16261502782⟩ := by
  decide +kernel
private theorem part14_12 : sumRange 12 (term 14) = some ⟨58468886365, 73055976150, 62357075407,
    78108843782⟩ := appendBlock (f := term 14) (n := 8) (k := 4) part14_8 b14_8
private theorem b14_12 : sumRange 4 (fun j ↦ term 14 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part14_16 : sumRange 16 (term 14) = some ⟨58468886365, 73055976150, 62357075407,
    78108843782⟩ := appendBlock (f := term 14) (n := 12) (k := 4) part14_12 b14_12
private theorem b14_16 : sumRange 2 (fun j ↦ term 14 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row14 : row 14 = some ⟨58468886365, 73055976150, 62357075407, 78108843782⟩ := appendBlock
    (f := term 14) (n := 16) (k := 2) part14_16 b14_16
private theorem b15_0 : sumRange 4 (term 15) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part15_4 : sumRange 4 (term 15) = some ⟨0, 0, 0, 0⟩ := b15_0
private theorem b15_4 : sumRange 4 (fun j ↦ term 15 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part15_8 : sumRange 8 (term 15) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 15)
    (n := 4) (k := 4) part15_4 b15_4
private theorem b15_8 : sumRange 4 (fun j ↦ term 15 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part15_12 : sumRange 12 (term 15) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 15)
    (n := 8) (k := 4) part15_8 b15_8
private theorem b15_12 : sumRange 4 (fun j ↦ term 15 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part15_16 : sumRange 16 (term 15) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 15)
    (n := 12) (k := 4) part15_12 b15_12
private theorem b15_16 : sumRange 2 (fun j ↦ term 15 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row15 : row 15 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 15) (n := 16) (k := 2)
    part15_16 b15_16
private theorem b16_0 : sumRange 4 (term 16) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part16_4 : sumRange 4 (term 16) = some ⟨0, 0, 0, 0⟩ := b16_0
private theorem b16_4 : sumRange 4 (fun j ↦ term 16 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part16_8 : sumRange 8 (term 16) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16)
    (n := 4) (k := 4) part16_4 b16_4
private theorem b16_8 : sumRange 4 (fun j ↦ term 16 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part16_12 : sumRange 12 (term 16) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16)
    (n := 8) (k := 4) part16_8 b16_8
private theorem b16_12 : sumRange 4 (fun j ↦ term 16 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part16_16 : sumRange 16 (term 16) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16)
    (n := 12) (k := 4) part16_12 b16_12
private theorem b16_16 : sumRange 2 (fun j ↦ term 16 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row16 : row 16 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16) (n := 16) (k := 2)
    part16_16 b16_16
private theorem b17_0 : sumRange 4 (term 17) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part17_4 : sumRange 4 (term 17) = some ⟨0, 0, 0, 0⟩ := b17_0
private theorem b17_4 : sumRange 4 (fun j ↦ term 17 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part17_8 : sumRange 8 (term 17) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 17)
    (n := 4) (k := 4) part17_4 b17_4
private theorem b17_8 : sumRange 4 (fun j ↦ term 17 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part17_12 : sumRange 12 (term 17) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 17)
    (n := 8) (k := 4) part17_8 b17_8
private theorem b17_12 : sumRange 4 (fun j ↦ term 17 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part17_16 : sumRange 16 (term 17) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 17)
    (n := 12) (k := 4) part17_12 b17_12
private theorem b17_16 : sumRange 2 (fun j ↦ term 17 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row17 : row 17 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 17) (n := 16) (k := 2)
    part17_16 b17_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B031
