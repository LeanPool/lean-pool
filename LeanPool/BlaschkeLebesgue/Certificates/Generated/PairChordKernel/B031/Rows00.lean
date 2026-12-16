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

/-! Checked quadrature rows 0 through 6 of parameter rectangle B031. -/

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨21070912828, 21597406873, 20864892454,
    21410418751⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨21070912828, 21597406873, 20864892454,
    21410418751⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨21034876340, 21561388856,
    20828930830, 21374476534⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨42105789168, 43158795729, 41693823284,
    42784895285⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨20968181684, 21494731121,
    20762385867, 21307970361⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨63073970852, 64653526850, 62456209151,
    64092865646⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨20869999149, 21396603903,
    20664427772, 21210070386⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨83943970001, 86050130753, 83120636923,
    85302936032⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 2 (fun j ↦ term 0 (16 + j)) = some ⟨10388017801, 10651346651,
    10285339604, 10558188728⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨94331987802, 96701477404, 93405976527, 95861124760⟩ := appendBlock (f
    := term 0) (n := 16) (k := 2) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨62464437364, 64050182857, 61871434851,
    63514748358⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨62464437364, 64050182857, 61871434851,
    63514748358⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨62336682578, 63922874217,
    61745636122, 63389419665⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨124801119942, 127973057074, 123617070973,
    126904168023⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨62094480584, 63681558858,
    61507336996, 63152054823⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨186895600526, 191654615932, 185124407969,
    190056222846⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨61735357732, 63323751884,
    61154045406, 62800150243⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨248630958258, 254978367816, 246278453375,
    252856373089⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 2 (fun j ↦ term 1 (16 + j)) = some ⟨30695468867, 31490289106,
    30407594787, 31231304278⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨279326427125, 286468656922, 276686048162, 284087677367⟩ := appendBlock
    (f := term 1) (n := 16) (k := 2) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨100424008139, 103085264199, 99516532391,
    102275236150⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨100424008139, 103085264199, 99516532391,
    102275236150⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨100017189803, 102680046889,
    99118186040, 101878589113⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨200441197942, 205765311088, 198634718431,
    204153825263⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨99228192352, 101894187363,
    98346022863, 101109758814⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨299669390294, 307659498451, 296980741294,
    305263584077⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨98056537819, 100727081262,
    97199347974, 99967920737⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨397725928113, 408386579713, 394180089268,
    405231504814⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 2 (fun j ↦ term 2 (16 + j)) = some ⟨48469203222, 49806572310,
    48052436458, 49438956270⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨446195131335, 458193152023, 442232525726, 454670461084⟩ := appendBlock
    (f := term 2) (n := 16) (k := 2) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨132926147539, 136681883502, 131816439372,
    135711513876⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨132926147539, 136681883502, 131816439372,
    135711513876⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨131979396860, 135737763066,
    130890671140, 134788596747⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨264905544399, 272419646568, 262707110512,
    270500110623⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨130131537720, 133894883013,
    129084256153, 132987594615⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨395037082119, 406314529581, 391791366665,
    403487705238⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨127401323012, 131171449515,
    126414928198, 130325678856⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨522438405131, 537485979096, 518206294863,
    533813384094⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 2 (fun j ↦ term 3 (16 + j)) = some ⟨62407861896, 64295823238,
    61943180988, 63901746548⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨584846267027, 601781802334, 580149475851, 597715130642⟩ := appendBlock
    (f := term 3) (n := 16) (k := 2) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨158312056290, 163172788797, 157140126545,
    162184438208⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨158312056290, 163172788797, 157140126545,
    162184438208⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨156555628500, 161417510118,
    155422394891, 160468193939⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨314867684790, 324590298915, 312562521436,
    322652632147⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨153129148210, 157992601567,
    152071769524, 157119792697⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨467996833000, 482582900482, 464634290960,
    479772424844⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨148104867554, 152968931254,
    147157532588, 152207085463⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨616101700554, 635551831736, 611791823548,
    631979510307⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 2 (fun j ↦ term 4 (16 + j)) = some ⟨71696628900, 74128077365,
    71273790648, 73798393847⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨687798329454, 709679909101, 683065614196, 705777904154⟩ := appendBlock
    (f := term 4) (n := 16) (k := 2) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨175393552782, 181347626523, 174312200213,
    180496350720⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨175393552782, 181347626523, 174312200213,
    180496350720⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨172621757268, 178569292678,
    171599001574, 177776953401⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨348015310050, 359916919201, 345911201787,
    358273304121⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨167233816175, 173167047766,
    166324929965, 172489204053⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨515249126225, 533083966967, 512236131752,
    530762508174⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨159404347060, 165313234223,
    158658272706, 164799012831⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨674653473285, 698397201190, 670894404458,
    695561521005⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 2 (fun j ↦ term 5 (16 + j)) = some ⟨76069710114, 79011079016,
    75770680978, 78828299825⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨750723183399, 777408280206, 746665085436, 774389820830⟩ := appendBlock
    (f := term 5) (n := 16) (k := 2) part5_16 b5_16
private theorem b6_0 : sumRange 4 (term 6) = some ⟨183522920120, 190521813064, 182681205895,
    189958331218⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨183522920120, 190521813064, 182681205895,
    189958331218⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨179660724796, 186634992080,
    178894957353, 186147518010⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨363183644916, 377156805144, 361576163248,
    376105849228⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨172190811097, 179114670852,
    171571295779, 178773482004⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨535374456013, 556271475996, 533147459027,
    554879331232⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨161441832172, 168287463380,
    161028279098, 168152075991⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨696816288185, 724558939376, 694175738125,
    723031407223⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 2 (fun j ↦ term 6 (16 + j)) = some ⟨75788052459, 79172171252,
    75673330850, 79196351996⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨772604340644, 803731110628, 769849068975, 802227759219⟩ := appendBlock
    (f := term 6) (n := 16) (k := 2) part6_16 b6_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B031
