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

/-! Checked quadrature rows 0 through 6 of parameter rectangle B023. -/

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨24187282730, 24632066398, 24077878639,
    24537230715⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨24187282730, 24632066398, 24077878639,
    24537230715⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨24153426443, 24598230364,
    24044111996, 24503485618⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨48340709173, 49230296762, 48121990635,
    49040716333⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨24090754664, 24535599072,
    23981619457, 24441036148⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨72431463837, 73765895834, 72103610092,
    73481752481⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨23998580139, 24443485225,
    23889713674, 24349194917⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨96430043976, 98209381059, 95993323766,
    97830947398⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 2 (fun j ↦ term 0 (16 + j)) = some ⟨11955237233, 12177718821,
    11900932710, 12130704231⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨108385281209, 110387099880, 107894256476, 109961651629⟩ := appendBlock
    (f := term 0) (n := 16) (k := 2) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨71794746230, 73137240337, 71497643615,
    72884549649⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨71794746230, 73137240337, 71497643615,
    72884549649⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨71670909740, 73013906614,
    71376146617, 72763589365⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨143465655970, 146151146951, 142873790232,
    145648139014⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨71435643892, 72779641369,
    71145548560, 72534059689⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨214901299862, 218930788320, 214019338792,
    218182198703⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨71086933309, 72432419390,
    70803811761, 72193912895⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨285988233171, 291363207710, 284823150553,
    290376111598⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 2 (fun j ↦ term 1 (16 + j)) = some ⟨35376419764, 36049869662,
    35238185988, 35933991860⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨321364652935, 327413077372, 320061336541, 326310103458⟩ := appendBlock
    (f := term 1) (n := 16) (k := 2) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨115998386913, 118260973996, 115603553400,
    117942473105⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨115998386913, 118260973996, 115603553400,
    117942473105⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨115597156524, 117861679541,
    115212429611, 117553433686⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨231595543437, 236122653537, 230815983011,
    235495906791⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨114817521610, 117085859593,
    114452874793, 116797989310⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨346413065047, 353208513130, 345268857804,
    352293896101⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨113659451649, 115933371332,
    113324595120, 115675731055⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨460072516696, 469141884462, 458593452924,
    467969627156⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 2 (fun j ↦ term 2 (16 + j)) = some ⟨56277323199, 57416884586,
    56123997931, 57302376311⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨516349839895, 526558769048, 514717450855, 525272003467⟩ := appendBlock
    (f := term 2) (n := 16) (k := 2) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨154759249925, 157972637431, 154405762515,
    157730721829⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨154759249925, 157972637431, 154405762515,
    157730721829⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨153813914998, 157031111752,
    153485342077, 156814481755⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨308573164923, 315003749183, 307891104592,
    314545203584⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨151965408203, 155189966587,
    151686030356, 155023266404⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨460538573126, 470193715770, 459577134948,
    469568469988⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨149231895028, 152466866961,
    149024751490, 152373484545⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨609770468154, 622660582731, 608601886438,
    621941954533⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 2 (fun j ↦ term 3 (16 + j)) = some ⟨73320932280, 74943085854,
    73251170419, 74930713950⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨683091400434, 697603668585, 681853056857, 696872668483⟩ := appendBlock
    (f := term 3) (n := 16) (k := 2) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨186356060565, 190550145662, 186216932723,
    190562172733⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨186356060565, 190550145662, 186216932723,
    190562172733⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨184579152420, 188777484170,
    184485606219, 188835778293⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨370935212985, 379327629832, 370702538942,
    379397951026⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨181105596125, 185311724765,
    181101334403, 185460648533⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨552040809110, 564639354597, 551803873345,
    564858599559⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨176004882288, 180221024494,
    176129975518, 180501257516⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨728045691398, 744860379091, 727933848863,
    745359857075⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 2 (fun j ↦ term 4 (16 + j)) = some ⟨85607588627, 87719610618,
    85729792734, 87920288166⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨813653280025, 832579989709, 813663641597, 833280145241⟩ := appendBlock
    (f := term 4) (n := 16) (k := 2) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨209480421933, 214672918003, 209743473818,
    215131775786⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨209480421933, 214672918003, 209743473818,
    215131775786⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨206631532650, 211824111862,
    206962665603, 212352065898⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨416111954583, 426497029865, 416706139421,
    427483841684⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨201080503540, 206271955282,
    201543719471, 206933956852⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨617192458123, 632768985147, 618249858892,
    634417798536⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨192997683316, 198184375061,
    193649212461, 199037475926⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨810190141439, 830953360208, 811899071353,
    833455274462⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 2 (fun j ↦ term 5 (16 + j)) = some ⟨92741838567, 95331391462,
    93152916702, 95844508367⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨902931980006, 926284751670, 905051988055, 929299782829⟩ := appendBlock
    (f := term 5) (n := 16) (k := 2) part5_16 b5_16
private theorem b6_0 : sumRange 4 (term 6) = some ⟨223302730846, 229486746523, 224149292859,
    230579175318⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨223302730846, 229486746523, 224149292859,
    230579175318⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨219253635217, 225425050587,
    220186303893, 226604797859⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨442556366063, 454911797110, 444335596752,
    457183973177⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨211401343526, 217545960863,
    212499283237, 218893267596⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨653957709589, 672457757973, 656834879989,
    676077240773⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨200074907427, 206175633290,
    201404251494, 207757452883⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨854032617016, 878633391263, 858239131483,
    883834693656⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 2 (fun j ↦ term 6 (16 + j)) = some ⟨94827469135, 97855038304,
    95594865438, 98750000016⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨948860086151, 976488429567, 953833996921, 982584693672⟩ := appendBlock
    (f := term 6) (n := 16) (k := 2) part6_16 b6_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B023
