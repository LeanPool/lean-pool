/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B021.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 7 through 13 of parameter rectangle B021. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B021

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

private theorem b7_0 : sumRange 4 (term 7) = some ⟨212990336758, 220278475038, 213934387590,
    221548213478⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨212990336758, 220278475038, 213934387590,
    221548213478⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨207856572967, 215101301544,
    208891779212, 216462588874⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨420846909725, 435379776582, 422826166802,
    438010802352⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨197962526866, 205120201281,
    199171068301, 206655417950⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨618809436591, 640499977863, 621997235103,
    644666220302⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨183833484604, 190860179885,
    185280871131, 192634685418⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨802642921195, 831360157748, 807278106234,
    837300905720⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 2 (fun j ↦ term 7 (16 + j)) = some ⟨85488223948, 88938716349,
    86316015598, 89930065303⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨888131145143, 920298874097, 893594121832, 927230971023⟩ := appendBlock
    (f := term 7) (n := 16) (k := 2) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨206130964994, 214240655905, 207799182466,
    216293008200⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨206130964994, 214240655905, 207799182466,
    216293008200⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨200149533093, 208174252024,
    201898523434, 210306633144⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨406280498087, 422414907929, 409697705900,
    426599641344⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨188673687919, 196532169672,
    190575251492, 198815417489⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨594954186006, 618947077601, 600272957392,
    625415058833⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨172405304977, 180023039862,
    174514442929, 182510818391⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨767359490983, 798970117463, 774787400321,
    807925877224⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 2 (fun j ↦ term 8 (16 + j)) = some ⟨78856862025, 82554537180,
    80000427255, 83885744866⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨846216353008, 881524654643, 854787827576, 891811622090⟩ := appendBlock
    (f := term 8) (n := 16) (k := 2) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨190901764679, 199660470989, 193330730899,
    202533203271⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨190901764679, 199660470989, 193330730899,
    202533203271⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨184528249692, 193146934646,
    187006573218, 196066123593⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨375430014371, 392807405635, 380337304117,
    398599326864⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨172332434715, 180682708007,
    174905051112, 183690283718⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨547762449086, 573490113642, 555242355229,
    582289610582⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨155090844044, 163064552904,
    157793164386, 166192782272⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨702853293130, 736554666546, 713035519615,
    748482392854⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 2 (fun j ↦ term 9 (16 + j)) = some ⟨69788169178, 73606638888,
    71195090054, 75222113770⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨772641462308, 810161305434, 784230609669, 823704506624⟩ := appendBlock
    (f := term 9) (n := 16) (k := 2) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨168582531412, 177752471154, 171735028318,
    181407444423⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨168582531412, 177752471154, 171735028318,
    181407444423⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨162430089425, 171396796924,
    165579856149, 175042685298⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨331012620837, 349149268078, 337314884467,
    356450129721⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨150626838083, 159210922240,
    153777668092, 162845470818⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨481639458920, 508360190318, 491092552559,
    519295600539⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨133843409239, 141905598465,
    137006591504, 145534646040⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨615482868159, 650265788783, 628099144063,
    664830246579⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 2 (fun j ↦ term 10 (16 + j)) = some ⟨59342695542, 63147045968,
    60933159075, 64962267804⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨674825563701, 713412834751, 689032303138, 729792514383⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 2) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨140836616239, 150113334467, 144594652691,
    154429079562⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨140836616239, 150113334467, 144594652691,
    154429079562⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨135599733520, 144612259120,
    139288078102, 148847004160⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨276436349759, 294725593587, 283882730793,
    303276083722⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨125408328314, 133931049890,
    128981385790, 138029125021⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨401844678073, 428656643477, 412864116583,
    441305208743⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨110571671672, 118442173250,
    114017730862, 122383911856⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨512416349745, 547098816727, 526881847445,
    563689120599⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 2 (fun j ↦ term 11 (16 + j)) = some ⟨48401284428, 52060079690,
    50080546607, 53974369984⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨560817634173, 599158896417, 576962394052, 617663490583⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 2) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨109618329136, 118632909043, 113781047815,
    123402177132⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨109618329136, 118632909043, 113781047815,
    123402177132⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨105968704963, 114676277495,
    109991905739, 119288196808⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨215587034099, 233309186538, 223772953554,
    242690373940⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨98524852082, 106669179537,
    102314490461, 111014813585⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨314111886181, 339978366075, 326087444015,
    353705187525⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨86883932796, 94290716725,
    90411011701, 98330865894⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨400995818977, 434269082800, 416498455716,
    452036053419⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 2 (fun j ↦ term 12 (16 + j)) = some ⟨37809097310, 41205340996,
    39480245374, 43115088966⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨438804916287, 475474423796, 455978701090, 495151142385⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 2) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨76999317520, 85323913206, 81285508905,
    90255952709⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨76999317520, 85323913206, 81285508905,
    90255952709⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨75435380444, 83449566155,
    79527751185, 88161976273⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨152434697964, 168773479361, 160813260090,
    178417928982⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨71618199553, 79062333353,
    75386236371, 83404484759⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨224052897517, 247835812714, 236199496461,
    261822413741⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨64349252395, 71047588076,
    67753656310, 74968541638⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨288402149912, 318883400790, 303953152771,
    336790955379⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 2 (fun j ↦ term 13 (16 + j)) = some ⟨14472182994, 16018417277,
    15269524838, 16935316577⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨302874332906, 334901818067, 319222677609, 353726271956⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 2) part13_16 b13_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B021
