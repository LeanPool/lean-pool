/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B017.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 6 of parameter rectangle B017. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B017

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨21285732428, 21790313712, 21063588163,
    21590082208⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨21285732428, 21790313712, 21063588163,
    21590082208⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨21248715864, 21753314586,
    21026654327, 21553166843⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨42534448292, 43543628298, 42090242490,
    43143249051⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨21180199660, 21684833232,
    20958303535, 21484852972⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨63714647952, 65228461530, 63048546025,
    64628102023⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨21079321013, 21584006802,
    20857672895, 21384277650⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨84793968965, 86812468332, 83906218920,
    86012379673⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 2 (fun j ↦ term 0 (16 + j)) = some ⟨10491381477, 10743749361,
    10380676197, 10644005048⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨95285350442, 97556217693, 94286895117, 96656384721⟩ := appendBlock (f
    := term 0) (n := 16) (k := 2) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨63092752281, 64612254882, 62453822579,
    64039568072⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨63092752281, 64612254882, 62453822579,
    64039568072⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨62961390023, 64481312482,
    62324621084, 63910812724⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨126054142304, 129093567364, 124778443663,
    127950380796⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨62712320461, 64233077145,
    62079862692, 63666940968⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨188766462765, 193326644509, 186858306355,
    191617321764⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨62342973645, 63864967996,
    61716956831, 63305350981⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨251109436410, 257191612505, 248575263186,
    254922672745⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 2 (fun j ↦ term 1 (16 + j)) = some ⟨30994354284, 31755937364,
    30684418664, 31479238903⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨282103790694, 288947549869, 279259681850, 286401911648⟩ := appendBlock
    (f := term 1) (n := 16) (k := 2) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨101386133996, 103935386763, 100409959700,
    103071215761⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨101386133996, 103935386763, 100409959700,
    103071215761⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨100967910709, 103518657611,
    100001088598, 102663945685⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨202354044705, 207454044374, 200411048298,
    205735161446⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨100156800958, 102710473972,
    99208560486, 101874555496⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨302510845663, 310164518346, 299619608784,
    307609716942⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨98952313301, 101510221933,
    98031641272, 100702184715⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨401463158964, 411674740279, 397651250056,
    408311901657⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 2 (fun j ↦ term 2 (16 + j)) = some ⟨48901431469, 50182335817,
    48454147336, 49791516425⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨450364590433, 461857076096, 446105397392, 458103418082⟩ := appendBlock
    (f := term 2) (n := 16) (k := 2) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨134099168705, 137695030015, 132908741397,
    136664477361⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨134099168705, 137695030015, 132908741397,
    136664477361⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨133126587748, 136724844384,
    131959298114, 135717664319⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨267225756453, 274419874399, 264868039511,
    272382141680⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨131228505192, 134831280559,
    130106909039, 133870254330⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨398454261645, 409251154958, 394974948550,
    406252396010⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨128424446965, 132033336416,
    127369961694, 131140088196⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨526878708610, 541284491374, 522344910244,
    537392484206⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 2 (fun j ↦ term 3 (16 + j)) = some ⟨62884620388, 64691655655,
    62388799720, 64276761061⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨589763328998, 605976147029, 584733709964, 601669245267⟩ := appendBlock
    (f := term 3) (n := 16) (k := 2) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨159543098223, 164193682653, 158291564880,
    163152297389⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨159543098223, 164193682653, 158291564880,
    163152297389⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨157740708936, 162392098587,
    156531781756, 161393663377⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨317283807159, 326585781240, 314823346636,
    324545960766⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨154225223071, 158877524872,
    153099793590, 157963246947⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨471509030230, 485463306112, 467923140226,
    482509207713⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨149071722578, 153723714280,
    148067371260, 152931434962⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨620580752808, 639187020392, 615990511486,
    635440642675⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 2 (fun j ↦ term 4 (16 + j)) = some ⟨72120080605, 74445087289,
    71673803978, 74105252443⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨692700833413, 713632107681, 687664315464, 709545895118⟩ := appendBlock
    (f := term 4) (n := 16) (k := 2) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨176516373515, 182207839532, 175370409207,
    181324482948⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨176516373515, 182207839532, 175370409207,
    181324482948⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨173676150110, 179360775649,
    172594569783, 178542105193⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨350192523625, 361568615181, 347964978990,
    359866588141⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨168156101625, 173825879333,
    167199591241, 173132822833⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨518348625250, 535394494514, 515164570231,
    532999410974⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨160138001415, 165782763982,
    159360208907, 165269096070⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨678486626665, 701177258496, 674524779138,
    698268507044⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 2 (fun j ↦ term 5 (16 + j)) = some ⟨76350705634, 79159763886,
    76042993017, 78984361919⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨754837332299, 780337022382, 750567772155, 777252868963⟩ := appendBlock
    (f := term 5) (n := 16) (k := 2) part5_16 b5_16
private theorem b6_0 : sumRange 4 (term 6) = some ⟨184375049319, 191057492646, 183496556421,
    190495449364⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨184375049319, 191057492646, 183496556421,
    190495449364⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨180424908540, 187082804863,
    179629626393, 186603893678⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨364799957859, 378140297509, 363126182814,
    377099343042⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨172787505148, 179395247411,
    172152391978, 179076251733⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨537587463007, 557535544920, 535278574792,
    556175594775⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨161802559994, 168332680818,
    161392838395, 168238469604⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨699390023001, 725868225738, 696671413187,
    724414064379⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 2 (fun j ↦ term 6 (16 + j)) = some ⟨75862580223, 79089345812,
    75758373488, 79142492281⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨775252603224, 804957571550, 772429786675, 803556556660⟩ := appendBlock
    (f := term 6) (n := 16) (k := 2) part6_16 b6_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B017
