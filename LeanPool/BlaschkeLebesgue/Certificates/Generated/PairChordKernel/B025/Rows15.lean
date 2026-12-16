/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B025.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 15 through 21 of parameter rectangle B025. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B025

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

private theorem b15_0 : sumRange 4 (term 15) = some ⟨100662652238, 113665746060, 105585163401,
    119432820574⟩ := by
  decide +kernel
private theorem part15_4 : sumRange 4 (term 15) = some ⟨100662652238, 113665746060, 105585163401,
    119432820574⟩ := b15_0
private theorem b15_4 : sumRange 4 (fun j ↦ term 15 (4 + j)) = some ⟨98536681002, 111241884831,
    103348911249, 116885583979⟩ := by
  decide +kernel
private theorem part15_8 : sumRange 8 (term 15) = some ⟨199199333240, 224907630891, 208934074650,
    236318404553⟩ := appendBlock (f := term 15) (n := 4) (k := 4) part15_4 b15_4
private theorem b15_8 : sumRange 4 (fun j ↦ term 15 (8 + j)) = some ⟨94287850806, 106432480770,
    98899921160, 111850990889⟩ := by
  decide +kernel
private theorem part15_12 : sumRange 12 (term 15) = some ⟨293487184046, 331340111661, 307833995810,
    348169395442⟩ := appendBlock (f := term 15) (n := 8) (k := 4) part15_8 b15_8
private theorem b15_12 : sumRange 4 (fun j ↦ term 15 (12 + j)) = some ⟨87865293688, 99247115392,
    92220500203, 104373854098⟩ := by
  decide +kernel
private theorem part15_16 : sumRange 16 (term 15) = some ⟨381352477734, 430587227053, 400054496013,
    452543249540⟩ := appendBlock (f := term 15) (n := 12) (k := 4) part15_12 b15_12
private theorem b15_16 : sumRange 4 (fun j ↦ term 15 (16 + j)) = some ⟨79301208638, 89788372990,
    83377578047, 94594013686⟩ := by
  decide +kernel
private theorem part15_20 : sumRange 20 (term 15) = some ⟨460653686372, 520375600043, 483432074060,
    547137263226⟩ := appendBlock (f := term 15) (n := 16) (k := 4) part15_16 b15_16
private theorem b15_20 : sumRange 2 (fun j ↦ term 15 (20 + j)) = some ⟨35814311441, 40699564444,
    37748725065, 42981171535⟩ := by
  decide +kernel
theorem row15 : row 15 = some ⟨496467997813, 561075164487, 521180799125, 590118434761⟩ :=
    appendBlock (f := term 15) (n := 20) (k := 2) part15_20 b15_20
private theorem b16_0 : sumRange 4 (term 16) = some ⟨81218221388, 93959256483, 86347429660,
    100021641611⟩ := by
  decide +kernel
private theorem part16_4 : sumRange 4 (term 16) = some ⟨81218221388, 93959256483, 86347429660,
    100021641611⟩ := b16_0
private theorem b16_4 : sumRange 4 (fun j ↦ term 16 (4 + j)) = some ⟨79883420745, 92291965571,
    84865749539, 98187061926⟩ := by
  decide +kernel
private theorem part16_8 : sumRange 8 (term 16) = some ⟨161101642133, 186251222054, 171213179199,
    198208703537⟩ := appendBlock (f := term 16) (n := 4) (k := 4) part16_4 b16_4
private theorem b16_8 : sumRange 4 (fun j ↦ term 16 (8 + j)) = some ⟨77064794218, 88851062229,
    81782154157, 94443015975⟩ := by
  decide +kernel
private theorem part16_12 : sumRange 12 (term 16) = some ⟨238166436351, 275102284283, 252995333356,
    292651719512⟩ := appendBlock (f := term 16) (n := 8) (k := 4) part16_8 b16_8
private theorem b16_12 : sumRange 4 (fun j ↦ term 16 (12 + j)) = some ⟨72434590013, 83381618584,
    76815504055, 88585633759⟩ := by
  decide +kernel
private theorem part16_16 : sumRange 16 (term 16) = some ⟨310601026364, 358483902867, 329810837411,
    381237353271⟩ := appendBlock (f := term 16) (n := 12) (k := 4) part16_12 b16_12
private theorem b16_16 : sumRange 4 (fun j ↦ term 16 (16 + j)) = some ⟨65771024738, 75745556262,
    69792446090, 80530277468⟩ := by
  decide +kernel
private theorem part16_20 : sumRange 20 (term 16) = some ⟨376372051102, 434229459129, 399603283501,
    461767630739⟩ := appendBlock (f := term 16) (n := 16) (k := 4) part16_16 b16_16
private theorem b16_20 : sumRange 2 (fun j ↦ term 16 (20 + j)) = some ⟨29756586193, 34358964765,
    31635856313, 36596122426⟩ := by
  decide +kernel
theorem row16 : row 16 = some ⟨406128637295, 468588423894, 431239139814, 498363753165⟩ :=
    appendBlock (f := term 16) (n := 20) (k := 2) part16_20 b16_20
private theorem b17_0 : sumRange 4 (term 17) = some ⟨61174673814, 73304749272, 66330667823,
    79480344022⟩ := by
  decide +kernel
private theorem part17_4 : sumRange 4 (term 17) = some ⟨61174673814, 73304749272, 66330667823,
    79480344022⟩ := b17_0
private theorem b17_4 : sumRange 4 (fun j ↦ term 17 (4 + j)) = some ⟨60792691502, 72579441254,
    65774483804, 78551195758⟩ := by
  decide +kernel
private theorem part17_8 : sumRange 8 (term 17) = some ⟨121967365316, 145884190526, 132105151627,
    158031539780⟩ := appendBlock (f := term 17) (n := 4) (k := 4) part17_4 b17_4
private theorem b17_8 : sumRange 4 (fun j ↦ term 17 (8 + j)) = some ⟨59674315282, 70819118780,
    64342991919, 76423454519⟩ := by
  decide +kernel
private theorem part17_12 : sumRange 12 (term 17) = some ⟨181641680598, 216703309306, 196448143546,
    234454994299⟩ := appendBlock (f := term 17) (n := 8) (k := 4) part17_8 b17_8
private theorem b17_12 : sumRange 4 (fun j ↦ term 17 (12 + j)) = some ⟨57205280754, 67486333331,
    61479091022, 72624841210⟩ := by
  decide +kernel
private theorem part17_16 : sumRange 16 (term 17) = some ⟨238846961352, 284189642637, 257927234568,
    307079835509⟩ := appendBlock (f := term 17) (n := 12) (k := 4) part17_12 b17_12
private theorem b17_16 : sumRange 4 (fun j ↦ term 17 (16 + j)) = some ⟨52845683765, 62130216303,
    56702196175, 66772197366⟩ := by
  decide +kernel
private theorem part17_20 : sumRange 20 (term 17) = some ⟨291692645117, 346319858940, 314629430743,
    373852032875⟩ := appendBlock (f := term 17) (n := 16) (k := 4) part17_16 b17_16
private theorem b17_20 : sumRange 2 (fun j ↦ term 17 (20 + j)) = some ⟨12280850026, 14438775369,
    13181732511, 15523356761⟩ := by
  decide +kernel
theorem row17 : row 17 = some ⟨303973495143, 360758634309, 327811163254, 389375389636⟩ :=
    appendBlock (f := term 17) (n := 20) (k := 2) part17_20 b17_20
private theorem b18_0 : sumRange 4 (term 18) = some ⟨41217774029, 52355147722, 46190279143,
    58429331277⟩ := by
  decide +kernel
private theorem part18_4 : sumRange 4 (term 18) = some ⟨41217774029, 52355147722, 46190279143,
    58429331277⟩ := b18_0
private theorem b18_4 : sumRange 4 (fun j ↦ term 18 (4 + j)) = some ⟨41909456651, 52728400208,
    46697617873, 58577373071⟩ := by
  decide +kernel
private theorem part18_8 : sumRange 8 (term 18) = some ⟨83127230680, 105083547930, 92887897016,
    117006704348⟩ := appendBlock (f := term 18) (n := 4) (k := 4) part18_4 b18_4
private theorem b18_8 : sumRange 4 (fun j ↦ term 18 (8 + j)) = some ⟨42720653806, 52938800064,
    47176789444, 58382408076⟩ := by
  decide +kernel
private theorem part18_12 : sumRange 12 (term 18) = some ⟨125847884486, 158022347994, 140064686460,
    175389112424⟩ := appendBlock (f := term 18) (n := 8) (k := 4) part18_8 b18_8
private theorem b18_12 : sumRange 4 (fun j ↦ term 18 (12 + j)) = some ⟨42668576263, 52069052974,
    46705464586, 57000568330⟩ := by
  decide +kernel
private theorem part18_16 : sumRange 16 (term 18) = some ⟨168516460749, 210091400968, 186770151046,
    232389680754⟩ := appendBlock (f := term 18) (n := 12) (k := 4) part18_12 b18_12
private theorem b18_16 : sumRange 4 (fun j ↦ term 18 (16 + j)) = some ⟨30919276269, 37348402611,
    33655875377, 40690535765⟩ := by
  decide +kernel
private theorem part18_20 : sumRange 20 (term 18) = some ⟨199435737018, 247439803579, 220426026423,
    273080216519⟩ := appendBlock (f := term 18) (n := 16) (k := 4) part18_16 b18_16
private theorem b18_20 : sumRange 2 (fun j ↦ term 18 (20 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row18 : row 18 = some ⟨199435737018, 247439803579, 220426026423, 273080216519⟩ :=
    appendBlock (f := term 18) (n := 20) (k := 2) part18_20 b18_20
private theorem b19_0 : sumRange 4 (term 19) = some ⟨22184331135, 31919608584, 26736172017,
    37648614296⟩ := by
  decide +kernel
private theorem part19_4 : sumRange 4 (term 19) = some ⟨22184331135, 31919608584, 26736172017,
    37648614296⟩ := b19_0
private theorem b19_4 : sumRange 4 (fun j ↦ term 19 (4 + j)) = some ⟨23970887234, 33461768561,
    28354529960, 38968483152⟩ := by
  decide +kernel
private theorem part19_8 : sumRange 8 (term 19) = some ⟨46155218369, 65381377145, 55090701977,
    76617097448⟩ := appendBlock (f := term 19) (n := 4) (k := 4) part19_4 b19_4
private theorem b19_8 : sumRange 4 (fun j ↦ term 19 (8 + j)) = some ⟨26759560352, 35771585042,
    30835256254, 40875329398⟩ := by
  decide +kernel
private theorem part19_12 : sumRange 12 (term 19) = some ⟨72914778721, 101152962187, 85925958231,
    117492426846⟩ := appendBlock (f := term 19) (n := 8) (k := 4) part19_8 b19_8
private theorem b19_12 : sumRange 4 (fun j ↦ term 19 (12 + j)) = some ⟨29184729847, 37513730431,
    32863638034, 42104239646⟩ := by
  decide +kernel
private theorem part19_16 : sumRange 16 (term 19) = some ⟨102099508568, 138666692618, 118789596265,
    159596666492⟩ := appendBlock (f := term 19) (n := 12) (k := 4) part19_12 b19_12
private theorem b19_16 : sumRange 4 (fun j ↦ term 19 (16 + j)) = some ⟨7502505446, 9459103288,
    8355557658, 10521118305⟩ := by
  decide +kernel
private theorem part19_20 : sumRange 20 (term 19) = some ⟨109602014014, 148125795906, 127145153923,
    170117784797⟩ := appendBlock (f := term 19) (n := 16) (k := 4) part19_16 b19_16
private theorem b19_20 : sumRange 2 (fun j ↦ term 19 (20 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row19 : row 19 = some ⟨109602014014, 148125795906, 127145153923, 170117784797⟩ :=
    appendBlock (f := term 19) (n := 20) (k := 2) part19_20 b19_20
private theorem b20_0 : sumRange 4 (term 20) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part20_4 : sumRange 4 (term 20) = some ⟨0, 0, 0, 0⟩ := b20_0
private theorem b20_4 : sumRange 4 (fun j ↦ term 20 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part20_8 : sumRange 8 (term 20) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 20)
    (n := 4) (k := 4) part20_4 b20_4
private theorem b20_8 : sumRange 4 (fun j ↦ term 20 (8 + j)) = some ⟨12245492904, 19784960358,
    15774443000, 24369568155⟩ := by
  decide +kernel
private theorem part20_12 : sumRange 12 (term 20) = some ⟨12245492904, 19784960358, 15774443000,
    24369568155⟩ := appendBlock (f := term 20) (n := 8) (k := 4) part20_8 b20_8
private theorem b20_12 : sumRange 4 (fun j ↦ term 20 (12 + j)) = some ⟨7973406380, 11588955028,
    9623654806, 13714558263⟩ := by
  decide +kernel
private theorem part20_16 : sumRange 16 (term 20) = some ⟨20218899284, 31373915386, 25398097806,
    38084126418⟩ := appendBlock (f := term 20) (n := 12) (k := 4) part20_12 b20_12
private theorem b20_16 : sumRange 4 (fun j ↦ term 20 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part20_20 : sumRange 20 (term 20) = some ⟨20218899284, 31373915386, 25398097806,
    38084126418⟩ := appendBlock (f := term 20) (n := 16) (k := 4) part20_16 b20_16
private theorem b20_20 : sumRange 2 (fun j ↦ term 20 (20 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row20 : row 20 = some ⟨20218899284, 31373915386, 25398097806, 38084126418⟩ := appendBlock
    (f := term 20) (n := 20) (k := 2) part20_20 b20_20
private theorem b21_0 : sumRange 4 (term 21) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part21_4 : sumRange 4 (term 21) = some ⟨0, 0, 0, 0⟩ := b21_0
private theorem b21_4 : sumRange 4 (fun j ↦ term 21 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part21_8 : sumRange 8 (term 21) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 21)
    (n := 4) (k := 4) part21_4 b21_4
private theorem b21_8 : sumRange 4 (fun j ↦ term 21 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part21_12 : sumRange 12 (term 21) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 21)
    (n := 8) (k := 4) part21_8 b21_8
private theorem b21_12 : sumRange 4 (fun j ↦ term 21 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part21_16 : sumRange 16 (term 21) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 21)
    (n := 12) (k := 4) part21_12 b21_12
private theorem b21_16 : sumRange 4 (fun j ↦ term 21 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part21_20 : sumRange 20 (term 21) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 21)
    (n := 16) (k := 4) part21_16 b21_16
private theorem b21_20 : sumRange 2 (fun j ↦ term 21 (20 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row21 : row 21 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 21) (n := 20) (k := 2)
    part21_20 b21_20

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B025
