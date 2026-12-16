/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B019.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 7 through 13 of parameter rectangle B019. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B019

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

private theorem b7_0 : sumRange 4 (term 7) = some ⟨198171840900, 205607745319, 198429685551,
    206214373850⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨198171840900, 205607745319, 198429685551,
    206214373850⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨193126828954, 200513334614,
    193476074463, 201211066467⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨391298669854, 406121079933, 391905760014,
    407425440317⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨183413795099, 190701737316,
    183937191820, 191572873392⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨574712464953, 596822817249, 575842951834,
    598998313709⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨169555811507, 176696607597,
    170320027519, 177807092797⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨744268276460, 773519424846, 746162979353,
    776805406506⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 2 (fun j ↦ term 7 (16 + j)) = some ⟨78478393464, 81978722504,
    78965903341, 82638496386⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨822746669924, 855498147350, 825128882694, 859443902892⟩ := appendBlock
    (f := term 7) (n := 16) (k := 2) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨189731602012, 197947612343, 190600663253,
    199221174735⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨189731602012, 197947612343, 190600663253,
    199221174735⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨183922681046, 192045918991,
    184875488316, 193401492472⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨373654283058, 389993531334, 375476151569,
    392622667207⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨172789767846, 180732085389,
    173901392201, 182242881298⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨546444050904, 570725616723, 549377543770,
    574865548505⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨157014505102, 164696125879,
    158343715055, 166418848024⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨703458556006, 735421742602, 707721258825,
    741284396529⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 2 (fun j ↦ term 8 (16 + j)) = some ⟨71385524106, 75106551168,
    72144206886, 76059162426⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨774844080112, 810528293770, 779865465711, 817343558955⟩ := appendBlock
    (f := term 8) (n := 16) (k := 2) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨173307796040, 182104297564, 174826345061,
    184081511455⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨173307796040, 182104297564, 174826345061,
    184081511455⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨167217482970, 175865493094,
    168793094034, 177895604210⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨340525279010, 357969790658, 343619439095,
    361977115665⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨155568340260, 163932379802,
    157253604970, 166063882717⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨496093619270, 521902170460, 500873044065,
    528040998382⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨139084639053, 147051794530,
    140922454288, 149323649237⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨635178258323, 668953964990, 641795498353,
    677364647619⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 2 (fun j ↦ term 9 (16 + j)) = some ⟨62124526983, 65931336468,
    63110005496, 67128102354⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨697302785306, 734885301458, 704905503849, 744492749973⟩ := appendBlock
    (f := term 9) (n := 16) (k := 2) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨150318152586, 159426542419, 152455573784,
    162072662181⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨150318152586, 159426542419, 152455573784,
    162072662181⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨144570952984, 153469534873,
    146720476444, 156120003434⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨294889105570, 312896077292, 299176050228,
    318192665615⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨133529361890, 142033609898,
    135708605144, 144698859849⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨428418467460, 454929687190, 434884655372,
    462891525464⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨117787857802, 125755691625,
    120020085592, 128452832510⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨546206325262, 580685378815, 554904740964,
    591344357974⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 2 (fun j ↦ term 10 (16 + j)) = some ⟨51756842069, 55508370125,
    52900164621, 56874668790⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨597963167331, 636193748940, 607804905585, 648219026764⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 2) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨122562277776, 131644287428, 125212928084,
    134846560775⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨122562277776, 131644287428, 125212928084,
    134846560775⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨117837358672, 126654945577,
    120442837891, 129799507526⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨240399636448, 258299233005, 245655765975,
    264646068301⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨108604054724, 116931646869,
    111140334686, 119983479911⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨349003691172, 375230879874, 356796100661,
    384629548212⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨94998241174, 102673911320,
    97470186923, 105629500541⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨444001932346, 477904791194, 454266287584,
    490259048753⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 2 (fun j ↦ term 11 (16 + j)) = some ⟨41143637108, 44705416437,
    42362963869, 46152789793⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨485145569454, 522610207631, 496629251453, 536411838546⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 2) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨92123376699, 100774260021, 95105090761,
    104340154689⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨92123376699, 100774260021, 95105090761,
    104340154689⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨89041333625, 97398060686,
    91920126256, 100842650610⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨181164710324, 198172320707, 187025217017,
    205182805299⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨82604085542, 90419785154,
    85316227893, 93664147440⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨263768795866, 288592105861, 272341444910,
    298846952739⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨72375125058, 79479908826,
    74912000195, 82505265324⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨336143920924, 368072014687, 347253445105,
    381352218063⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 2 (fun j ↦ term 12 (16 + j)) = some ⟨31146902066, 34402326286,
    32359225702, 35840739948⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨367290822990, 402474340973, 379612670807, 417192958011⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 2) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨61090110650, 68845299679, 64147039769,
    72505206330⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨61090110650, 68845299679, 64147039769,
    72505206330⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨60088184237, 67568194681,
    63001746932, 71059821304⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨121178294887, 136413494360, 127148786701,
    143565027634⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨57314140958, 64282791003,
    59992956742, 67495454439⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨178492435845, 200696285363, 187141743443,
    211060482073⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨39332754262, 44119490658,
    41175098170, 46326267524⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨217825190107, 244815776021, 228316841613,
    257386749597⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 2 (fun j ↦ term 13 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨217825190107, 244815776021, 228316841613, 257386749597⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 2) part13_16 b13_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B019
