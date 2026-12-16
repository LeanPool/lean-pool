/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B039.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 6 through 11 of parameter rectangle B039. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B039

open FixedPoint

-- Use the direct evaluator for the kernel-checked block sums in this file.
@[instance_reducible] private def replayBlockDecision
    (count row : ℕ) (column : ℕ → ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (fun j ↦ term row (column j)) = some result) :=
  directSumDecision 52 20 masks params
    (directCell_eq 52 20 masks params) count row column result

@[instance_reducible] private def replayPrefixDecision (count row : ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (term row) = some result) :=
  replayBlockDecision count row id result

attribute [local instance] replayPrefixDecision replayBlockDecision

private theorem b6_0 : sumRange 4 (term 6) = some ⟨188838429988, 197608205660, 189489524663,
    198486347271⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨188838429988, 197608205660, 189489524663,
    198486347271⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨186764675665, 195538165479,
    187463683707, 196466170939⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨375603105653, 393146371139, 376953208370,
    394952518210⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨182704776874, 191483928969,
    183497064030, 192509033936⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨558307882527, 584630300108, 560450272400,
    587461552146⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨176770058728, 185553476693,
    177696105126, 186717872993⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨735077941255, 770183776801, 738146377526,
    774179425139⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 4 (fun j ↦ term 6 (16 + j)) = some ⟨169119139099, 177900852849,
    170212594732, 179239672344⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨904197080354, 948084629650, 908358972258, 953419097483⟩ := appendBlock
    (f := term 6) (n := 16) (k := 4) part6_16 b6_16
private theorem b7_0 : sumRange 4 (term 7) = some ⟨199573076956, 209839801485, 200735018830,
    211289447920⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨199573076956, 209839801485, 200735018830,
    211289447920⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨196767982324, 207023705803,
    197987147248, 208533142423⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨396341059280, 416863507288, 398722166078,
    419822590343⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨191294165714, 201525716547,
    192623824988, 203150616457⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨587635224994, 618389223835, 591345991066,
    622973206800⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨183344580827, 193534759777,
    184830508624, 195322980469⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨770979805821, 811923983612, 776176499690,
    818296187269⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 4 (fun j ↦ term 7 (16 + j)) = some ⟨173192589614, 183318886911,
    174870269484, 185307546794⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨944172395435, 995242870523, 951046769174, 1003603734063⟩ :=
    appendBlock (f := term 7) (n := 16) (k := 4) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨204001775669, 215740433198, 205776374283,
    217872958855⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨204001775669, 215740433198, 205776374283,
    217872958855⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨200480460447, 212179926894,
    202314672761, 214375042769⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨404482236116, 427920360092, 408091047044,
    432248001624⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨193635559076, 205255117449,
    195583883419, 207570004611⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨598117795192, 633175477541, 603674930463,
    639818006235⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨183759302244, 195255507002,
    185866615186, 197737172438⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨781877097436, 828430984543, 789541545649,
    837555178673⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 4 (fun j ↦ term 8 (16 + j)) = some ⟨171260529136, 182586593751,
    173558697782, 185268287677⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨953137626572, 1011017578294, 963100243431, 1022823466350⟩ :=
    appendBlock (f := term 8) (n := 16) (k := 4) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨202187901219, 215322737259, 204649874306,
    218222623962⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨202187901219, 215322737259, 204649874306,
    218222623962⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨198056015851, 211107093555,
    200569724718, 214061622110⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨400243917070, 426429830814, 405219599024,
    432284246072⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨190052039905, 202936848897,
    192663950646, 205994937827⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨590295956975, 629366679711, 597883549670,
    638279183899⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨178568788414, 191207224913,
    181315452176, 194407050457⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨768864745389, 820573904624, 779199001846,
    832686234356⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 4 (fun j ↦ term 9 (16 + j)) = some ⟨164151512023, 176466936170,
    167056097664, 179832227861⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨933016257412, 997040840794, 946255099510, 1012518462217⟩ :=
    appendBlock (f := term 9) (n := 16) (k := 4) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨194434458197, 208829662146, 197622695678,
    212545318038⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨194434458197, 208829662146, 197622695678,
    212545318038⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨189889360401, 204138786633,
    193108710181, 207887555209⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨384323818598, 412968448779, 390731405859,
    420432873247⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨181107610104, 195072848734,
    184385758760, 198883819446⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨565431428702, 608041297513, 575117164619,
    619316692693⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨168557437992, 182113389241,
    171915313675, 186007845283⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨733988866694, 790154686754, 747032478294,
    805324537976⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 4 (fun j ↦ term 10 (16 + j)) = some ⟨152889462950, 165928025666,
    156338287064, 169916282148⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨886878329644, 956082712420, 903370765358, 975240820124⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 4) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨181264047399, 196716889588, 185174618506,
    201253171851⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨181264047399, 196716889588, 185174618506,
    201253171851⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨176588164699, 191817359747,
    180495516227, 196350254497⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨357852212098, 388534249335, 365670134733,
    397603426348⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨167559754480, 182359492532,
    171462091513, 186886413370⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨525411966578, 570893741867, 537132226246,
    584489839718⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨154663617335, 168859452411,
    158560500215, 173378136928⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨680075583913, 739753194278, 695692726461,
    757867976646⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 4 (fun j ↦ term 11 (16 + j)) = some ⟨138580443286, 152036105397,
    142470750860, 156542493453⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨818656027199, 891789299675, 838163477321, 914410470099⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 4) part11_16 b11_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B039
