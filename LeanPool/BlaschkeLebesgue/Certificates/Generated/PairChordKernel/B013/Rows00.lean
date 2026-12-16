/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B013.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 5 of parameter rectangle B013. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B013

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨13591770869, 14397050175, 13335176169,
    14181254963⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨13591770869, 14397050175, 13335176169,
    14181254963⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨13572409019, 14377702517,
    13315851895, 14161945591⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨27164179888, 28774752692, 26651028064,
    28343200554⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨13536652818, 14341974684,
    13280170832, 14126294316⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨40700832706, 43116727376, 39931198896,
    42469494870⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨13484171997, 14289536373,
    13227802685, 14073970808⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨54185004703, 57406263749, 53159001581,
    56543465678⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 4 (fun j ↦ term 0 (16 + j)) = some ⟨13414480605, 14219901581,
    13158261466, 14004489029⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨67599485308, 71626165330, 66317263047, 70547954707⟩ := appendBlock (f
    := term 0) (n := 16) (k := 4) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨40338848959, 42758672909, 39584326479,
    42126827120⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨40338848959, 42758672909, 39584326479,
    42126827120⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨40272517813, 42692680996,
    39518985689, 42061842991⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨80611366772, 85451353905, 79103312168,
    84188670111⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨40147205543, 42568043407,
    39395651165, 41939217865⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨120758572315, 128019397312, 118498963333,
    126127887976⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨39961888784, 42383729233,
    39213293624, 41757914645⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨160720461099, 170403126545, 157712256957,
    167885802621⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 4 (fun j ↦ term 1 (16 + j)) = some ⟨39715090513, 42138250203,
    38970427203, 41516435823⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨200435551612, 212541376748, 196682684160, 209402238444⟩ := appendBlock
    (f := term 1) (n := 16) (k := 4) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨64970918011, 69014558964, 63763099739,
    68012009783⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨64970918011, 69014558964, 63763099739,
    68012009783⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨64761934529, 68806756479,
    63558483685, 67808639612⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨129732852540, 137821315443, 127321583424,
    135820649395⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨64357096882, 68404237356,
    63162345065, 67414947710⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨194089949422, 206225552799, 190483928489,
    203235597105⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨63756125217, 67806635723,
    62574332915, 66830493956⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨257846074639, 274032188522, 253058261404,
    270066091061⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 4 (fun j ↦ term 2 (16 + j)) = some ⟨62958441411, 67013246716,
    61793763802, 66054463532⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨320804516050, 341045435238, 314852025206, 336120554593⟩ := appendBlock
    (f := term 2) (n := 16) (k := 4) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨86231644141, 91905894210, 84641176173,
    90604091596⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨86231644141, 91905894210, 84641176173,
    90604091596⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨85744408915, 91420410897,
    84165070762, 90129855052⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨171976053056, 183326305107, 168806246935,
    180733946648⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨84792645193, 90471956225,
    83235391731, 89203711690⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨256768698249, 273798261332, 252041638666,
    269937658338⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨83383118267, 89066914082,
    81858559605, 87831686280⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨340151816516, 362865175414, 333900198271,
    357769344618⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 4 (fun j ↦ term 3 (16 + j)) = some ⟨81525521400, 87214425539,
    80043762984, 86022394257⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨421677337916, 450079600953, 413943961255, 443791738875⟩ := appendBlock
    (f := term 3) (n := 16) (k := 4) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨103076635432, 110373793547, 101194912891,
    108864477810⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨103076635432, 110373793547, 101194912891,
    108864477810⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨102166006297, 109463099915,
    100305672663, 107975263350⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨205242641729, 219836893462, 201500585554,
    216839741160⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨100384847402, 107681291169,
    98566753446, 106235854415⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨305627489131, 327518184631, 300067339000,
    323075595575⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨97760323692, 105054526933,
    96004268887, 103671319575⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨403387812823, 432572711564, 396071607887,
    426746915150⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 4 (fun j ↦ term 4 (16 + j)) = some ⟨94331905481, 101620857279,
    92656172924, 100318135471⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨497719718304, 534193568843, 488727780811, 527065050621⟩ := appendBlock
    (f := term 4) (n := 16) (k := 4) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨114737480751, 123620365984, 112669926056,
    122008145992⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨114737480751, 123620365984, 112669926056,
    122008145992⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨113282825010, 122158124755,
    111249577495, 120580056724⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨228020305761, 245778490739, 223919503551,
    242588202716⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨110442630209, 119301818084,
    108476762926, 117790779948⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨338462935970, 365080308823, 332396266477,
    360378982664⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨106285034068, 115117803323,
    104417233060, 113704209387⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨444747970038, 480198112146, 436813499537,
    474083192051⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 4 (fun j ↦ term 5 (16 + j)) = some ⟨100908538476, 109702152389,
    99166103919, 108412923838⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨545656508514, 589900264535, 535979603456, 582496115889⟩ := appendBlock
    (f := term 5) (n := 16) (k := 4) part5_16 b5_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B013
