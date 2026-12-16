/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B033.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 6 of parameter rectangle B033. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B033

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨22121591580, 22625157246, 21952404273,
    22472562835⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨22121591580, 22625157246, 21952404273,
    22472562835⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨22086686425, 22590271687,
    21917575903, 22437755090⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨44208278005, 45215428933, 43869980176,
    44910317925⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨22022085009, 22525709445,
    21853128017, 22373348431⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨66230363014, 67741138378, 65723108193,
    67283666356⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨21927022645, 22430705775,
    21758295844, 22278578038⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨88157385659, 90171844153, 87481404037,
    89562244394⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 2 (fun j ↦ term 0 (16 + j)) = some ⟨10918045896, 11169915555,
    10833792742, 11093963409⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨99075431555, 101341759708, 98315196779, 100656207803⟩ := appendBlock
    (f := term 0) (n := 16) (k := 2) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨65613850445, 67131788889, 65132330665,
    66700596257⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨65613850445, 67131788889, 65132330665,
    66700596257⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨65488734710, 67007152316,
    65009220205, 66577991600⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨131102585155, 134138941205, 130141550870,
    133278587857⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨65251363666, 66770734146,
    64775850199, 66345627637⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨196353948821, 200909675351, 194917401069,
    199624215494⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨64899472642, 66420258881,
    64429937043, 66001209701⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨261253421463, 267329934232, 259347338112,
    265625425195⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 2 (fun j ↦ term 1 (16 + j)) = some ⟨32281067152, 33042131566,
    32049151347, 32835496893⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨293534488615, 300372065798, 291396489459, 298460922088⟩ := appendBlock
    (f := term 1) (n := 16) (k := 2) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨105706497815, 108258160124, 104987972645,
    107625286024⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨105706497815, 108258160124, 104987972645,
    107625286024⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨105305466185, 107858904552,
    104595617252, 107234819750⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨211011964000, 216117064676, 209583589897,
    214860105774⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨104527145929, 107084074247,
    103834536610, 106477453737⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨315539109929, 323201138923, 313418126507,
    321337559511⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨103371242043, 105933251624,
    102704212503, 105352544304⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨418910351972, 429134390547, 416122339010,
    426690103815⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 2 (fun j ↦ term 2 (16 + j)) = some ⟨51134144221, 52417504125,
    50812741056, 52139419944⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨470044496193, 481551894672, 466935080066, 478829523759⟩ := appendBlock
    (f := term 2) (n := 16) (k := 2) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨140382365689, 143992369763, 139543338637,
    143276783401⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨140382365689, 143992369763, 139543338637,
    143276783401⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨139444517525, 143057708659,
    138626939393, 142363839922⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨279826883214, 287050078422, 278170278030,
    285640623323⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨137612712503, 141232001754,
    136837495864, 140581024576⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨417439595717, 428282080176, 415007773894,
    426221647899⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨134905269015, 138533030537,
    134192276506, 137945054357⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨552344864732, 566815110713, 549200050400,
    564166702256⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 2 (fun j ↦ term 3 (16 + j)) = some ⟨66170336673, 67987931810,
    65842977682, 67723443741⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨618515201405, 634803042523, 615043028082, 631890145997⟩ := appendBlock
    (f := term 3) (n := 16) (k := 2) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨167967023403, 172654733256, 167152586136,
    172004599465⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨167967023403, 172654733256, 167152586136,
    172004599465⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨166217899839, 170908105127,
    165442896292, 170297861830⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨334184923242, 343562838383, 332595482428,
    342302461295⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨162802832503, 167497301256,
    162105110976, 166965229964⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨496987755745, 511060139639, 494700593404,
    509267691259⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨157792203918, 162491315270,
    157206548806, 162072587368⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨654779959663, 673551454909, 651907142210,
    671340278627⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 2 (fun j ↦ term 4 (16 + j)) = some ⟨76545382369, 78896282158,
    76304292672, 78739238044⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨731325342032, 752447737067, 728211434882, 750079516671⟩ := appendBlock
    (f := term 4) (n := 16) (k := 2) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨187229674141, 192996197760, 186597697654,
    192572707282⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨187229674141, 192996197760, 186597697654,
    192572707282⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨184451576854, 190214250084,
    183879001683, 189850744766⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨371681250995, 383210447844, 370476699337,
    382423452048⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨179046104870, 184799796831,
    178588900157, 184552773846⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨550727355865, 568010244675, 549065599494,
    566976225894⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨171184677729, 176921873168,
    170892275112, 176841184499⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨721912033594, 744932117843, 719957874606,
    743817410393⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 2 (fun j ↦ term 5 (16 + j)) = some ⟨81941915888, 84801126564,
    81870544335, 84836277377⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨803853949482, 829733244407, 801828418941, 828653687770⟩ := appendBlock
    (f := term 5) (n := 16) (k := 2) part5_16 b5_16
private theorem b6_0 : sumRange 4 (term 6) = some ⟨197451582714, 204265728233, 197155214816,
    204225158753⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨197451582714, 204265728233, 197155214816,
    204225158753⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨193549157748, 200343271068,
    193329080385, 200379488513⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨391000740462, 404608999301, 390484295201,
    404604647266⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨185993028667, 192745706184,
    185919705375, 192929566960⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨576993769129, 597354705485, 576404000576,
    597534214226⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨175108725823, 181796111517,
    175241677662, 182187334700⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨752102494952, 779150817002, 751645678238,
    779721548926⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 2 (fun j ↦ term 6 (16 + j)) = some ⟨82554141428, 85865073003,
    82712605410, 86153071467⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨834656636380, 865015890005, 834358283648, 865874620393⟩ := appendBlock
    (f := term 6) (n := 16) (k := 2) part6_16 b6_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B033
