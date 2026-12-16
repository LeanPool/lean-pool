/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B024.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 5 through 9 of parameter rectangle B024. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B024

open FixedPoint

-- Use the direct evaluator for the kernel-checked block sums in this file.
@[instance_reducible] private def replayBlockDecision
    (count row : ℕ) (column : ℕ → ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (fun j ↦ term row (column j)) = some result) :=
  directSumDecision 52 24 masks params
    (directCell_eq 52 24 masks params) count row column result

@[instance_reducible] private def replayPrefixDecision (count row : ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (term row) = some result) :=
  replayBlockDecision count row id result

attribute [local instance] replayPrefixDecision replayBlockDecision

private theorem b5_0 : sumRange 4 (term 5) = some ⟨101087730191, 105269358073, 101026886424,
    105346118304⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨101087730191, 105269358073, 101026886424,
    105346118304⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨100650397530, 104835213125,
    100601591843, 104924397361⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨201738127721, 210104571198, 201628478267,
    210270515665⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨99787203509, 103978215530,
    99762236932, 104092005046⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨301525331230, 314082786728, 301390715199,
    314362520711⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨98507221791, 102707087993,
    98517428831, 102857186213⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨400032553021, 416789874721, 399908144030,
    417219706924⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 4 (fun j ↦ term 5 (16 + j)) = some ⟨96823892553, 101034761512,
    96879926486, 101232173738⟩ := by
  decide +kernel
private theorem part5_20 : sumRange 20 (term 5) = some ⟨496856445574, 517824636233, 496788070516,
    518451880662⟩ := appendBlock (f := term 5) (n := 16) (k := 4) part5_16 b5_16
private theorem b5_20 : sumRange 4 (fun j ↦ term 5 (20 + j)) = some ⟨94754643341, 98978015892,
    94866282761, 99232850427⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨591611088915, 616802652125, 591654353277, 617684731089⟩ := appendBlock
    (f := term 5) (n := 20) (k := 4) part5_20 b5_20
private theorem b6_0 : sumRange 4 (term 6) = some ⟨113166596819, 118171371673, 113252577631,
    118428196425⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨113166596819, 118171371673, 113252577631,
    118428196425⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨112501643296, 117509293402,
    112605091411, 117784160613⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨225668240115, 235680665075, 225857669042,
    236212357038⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨111190087792, 116203157015,
    111327997027, 116513622594⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨336858327907, 351883822090, 337185666069,
    352725979632⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨109250811656, 114271199336,
    109439249424, 114633866850⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨446109139563, 466155021426, 446624915493,
    467359846482⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 4 (fun j ↦ term 6 (16 + j)) = some ⟨106711616473, 111740299430,
    106965310593, 112170394515⟩ := by
  decide +kernel
private theorem part6_20 : sumRange 20 (term 6) = some ⟨552820756036, 577895320856, 553590226086,
    579530240997⟩ := appendBlock (f := term 6) (n := 16) (k := 4) part6_16 b6_16
private theorem b6_20 : sumRange 4 (fun j ↦ term 6 (20 + j)) = some ⟨103609809480, 108646613567,
    103941791375, 109157615392⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨656430565516, 686541934423, 657532017461, 688687856389⟩ := appendBlock
    (f := term 6) (n := 20) (k := 4) part6_20 b6_20
private theorem b7_0 : sumRange 4 (term 7) = some ⟨122447451216, 128286846532, 122741639759,
    128788794122⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨122447451216, 128286846532, 122741639759,
    128788794122⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨121515682268, 127355641717,
    121832737924, 127881227020⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨243963133484, 255642488249, 244574377683,
    256670021142⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨119680556290, 125521139740,
    120042535869, 126093164033⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨363643689774, 381163627989, 364616913552,
    382763185175⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨116977506329, 122817802344,
    117404891192, 123457439976⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨480621196103, 503981430333, 482021804744,
    506220625151⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 4 (fun j ↦ term 7 (16 + j)) = some ⟨113457592080, 119295321787,
    113968609512, 120021417842⟩ := by
  decide +kernel
private theorem part7_20 : sumRange 20 (term 7) = some ⟨594078788183, 623276752120, 595990414256,
    626242042993⟩ := appendBlock (f := term 7) (n := 16) (k := 4) part7_16 b7_16
private theorem b7_20 : sumRange 4 (fun j ↦ term 7 (20 + j)) = some ⟨109186795593, 115018014665,
    109796860958, 115846505795⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨703265583776, 738294766785, 705787275214, 742088548788⟩ := appendBlock
    (f := term 7) (n := 20) (k := 4) part7_20 b7_20
private theorem b8_0 : sumRange 4 (term 8) = some ⟨128752030003, 135425694216, 129313152122,
    136235391085⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨128752030003, 135425694216, 129313152122,
    136235391085⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨127531799986, 134200636180,
    128120225238, 135038567497⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨256283829989, 269626330396, 257433377360,
    271273958582⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨125132753269, 131791314868,
    125774570745, 132684454555⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨381416583258, 401417645264, 383207948105,
    403958413137⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨121612590898, 128254254239,
    122331544219, 129227140116⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨503029174156, 529671899503, 505539492324,
    533185553253⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 4 (fun j ↦ term 8 (16 + j)) = some ⟨117054512912, 123671031963,
    117871025719, 124744751625⟩ := by
  decide +kernel
private theorem part8_20 : sumRange 20 (term 8) = some ⟨620083687068, 653342931466, 623410518043,
    657930304878⟩ := appendBlock (f := term 8) (n := 16) (k := 4) part8_16 b8_16
private theorem b8_20 : sumRange 4 (fun j ↦ term 8 (20 + j)) = some ⟨111563374472, 118144589295,
    112493791687, 119335988210⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨731647061540, 771487520761, 735904309730, 777266293088⟩ := appendBlock
    (f := term 8) (n := 20) (k := 4) part8_20 b8_20
private theorem b9_0 : sumRange 4 (term 9) = some ⟨131994836977, 139486356725, 132875050592,
    140659940096⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨131994836977, 139486356725, 132875050592,
    140659940096⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨130485673130, 137962831102,
    131395617797, 139167144637⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨262480510107, 277449187827, 264270668389,
    279827084733⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨127525448460, 134973346573,
    128493254204, 136237445095⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨390005958567, 412422534400, 392763922593,
    416064529828⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨123198829681, 130601568199,
    124249550631, 131951287571⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨513204788248, 543024102599, 517013473224,
    548015817399⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 4 (fun j ↦ term 9 (16 + j)) = some ⟨117627124183, 124967469373,
    118781501889, 126424131602⟩ := by
  decide +kernel
private theorem part9_20 : sumRange 20 (term 9) = some ⟨630831912431, 667991571972, 635794975113,
    674439949001⟩ := appendBlock (f := term 9) (n := 16) (k := 4) part9_16 b9_16
private theorem b9_20 : sumRange 4 (fun j ↦ term 9 (20 + j)) = some ⟨110961732027, 118220962231,
    112235282773, 119800418836⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨741793644458, 786212534203, 748030257886, 794240367837⟩ := appendBlock
    (f := term 9) (n := 20) (k := 4) part9_20 b9_20

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B024
