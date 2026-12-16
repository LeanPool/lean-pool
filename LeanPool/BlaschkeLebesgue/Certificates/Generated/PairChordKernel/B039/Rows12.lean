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

/-! Checked quadrature rows 12 through 19 of parameter rectangle B039. -/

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

private theorem b12_0 : sumRange 4 (term 12) = some ⟨163394321408, 179631089228, 167975521011,
    184943847895⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨163394321408, 179631089228, 167975521011,
    184943847895⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨158937165169, 174861560471,
    163468216999, 180120094823⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨322331486577, 354492649699, 331443738010,
    365063942718⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨150304443997, 165637030478,
    154745191725, 170796750710⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨472635930574, 520129680177, 486188929735,
    535860693428⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨137900270765, 152418217136,
    142225862742, 157449343987⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨610536201339, 672547897313, 628414792477,
    693310037415⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 4 (fun j ↦ term 12 (16 + j)) = some ⟨122326992716, 135873676379,
    126526655200, 140760168744⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨732863194055, 808421573692, 754941447677, 834070206159⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 4) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨141706768107, 158381636451, 146856343209,
    164374444702⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨141706768107, 158381636451, 146856343209,
    164374444702⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨137857218191, 154129025812,
    142900732316, 160005551156⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨279563986298, 312510662263, 289757075525,
    324379995858⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨130319126205, 145836397411,
    135172792580, 151503095567⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨409883112503, 458347059674, 424929868105,
    475883091425⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨119281840784, 133779984117,
    123896638829, 139179023434⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨529164953287, 592127043791, 548826506934,
    615062114859⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 4 (fun j ↦ term 13 (16 + j)) = some ⟨105128461367, 118440999082,
    109489013651, 123549575206⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨634293414654, 710568042873, 658315520585, 738611690065⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 4) part13_16 b13_16
private theorem b14_0 : sumRange 4 (term 14) = some ⟨117212428494, 133909204156, 122776979524,
    140432295088⟩ := by
  decide +kernel
private theorem part14_4 : sumRange 4 (term 14) = some ⟨117212428494, 133909204156, 122776979524,
    140432295088⟩ := b14_0
private theorem b14_4 : sumRange 4 (fun j ↦ term 14 (4 + j)) = some ⟨114362194551, 130576302397,
    119762147437, 136915714449⟩ := by
  decide +kernel
private theorem part14_8 : sumRange 8 (term 14) = some ⟨231574623045, 264485506553, 242539126961,
    277348009537⟩ := appendBlock (f := term 14) (n := 4) (k := 4) part14_4 b14_4
private theorem b14_8 : sumRange 4 (fun j ↦ term 14 (8 + j)) = some ⟨108604723966, 123924137300,
    113712573702, 129935481004⟩ := by
  decide +kernel
private theorem part14_12 : sumRange 12 (term 14) = some ⟨340179347011, 388409643853, 356251700663,
    407283490541⟩ := appendBlock (f := term 14) (n := 8) (k := 4) part14_8 b14_8
private theorem b14_12 : sumRange 4 (fun j ↦ term 14 (12 + j)) = some ⟨99763724232, 113893530773,
    104509645310, 119493847751⟩ := by
  decide +kernel
private theorem part14_16 : sumRange 16 (term 14) = some ⟨439943071243, 502303174626, 460761345973,
    526777338292⟩ := appendBlock (f := term 14) (n := 12) (k := 4) part14_12 b14_12
private theorem b14_16 : sumRange 4 (fun j ↦ term 14 (16 + j)) = some ⟨87821248109, 100595126779,
    92191023957, 105761404680⟩ := by
  decide +kernel
theorem row14 : row 14 = some ⟨527764319352, 602898301405, 552952369930, 632538742972⟩ :=
    appendBlock (f := term 14) (n := 16) (k := 4) part14_16 b14_16
private theorem b15_0 : sumRange 4 (term 15) = some ⟨91015279336, 107251791474, 96791703780,
    114103092815⟩ := by
  decide +kernel
private theorem part15_4 : sumRange 4 (term 15) = some ⟨91015279336, 107251791474, 96791703780,
    114103092815⟩ := b15_0
private theorem b15_4 : sumRange 4 (fun j ↦ term 15 (4 + j)) = some ⟨89515221569, 105217712668,
    95075057521, 111821358305⟩ := by
  decide +kernel
private theorem part15_8 : sumRange 8 (term 15) = some ⟨180530500905, 212469504142, 191866761301,
    225924451120⟩ := appendBlock (f := term 15) (n := 4) (k := 4) part15_4 b15_4
private theorem b15_8 : sumRange 4 (fun j ↦ term 15 (8 + j)) = some ⟨86130031480, 100848679054,
    91308301709, 107013908414⟩ := by
  decide +kernel
private theorem part15_12 : sumRange 12 (term 15) = some ⟨266660532385, 313318183196, 283175063010,
    332938359534⟩ := appendBlock (f := term 15) (n := 8) (k := 4) part15_8 b15_8
private theorem b15_12 : sumRange 4 (fun j ↦ term 15 (12 + j)) = some ⟨80144503851, 93568223185,
    84856074063, 99192538616⟩ := by
  decide +kernel
private theorem part15_16 : sumRange 16 (term 15) = some ⟨346805036236, 406886406381, 368031137073,
    432130898150⟩ := appendBlock (f := term 15) (n := 12) (k := 4) part15_12 b15_12
private theorem b15_16 : sumRange 4 (fun j ↦ term 15 (16 + j)) = some ⟨71174438414, 83142494653,
    75410394083, 88208313673⟩ := by
  decide +kernel
theorem row15 : row 15 = some ⟨417979474650, 490028901034, 443441531156, 520339211823⟩ :=
    appendBlock (f := term 15) (n := 16) (k := 4) part15_16 b15_16
private theorem b16_0 : sumRange 4 (term 16) = some ⟨64233235955, 79468014485, 69971981329,
    86396068744⟩ := by
  decide +kernel
private theorem part16_4 : sumRange 4 (term 16) = some ⟨64233235955, 79468014485, 69971981329,
    86396068744⟩ := b16_0
private theorem b16_4 : sumRange 4 (fun j ↦ term 16 (4 + j)) = some ⟨64329629353, 79028302378,
    69818195592, 85659686750⟩ := by
  decide +kernel
private theorem part16_8 : sumRange 8 (term 16) = some ⟨128562865308, 158496316863, 139790176921,
    172055755494⟩ := appendBlock (f := term 16) (n := 4) (k := 4) part16_4 b16_4
private theorem b16_8 : sumRange 4 (fun j ↦ term 16 (8 + j)) = some ⟨63748422453, 77457848266,
    68797528960, 83567037223⟩ := by
  decide +kernel
private theorem part16_12 : sumRange 12 (term 16) = some ⟨192311287761, 235954165129, 208587705881,
    255622792717⟩ := appendBlock (f := term 16) (n := 8) (k := 4) part16_8 b16_8
private theorem b16_12 : sumRange 4 (fun j ↦ term 16 (12 + j)) = some ⟨61215479716, 73622025416,
    65730554657, 79093633416⟩ := by
  decide +kernel
private theorem part16_16 : sumRange 16 (term 16) = some ⟨253526767477, 309576190545, 274318260538,
    334716426133⟩ := appendBlock (f := term 16) (n := 12) (k := 4) part16_12 b16_12
private theorem b16_16 : sumRange 4 (fun j ↦ term 16 (16 + j)) = some ⟨28753486662, 34412931532,
    30806795340, 36903241427⟩ := by
  decide +kernel
theorem row16 : row 16 = some ⟨282280254139, 343989122077, 305125055878, 371619667560⟩ :=
    appendBlock (f := term 16) (n := 16) (k := 4) part16_16 b16_16
private theorem b17_0 : sumRange 4 (term 17) = some ⟨38000513514, 51641308938, 43410335949,
    58349790833⟩ := by
  decide +kernel
private theorem part17_4 : sumRange 4 (term 17) = some ⟨38000513514, 51641308938, 43410335949,
    58349790833⟩ := b17_0
private theorem b17_4 : sumRange 4 (fun j ↦ term 17 (4 + j)) = some ⟨39859493288, 53035704981,
    45018185144, 59427538904⟩ := by
  decide +kernel
private theorem part17_8 : sumRange 8 (term 17) = some ⟨77860006802, 104677013919, 88428521093,
    117777329737⟩ := appendBlock (f := term 17) (n := 4) (k := 4) part17_4 b17_4
private theorem b17_8 : sumRange 4 (fun j ↦ term 17 (8 + j)) = some ⟨42367546113, 54668363000,
    47081560159, 60502131001⟩ := by
  decide +kernel
private theorem part17_12 : sumRange 12 (term 17) = some ⟨120227552915, 159345376919, 135510081252,
    178279460738⟩ := appendBlock (f := term 17) (n := 8) (k := 4) part17_8 b17_8
private theorem b17_12 : sumRange 4 (fun j ↦ term 17 (12 + j)) = some ⟨43561234273, 54679489244,
    47730442071, 59832371643⟩ := by
  decide +kernel
private theorem part17_16 : sumRange 16 (term 17) = some ⟨163788787188, 214024866163, 183240523323,
    238111832381⟩ := appendBlock (f := term 17) (n := 12) (k := 4) part17_12 b17_12
private theorem b17_16 : sumRange 4 (fun j ↦ term 17 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row17 : row 17 = some ⟨163788787188, 214024866163, 183240523323, 238111832381⟩ :=
    appendBlock (f := term 17) (n := 16) (k := 4) part17_16 b17_16
private theorem b18_0 : sumRange 4 (term 18) = some ⟨13583038582, 24996689867, 18336922916,
    31150186508⟩ := by
  decide +kernel
private theorem part18_4 : sumRange 4 (term 18) = some ⟨13583038582, 24996689867, 18336922916,
    31150186508⟩ := b18_0
private theorem b18_4 : sumRange 4 (fun j ↦ term 18 (4 + j)) = some ⟨17151231978, 28272383707,
    21701867930, 34134493506⟩ := by
  decide +kernel
private theorem part18_8 : sumRange 8 (term 18) = some ⟨30734270560, 53269073574, 40038790846,
    65284680014⟩ := appendBlock (f := term 18) (n := 4) (k := 4) part18_4 b18_4
private theorem b18_8 : sumRange 4 (fun j ↦ term 18 (8 + j)) = some ⟨22697283307, 33212733699,
    26873049651, 38551756587⟩ := by
  decide +kernel
private theorem part18_12 : sumRange 12 (term 18) = some ⟨53431553867, 86481807273, 66911840497,
    103836436601⟩ := appendBlock (f := term 18) (n := 8) (k := 4) part18_8 b18_8
private theorem b18_12 : sumRange 4 (fun j ↦ term 18 (12 + j)) = some ⟨6521476694, 9019202845,
    7492556169, 10254583062⟩ := by
  decide +kernel
private theorem part18_16 : sumRange 16 (term 18) = some ⟨59953030561, 95501010118, 74404396666,
    114091019663⟩ := appendBlock (f := term 18) (n := 12) (k := 4) part18_12 b18_12
private theorem b18_16 : sumRange 4 (fun j ↦ term 18 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row18 : row 18 = some ⟨59953030561, 95501010118, 74404396666, 114091019663⟩ := appendBlock
    (f := term 18) (n := 16) (k := 4) part18_16 b18_16
private theorem b19_0 : sumRange 4 (term 19) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part19_4 : sumRange 4 (term 19) = some ⟨0, 0, 0, 0⟩ := b19_0
private theorem b19_4 : sumRange 4 (fun j ↦ term 19 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part19_8 : sumRange 8 (term 19) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 19)
    (n := 4) (k := 4) part19_4 b19_4
private theorem b19_8 : sumRange 4 (fun j ↦ term 19 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part19_12 : sumRange 12 (term 19) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 19)
    (n := 8) (k := 4) part19_8 b19_8
private theorem b19_12 : sumRange 4 (fun j ↦ term 19 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part19_16 : sumRange 16 (term 19) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 19)
    (n := 12) (k := 4) part19_12 b19_12
private theorem b19_16 : sumRange 4 (fun j ↦ term 19 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row19 : row 19 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 19) (n := 16) (k := 4)
    part19_16 b19_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B039
