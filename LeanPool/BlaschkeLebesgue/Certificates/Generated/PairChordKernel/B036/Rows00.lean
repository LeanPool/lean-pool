/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B036.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 6 of parameter rectangle B036. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B036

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨23611884668, 24082094567, 23488941664,
    23972252592⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨23611884668, 24082094567, 23488941664,
    23972252592⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨23578622225, 24048853219,
    23455759210, 23939092369⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨47190506893, 48130947786, 46944700874,
    47911344961⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨23517058491, 23987331653,
    23394355411, 23877733014⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨70707565384, 72118279439, 70339056285,
    71789077975⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨23426516507, 23896852861,
    23304053219, 23787497431⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨94134081891, 96015132300, 93643109504,
    95576575406⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 2 (fun j ↦ term 0 (16 + j)) = some ⟨11669985534, 11905183963,
    11608868737, 11850622730⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨105804067425, 107920316263, 105251978241, 107427198136⟩ := appendBlock
    (f := term 0) (n := 16) (k := 2) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨70085271230, 71504388569, 69744220701,
    71203272514⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨70085271230, 71504388569, 69744220701,
    71203272514⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨69964125343, 71383766013,
    69625163525, 71084768615⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨140049396573, 142888154582, 139369384226,
    142288041129⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨69734048913, 71154731101,
    69399254688, 70859961098⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨209783445486, 214042885683, 208768638914,
    213148002227⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨69393053823, 70815285478,
    69064486495, 70526831850⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨279176499309, 284858171161, 277833125409,
    283674834077⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 2 (fun j ↦ term 1 (16 + j)) = some ⟨34533175640, 35245027222,
    34371862872, 35103814061⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨313709674949, 320103198383, 312204988281, 318778648138⟩ := appendBlock
    (f := term 1) (n := 16) (k := 2) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨113221579741, 115612910537, 112742809586,
    115202764949⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨113221579741, 115612910537, 112742809586,
    115202764949⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨112829684296, 115223027349,
    112359948684, 114822047455⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨226051264037, 230835937886, 225102758270,
    230024812404⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨112068343441, 114465651747,
    111616559987, 114082885140⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨338119607478, 345301589633, 336719318257,
    344107697544⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨110937491137, 113340600746,
    110512346139, 112984861339⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨449057098615, 458642190379, 447231664396,
    457092558883⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 2 (fun j ↦ term 2 (16 + j)) = some ⟨54929306461, 56133565010,
    54729347528, 55968493601⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨503986405076, 514775755389, 501961011924, 513061052484⟩ := appendBlock
    (f := term 2) (n := 16) (k := 2) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨151022321530, 154417756721, 150530279084,
    154025997669⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨151022321530, 154417756721, 150530279084,
    154025997669⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨150099574093, 153498955704,
    149629849637, 153129843279⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨301121895623, 307916712425, 300160128721,
    307155840948⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨148295444589, 151702451678,
    147869798683, 151378068708⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨449417340212, 459619164103, 448029927404,
    458533909656⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨145627544944, 149045335606,
    145266646363, 148786660427⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨595044885156, 608664499709, 593296573767,
    607320570083⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 2 (fun j ↦ term 3 (16 + j)) = some ⟨71549784131, 73263511148,
    71399653802, 73164944416⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨666594669287, 681928010857, 664696227569, 680485514499⟩ := appendBlock
    (f := term 3) (n := 16) (k := 2) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨181801147359, 186231532740, 181451026935,
    186017245433⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨181801147359, 186231532740, 181451026935,
    186017245433⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨180067470056, 184502209258,
    179758312324, 184329493434⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨361868617415, 370733741998, 361209339259,
    370346738867⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨176678639793, 181121362412,
    176449752676, 181030112719⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨538547257208, 551855104410, 537659091935,
    551376851586⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨171702099217, 176155047826,
    171589590375, 176181915025⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨710249356425, 728010152236, 709248682310,
    727558766611⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 2 (fun j ↦ term 4 (16 + j)) = some ⟨83514383405, 85744876319,
    83511844553, 85812830194⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨793763739830, 813755028555, 792760526863, 813371596805⟩ := appendBlock
    (f := term 4) (n := 16) (k := 2) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨204277452541, 209760594747, 204238401121,
    209897472598⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨204277452541, 209760594747, 204238401121,
    209897472598⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨201499119566, 206982175522,
    201521554220, 207181444776⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨405776572107, 416742770269, 405759955341,
    417078917374⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨196085816034, 201567356452,
    196227621180, 201887749614⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨601862388141, 618310126721, 601987576521,
    618966666988⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨188203483874, 193679564806,
    188515678484, 194172837556⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨790065872015, 811989691527, 790503255005,
    813139504544⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 2 (fun j ↦ term 5 (16 + j)) = some ⟨90437151710, 93171005892,
    90670546087, 93496060924⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨880503023725, 905160697419, 881173801092, 906635565468⟩ := appendBlock
    (f := term 5) (n := 16) (k := 2) part5_16 b5_16
private theorem b6_0 : sumRange 4 (term 6) = some ⟨217642342258, 224169903309, 218078746361,
    224827194995⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨217642342258, 224169903309, 218078746361,
    224827194995⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨213695569712, 220209651189,
    214210361099, 220946417210⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨431337911970, 444379554498, 432289107460,
    445773612205⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨206041670538, 212527142197,
    206707081902, 213416583452⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨637379582508, 656906696695, 638996189362,
    659190195657⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨194999975129, 201438714074,
    195876678028, 202542244521⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨832379557637, 858345410769, 834872867390,
    861732440178⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 2 (fun j ↦ term 6 (16 + j)) = some ⟨92420170562, 95615325682,
    92952524852, 96262291696⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨924799728199, 953960736451, 927825392242, 957994731874⟩ := appendBlock
    (f := term 6) (n := 16) (k := 2) part6_16 b6_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B036
