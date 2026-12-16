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

/-! Checked quadrature rows 7 through 13 of parameter rectangle B036. -/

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

private theorem b7_0 : sumRange 4 (term 7) = some ⟨221590655493, 229115254647, 222643170874,
    230438389760⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨221590655493, 229115254647, 222643170874,
    230438389760⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨216514794647, 223999660200,
    217652500972, 225408938527⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨438105450140, 453114914847, 440295671846,
    455847328287⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨206722122907, 214126853886,
    208021833785, 215699839710⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨644827573047, 667241768733, 648317505631,
    671547167997⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨192722436051, 200005556007,
    194245402818, 201803881136⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨837550009098, 867247324740, 842562908449,
    873351049133⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 2 (fun j ↦ term 7 (16 + j)) = some ⟨89984321870, 93567025169,
    90843119098, 94564271810⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨927534330968, 960814349909, 933406027547, 967915320943⟩ := appendBlock
    (f := term 7) (n := 16) (k := 2) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨216335781706, 224759538621, 218103684317,
    226852026037⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨216335781706, 224759538621, 218103684317,
    226852026037⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨210360879815, 218703337707,
    212204666935, 220871943252⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨426696661521, 443462876328, 430308351252,
    447723969289⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨198887110719, 207069968834,
    200874074175, 209381946082⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨625583772240, 650532845162, 631182425427,
    657105915371⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨182605740921, 190556210440,
    184787138111, 193062303504⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨808189513161, 841089055602, 815969563538,
    850168218875⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 2 (fun j ↦ term 8 (16 + j)) = some ⟨83948224054, 87815529092,
    85122118649, 89151336945⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨892137737215, 928904584694, 901091682187, 939319555820⟩ := appendBlock
    (f := term 8) (n := 16) (k := 2) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨202576259793, 211741801445, 205102458365,
    214649763046⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨202576259793, 211741801445, 205102458365,
    214649763046⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨196122562736, 205150273174,
    198695284841, 208103374288⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨398698822529, 416892074619, 403797743206,
    422753137334⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨183765459958, 192528248320,
    186426557056, 195566707943⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨582464282487, 609420322939, 590224300262,
    618319845277⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨166299384914, 174688924590,
    169080996215, 177842855656⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨748763667401, 784109247529, 759305296477,
    796162700933⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 2 (fun j ↦ term 9 (16 + j)) = some ⟨75290459427, 79317589963,
    76732608631, 80943265161⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨824054126828, 863426837492, 836037905108, 877105966094⟩ := appendBlock
    (f := term 9) (n := 16) (k := 2) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨181448591083, 191133245434, 184708293770,
    194833605075⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨181448591083, 191133245434, 184708293770,
    194833605075⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨175099329286, 184579006754,
    178355793393, 188271895700⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨356547920369, 375712252188, 363064087163,
    383105500775⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨162926082357, 172019006938,
    166181349307, 175702249971⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨519474002726, 547731259126, 529245436470,
    558807750746⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨145650961889, 154214536205,
    148912970329, 157891962030⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨665124964615, 701945795331, 678158406799,
    716699712776⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 2 (fun j ↦ term 10 (16 + j)) = some ⟨65035752747, 69086731226,
    66672206553, 70924970326⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨730160717362, 771032526557, 744830613352, 787624683102⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 2) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨154467195864, 164380753814, 158360818963,
    168773699607⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨154467195864, 164380753814, 158360818963,
    168773699607⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨148903578748, 158543671945,
    152728287845, 162859088199⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨303370774612, 322924425759, 311089106808,
    331632787806⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨138116808537, 147249191966,
    141825572700, 151432174548⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨441487583149, 470173617725, 452914679508,
    483064962354⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨122528908743, 130983717425,
    126105730588, 135011727708⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨564016491892, 601157335150, 579020410096,
    618076690062⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 2 (fun j ↦ term 11 (16 + j)) = some ⟨54087203218, 58026732097,
    55828152151, 59983044017⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨618103695110, 659184067247, 634848562247, 678059734079⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 2) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨123436320614, 133222409123, 127786819449,
    138128338569⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨123436320614, 133222409123, 127786819449,
    138128338569⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨119347818674, 128805282159,
    123557921327, 133556052941⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨242784139288, 262027691282, 251344740776,
    271684391510⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨111133560035, 119988386770,
    115106072099, 124474268736⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨353917699323, 382016078052, 366450812875,
    396158660246⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨98527462313, 106593556313,
    102227465251, 110770711275⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨452445161636, 488609634365, 468678278126,
    506929371521⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 2 (fun j ↦ term 12 (16 + j)) = some ⟨43229508252, 46934182167,
    44981137689, 48909085919⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨495674669888, 535543816532, 513659415815, 555838457440⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 2) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨90364370709, 99605181312, 94918805742,
    104765968062⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨90364370709, 99605181312, 94918805742,
    104765968062⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨88300373135, 97190789030,
    92653097449, 102127091867⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨178664743844, 196795970342, 187571903191,
    206893059929⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨83568927337, 91819505645,
    87581641443, 96375066415⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨262233671181, 288615475987, 275153544634,
    303268126344⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨75164907352, 82584732545,
    78790872274, 86702106481⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨337398578533, 371200208532, 353944416908,
    389970232825⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 2 (fun j ↦ term 13 (16 + j)) = some ⟨33130233629, 36497609300,
    34805329823, 38397695061⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨370528812162, 407697817832, 388749746731, 428367927886⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 2) part13_16 b13_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B036
