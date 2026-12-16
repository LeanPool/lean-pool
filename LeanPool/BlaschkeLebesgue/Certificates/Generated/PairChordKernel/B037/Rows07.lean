/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B037.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 7 through 13 of parameter rectangle B037. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B037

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

private theorem b7_0 : sumRange 4 (term 7) = some ⟨229126210336, 236559262113, 230449345452,
    238140729646⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨229126210336, 236559262113, 230449345452,
    238140729646⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨224014045489, 231410603170,
    225423323817, 233079468023⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨453140255825, 467969865283, 455872669269,
    471220197669⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨214146163350, 221468835767,
    215719149174, 223303700803⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨667286419175, 689438701050, 671591818443,
    694523898472⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨200031881043, 207241775254,
    201830206172, 209304913635⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨867318300218, 896680476304, 873422024615,
    903828812107⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 2 (fun j ↦ term 7 (16 + j)) = some ⟨93583858980, 97133916741,
    94581105620, 98264730514⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨960902159198, 993814393045, 968003130235, 1002093542621⟩ :=
    appendBlock (f := term 7) (n := 16) (k := 2) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨224770026938, 233119565260, 226862514354,
    235524786892⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨224770026938, 233119565260, 226862514354,
    235524786892⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨218717902667, 226990559329,
    220886508213, 229472590718⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨443487929605, 460110124589, 447749022567,
    464997377610⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨207090577788, 215211991180,
    209402555037, 217838469381⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨650578507393, 675322115769, 657151577604,
    682835846991⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨190584607900, 198485078127,
    193090700964, 201306588625⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨841163115293, 873807193896, 850242278568,
    884142435616⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 2 (fun j ↦ term 8 (16 + j)) = some ⟨87834305476, 91681582387,
    89170113329, 93175214217⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨928997420769, 965488776283, 939412391897, 977317649833⟩ := appendBlock
    (f := term 8) (n := 16) (k := 2) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨211752121134, 220874168377, 214660082733,
    224153514151⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨211752121134, 220874168377, 214660082733,
    224153514151⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨205165260887, 214154685903,
    208118362000, 217478419295⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨416917382021, 435028854280, 422778444733,
    441631933446⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨192549416201, 201283550819,
    195587875823, 204690815510⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨609466798222, 636312405099, 618366320556,
    646322748956⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨174720386651, 183093987716,
    177874317716, 186613295072⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨784187184873, 819406392815, 796240638272,
    832936044028⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 2 (fun j ↦ term 9 (16 + j)) = some ⟨79339304934, 83363775041,
    80964980131, 85170198443⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨863526489807, 902770167856, 877205618403, 918106242471⟩ := appendBlock
    (f := term 9) (n := 16) (k := 2) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨191141751333, 200829043511, 194842110975,
    204962393744⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨191141751333, 200829043511, 194842110975,
    204962393744⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨184592947683, 194080228781,
    188285836627, 198202667282⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨375734699016, 394909272292, 383127947602,
    403165061026⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨172040358071, 181149822914,
    175723601105, 185255618033⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨547775057087, 576059095206, 558851548707,
    588420679059⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨154250117614, 162841517088,
    157927543439, 166930827769⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨702025174701, 738900612294, 716779092146,
    755351506828⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 2 (fun j ↦ term 10 (16 + j)) = some ⟨69109819676, 73179196413,
    70948058776, 75218233392⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨771134994377, 812079808707, 787727150922, 830569740220⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 2) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨164386881039, 174366298366, 168779826834,
    179255048129⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨164386881039, 174366298366, 168779826834,
    179255048129⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨158556104563, 168264859799,
    162871520817, 173068346644⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨322942985602, 342631158165, 331651347651,
    352323394773⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨147273064372, 156478952691,
    151456046955, 161135084544⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨470216049974, 499110110856, 483107394606,
    513458479317⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨131021241363, 139555241910,
    135049251646, 144035311953⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨601237291337, 638665352766, 618156646252,
    657493791270⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 2 (fun j ↦ term 11 (16 + j)) = some ⟨58067833245, 62049021618,
    60024145165, 64221888033⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨659305124582, 700714374384, 678180791417, 721715679303⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 2) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨133225697940, 143159184973, 138131627387,
    148622780038⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨133225697940, 143159184973, 138131627387,
    148622780038⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨128817467561, 138419951872,
    133568238344, 143714457703⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨262043165501, 281579136845, 271699865731,
    292337237741⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨120015269861, 129010858220,
    124501151828, 134014588158⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨382058435362, 410589995065, 396201017559,
    426351825899⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨106667877566, 114869287904,
    110845032528, 119529692096⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨488726312928, 525459282969, 507046050087,
    545881517995⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 2 (fun j ↦ term 12 (16 + j)) = some ⟨46974699389, 50744781395,
    48949603141, 52946586956⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨535701012317, 576204064364, 555995653228, 598828104951⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 2) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨99606383827, 109095139131, 104767170577,
    114872009153⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨99606383827, 109095139131, 104767170577,
    114872009153⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨97234761409, 106361287350,
    102171064245, 111891447426⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨196841145236, 215456426481, 206938234822,
    226763456579⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨91882581734, 100349253727,
    96438142503, 105458774979⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨288723726970, 315805680208, 303376377325,
    332222231558⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨82655593098, 90268340535,
    86772967036, 94889024510⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨371379320068, 406074020743, 390149344361,
    427111256068⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 2 (fun j ↦ term 13 (16 + j)) = some ⟨36535681675, 39990978702,
    38435767436, 42122217397⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨407915001743, 446064999445, 428585111797, 469233473465⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 2) part13_16 b13_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B037
