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

/-! Checked quadrature rows 6 through 12 of parameter rectangle B013. -/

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

private theorem b6_0 : sumRange 4 (term 6) = some ⟨120757446110, 131142991027, 118615888393,
    129536929530⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨120757446110, 131142991027, 118615888393,
    129536929530⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨118698729854, 129059568233,
    116605357500, 127500895299⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨239456175964, 260202559260, 235221245893,
    257037824829⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨114692963217, 125003311740,
    112693679861, 123537079558⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨354149139181, 385205871000, 347914925754,
    380574904387⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨108871816851, 119103920224,
    107008157696, 117770709870⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨463020956032, 504309791224, 454923083450,
    498345614257⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 4 (fun j ↦ term 6 (16 + j)) = some ⟨101422448148, 111546016869,
    99729857453, 110380180088⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨564443404180, 615855808093, 554652940903, 608725794345⟩ := appendBlock
    (f := term 6) (n := 16) (k := 4) part6_16 b6_16
private theorem b7_0 : sumRange 4 (term 7) = some ⟨121042160386, 132785235633, 118936918477,
    131290109520⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨121042160386, 132785235633, 118936918477,
    131290109520⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨118404479008, 130092716868,
    116359962296, 128656305092⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨239446639394, 262877952501, 235296880773,
    259946414612⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨113292962048, 124871350741,
    111366367292, 123548800570⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨352739601442, 387749303242, 346663248065,
    383495215182⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨105918004014, 117331331324,
    104159831101, 116171024435⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨458657605456, 505080634566, 450823079166,
    499666239617⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 4 (fun j ↦ term 7 (16 + j)) = some ⟨96569376634, 107762475284,
    95020925455, 106803510116⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨555226982090, 612843109850, 545844004621, 606469749733⟩ := appendBlock
    (f := term 7) (n := 16) (k := 4) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨115843641491, 128722677148, 113875895887,
    127430564542⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨115843641491, 128722677148, 113875895887,
    127430564542⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨112751166500, 125530667945,
    110852849079, 124304064305⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨228594807991, 254253345093, 224728744966,
    251734628847⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨106781338226, 119364560344,
    105017271425, 118264417724⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨335376146217, 373617905437, 329746016391,
    369999046571⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨98215167856, 110510646564,
    96641464250, 109589305434⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨433591314073, 484128552001, 426387480641,
    479588352005⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 4 (fun j ↦ term 8 (16 + j)) = some ⟨87449101651, 99372663770,
    86109993518, 98670733181⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨521040415724, 583501215771, 512497474159, 578259085186⟩ := appendBlock
    (f := term 8) (n := 16) (k := 4) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨105750975439, 119456701399, 104005943785,
    118439471706⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨105750975439, 119456701399, 104005943785,
    118439471706⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨102423947532, 115972652641,
    100750986638, 115020968141⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨208174922971, 235429354040, 204756930423,
    233460439847⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨96015098048, 109258481497,
    94481323226, 108433185879⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨304190021019, 344687835537, 299238253649,
    341893625726⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨86849662766, 99655267776,
    85512720748, 99008211373⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨391039683785, 444343103313, 384750974397,
    440901837099⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 4 (fun j ↦ term 9 (16 + j)) = some ⟨75385436902, 87641194531,
    74289890247, 87211783768⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨466425120687, 531984297844, 459040864644, 528113620867⟩ := appendBlock
    (f := term 9) (n := 16) (k := 4) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨91658078371, 105786348639, 90199397622,
    105089510647⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨91658078371, 105786348639, 90199397622,
    105089510647⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨88389231379, 102296691438,
    86997738782, 101657392238⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨180047309750, 208083040077, 177197136404,
    206746902885⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨82093418958, 95576962430,
    80832354533, 95049399910⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨262140728708, 303660002507, 258029490937,
    301796302795⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨73068244464, 85956081069,
    71992857365, 85587565821⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨335208973172, 389616083576, 330022348302,
    387383868616⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 4 (fun j ↦ term 10 (16 + j)) = some ⟨61745886832, 73904718685,
    60899560100, 73732109958⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨396954860004, 463520802261, 390921908402, 461115978574⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 4) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨74716523923, 88765771677, 73582107506,
    88403986546⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨74716523923, 88765771677, 73582107506,
    88403986546⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨71837803573, 85608432904,
    70757889574, 85288285260⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨146554327496, 174374204581, 144339997080,
    173692271806⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨66258712934, 79500111633,
    65286708359, 79263232564⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨212813040430, 253874316214, 209626705439,
    252955504370⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨58132949280, 70643066219,
    57318665366, 70529423640⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨270945989710, 324517382433, 266945370805,
    323484928010⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 4 (fun j ↦ term 11 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨270945989710, 324517382433, 266945370805, 323484928010⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 4) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨56286957213, 69660402419, 55486454492,
    69614811685⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨56286957213, 69660402419, 55486454492,
    69614811685⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨54102817048, 67164545414,
    53337557332, 67138744671⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨110389774261, 136824947833, 108824011824,
    136753556356⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨49742696453, 62215862741,
    49051585695, 62234887146⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨160132470714, 199040810574, 157875597519,
    198988443502⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨11493487895, 14492881903,
    11337257750, 14508229912⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨171625958609, 213533692477, 169212855269,
    213496673414⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 4 (fun j ↦ term 12 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨171625958609, 213533692477, 169212855269, 213496673414⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 4) part12_16 b12_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B013
