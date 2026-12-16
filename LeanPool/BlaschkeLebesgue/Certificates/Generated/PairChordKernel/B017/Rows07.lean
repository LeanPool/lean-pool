/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B017.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 7 through 17 of parameter rectangle B017. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B017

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

private theorem b7_0 : sumRange 4 (term 7) = some ⟨183071065520, 190645106488, 182598929837,
    190543214198⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨183071065520, 190645106488, 182598929837,
    190543214198⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨178126117335, 185644675818,
    177747055430, 185634839014⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨361197182855, 376289782306, 360345985267,
    376178053212⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨168616578723, 176024907472,
    168415247088, 176190660071⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨529813761578, 552314689778, 528761232355,
    552368713283⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨155062336125, 162307187548,
    155107724146, 162716211790⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨684876097703, 714621877326, 683868956501,
    715084925073⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 2 (fun j ↦ term 7 (16 + j)) = some ⟨71371590347, 74916686780,
    71502763001, 75227914979⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨756247688050, 789538564106, 755371719502, 790312840052⟩ := appendBlock
    (f := term 7) (n := 16) (k := 2) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨173144013316, 181449513202, 173177517411,
    181904957891⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨173144013316, 181449513202, 173177517411,
    181904957891⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨167523398936, 175728463566,
    167645607871, 176269886269⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨340667412252, 357177976768, 340823125282,
    358174844160⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨156762031148, 164771791012,
    157053072271, 165476569456⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨497429443400, 521949767780, 497876197553,
    523651413616⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨141513889501, 149243496548,
    142037724794, 150172820916⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨638943332901, 671193264328, 639913922347,
    673824234532⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 2 (fun j ↦ term 8 (16 + j)) = some ⟨63876984645, 67613667156,
    64240333689, 68175803475⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨702820317546, 738806931484, 704154256036, 742000038007⟩ := appendBlock
    (f := term 8) (n := 16) (k := 2) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨155678326969, 164486357724, 156263526345,
    165540486413⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨155678326969, 164486357724, 156263526345,
    165540486413⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨149886364875, 158538127564,
    150538747504, 159654088627⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨305564691844, 323024485288, 306802273849,
    325194575040⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨138808567415, 147162128844,
    139590449627, 148397129222⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨444373259259, 470186614132, 446392723476,
    473591704262⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨123121850941, 131060061317,
    124085086506, 132461303278⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨567495110200, 601246675449, 570477809982,
    606053007540⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 2 (fun j ↦ term 9 (16 + j)) = some ⟨54497494990, 58282267289,
    55058996176, 59055818428⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨621992605190, 659528942738, 625536806158, 665108825968⟩ := appendBlock
    (f := term 9) (n := 16) (k := 2) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨132234657981, 141243440556, 133354623452,
    142871537118⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨132234657981, 141243440556, 133354623452,
    142871537118⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨126899937310, 135694092325,
    128049286751, 137342659607⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨259134595291, 276937532881, 261403910203,
    280214196725⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨116638063261, 125029373483,
    117850204240, 126723707453⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨375772658552, 401966906364, 379254114443,
    406937904178⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨101959225062, 109803734633,
    103270574837, 111573550383⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨477731883614, 511770640997, 482524689280,
    518511454561⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 2 (fun j ↦ term 10 (16 + j)) = some ⟨44266683577, 47952595060,
    44970134254, 48874751883⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨521998567191, 559723236057, 527494823534, 567386206444⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 2) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨104754793479, 113589877333, 106324177325,
    115695393291⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨104754793479, 113589877333, 106324177325,
    115695393291⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨100534744608, 109108713056,
    102085181321, 111182028676⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨205289538087, 222698590389, 208409358646,
    226877421967⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨92242370353, 100332335391,
    93772620094, 102360720321⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨297531908440, 323030925780, 302181978740,
    329238142288⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨79833698037, 87279519829,
    81365688557, 89276341673⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨377365606477, 410310445609, 383547667297,
    418514483961⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 2 (fun j ↦ term 11 (16 + j)) = some ⟨34098844955, 37548958512,
    34876550534, 38544810325⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨411464451432, 447859404121, 418424217831, 457059294286⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 2) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨75415480281, 83634020357, 77279434250,
    86047312281⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨75415480281, 83634020357, 77279434250,
    86047312281⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨72834879545, 80778375983,
    74632201357, 83107060457⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨148250359826, 164412396340, 151911635607,
    169154372738⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨67404985906, 74840180089,
    69101838166, 77035620787⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨215655345732, 239252576429, 221013473773,
    246189993525⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨58525212218, 65288047215,
    60132818216, 67351654013⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨274180557950, 304540623644, 281146291989,
    313541647538⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 2 (fun j ↦ term 12 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨274180557950, 304540623644, 281146291989, 313541647538⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 2) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨46441571553, 53540214894, 48378678644,
    56021461414⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨46441571553, 53540214894, 48378678644,
    56021461414⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨45916745960, 52785587111,
    47756786503, 55147353505⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨92358317513, 106325802005, 96135465147,
    111168814919⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨44046721614, 50479229956,
    45734258345, 52648646998⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨136405039127, 156805031961, 141869723492,
    163817461917⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨10420577774, 11940501492,
    10817863393, 12450686125⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨146825616901, 168745533453, 152687586885,
    176268148042⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 2 (fun j ↦ term 13 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨146825616901, 168745533453, 152687586885, 176268148042⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 2) part13_16 b13_16
private theorem b14_0 : sumRange 4 (term 14) = some ⟨20492092951, 25917742648, 22220701516,
    28163428035⟩ := by
  decide +kernel
private theorem part14_4 : sumRange 4 (term 14) = some ⟨20492092951, 25917742648, 22220701516,
    28163428035⟩ := b14_0
private theorem b14_4 : sumRange 4 (fun j ↦ term 14 (4 + j)) = some ⟨21984495147, 27316364505,
    23624344575, 29447674498⟩ := by
  decide +kernel
private theorem part14_8 : sumRange 8 (term 14) = some ⟨42476588098, 53234107153, 45845046091,
    57611102533⟩ := appendBlock (f := term 14) (n := 4) (k := 4) part14_4 b14_4
private theorem b14_8 : sumRange 4 (fun j ↦ term 14 (8 + j)) = some ⟨5802709775, 7106478256,
    6191000505, 7611232199⟩ := by
  decide +kernel
private theorem part14_12 : sumRange 12 (term 14) = some ⟨48279297873, 60340585409, 52036046596,
    65222334732⟩ := appendBlock (f := term 14) (n := 8) (k := 4) part14_8 b14_8
private theorem b14_12 : sumRange 4 (fun j ↦ term 14 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part14_16 : sumRange 16 (term 14) = some ⟨48279297873, 60340585409, 52036046596,
    65222334732⟩ := appendBlock (f := term 14) (n := 12) (k := 4) part14_12 b14_12
private theorem b14_16 : sumRange 2 (fun j ↦ term 14 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row14 : row 14 = some ⟨48279297873, 60340585409, 52036046596, 65222334732⟩ := appendBlock
    (f := term 14) (n := 16) (k := 2) part14_16 b14_16
private theorem b15_0 : sumRange 4 (term 15) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part15_4 : sumRange 4 (term 15) = some ⟨0, 0, 0, 0⟩ := b15_0
private theorem b15_4 : sumRange 4 (fun j ↦ term 15 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part15_8 : sumRange 8 (term 15) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 15)
    (n := 4) (k := 4) part15_4 b15_4
private theorem b15_8 : sumRange 4 (fun j ↦ term 15 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part15_12 : sumRange 12 (term 15) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 15)
    (n := 8) (k := 4) part15_8 b15_8
private theorem b15_12 : sumRange 4 (fun j ↦ term 15 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part15_16 : sumRange 16 (term 15) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 15)
    (n := 12) (k := 4) part15_12 b15_12
private theorem b15_16 : sumRange 2 (fun j ↦ term 15 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row15 : row 15 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 15) (n := 16) (k := 2)
    part15_16 b15_16
private theorem b16_0 : sumRange 4 (term 16) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part16_4 : sumRange 4 (term 16) = some ⟨0, 0, 0, 0⟩ := b16_0
private theorem b16_4 : sumRange 4 (fun j ↦ term 16 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part16_8 : sumRange 8 (term 16) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16)
    (n := 4) (k := 4) part16_4 b16_4
private theorem b16_8 : sumRange 4 (fun j ↦ term 16 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part16_12 : sumRange 12 (term 16) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16)
    (n := 8) (k := 4) part16_8 b16_8
private theorem b16_12 : sumRange 4 (fun j ↦ term 16 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part16_16 : sumRange 16 (term 16) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16)
    (n := 12) (k := 4) part16_12 b16_12
private theorem b16_16 : sumRange 2 (fun j ↦ term 16 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row16 : row 16 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 16) (n := 16) (k := 2)
    part16_16 b16_16
private theorem b17_0 : sumRange 4 (term 17) = some ⟨0, 0, 0, 0⟩ := by decide +kernel
private theorem part17_4 : sumRange 4 (term 17) = some ⟨0, 0, 0, 0⟩ := b17_0
private theorem b17_4 : sumRange 4 (fun j ↦ term 17 (4 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part17_8 : sumRange 8 (term 17) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 17)
    (n := 4) (k := 4) part17_4 b17_4
private theorem b17_8 : sumRange 4 (fun j ↦ term 17 (8 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part17_12 : sumRange 12 (term 17) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 17)
    (n := 8) (k := 4) part17_8 b17_8
private theorem b17_12 : sumRange 4 (fun j ↦ term 17 (12 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
private theorem part17_16 : sumRange 16 (term 17) = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 17)
    (n := 12) (k := 4) part17_12 b17_12
private theorem b17_16 : sumRange 2 (fun j ↦ term 17 (16 + j)) = some ⟨0, 0, 0, 0⟩ := by
  decide +kernel
theorem row17 : row 17 = some ⟨0, 0, 0, 0⟩ := appendBlock (f := term 17) (n := 16) (k := 2)
    part17_16 b17_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B017
