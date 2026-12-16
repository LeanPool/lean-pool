/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B018.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 6 of parameter rectangle B018. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B018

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

private theorem b0_0 : sumRange 4 (term 0) = some ⟨21794820696, 22289144979, 21594589191,
    22109547155⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨21794820696, 22289144979, 21594589191,
    22109547155⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨21758346978, 22252689223,
    21558199237, 22073176248⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨43553167674, 44541834202, 43152788428,
    44182723403⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨21690835218, 22185213359,
    21490854956, 22005870039⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨65244002892, 66727047561, 64643643384,
    66188593442⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨21591454851, 22085886783,
    21391725699, 21906797828⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨86835457743, 88812934344, 86035369083,
    88095391270⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 2 (fun j ↦ term 0 (16 + j)) = some ⟨10748177157, 10995418865,
    10648432844, 10905996211⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨97583634900, 99808353209, 96683801927, 99001387481⟩ := appendBlock (f
    := term 0) (n := 16) (k := 2) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨64618203025, 66107394709, 64045516216,
    65597158248⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨64618203025, 66107394709, 64045516216,
    65597158248⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨64488090668, 65977717538,
    63917590909, 65469695966⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨129106293693, 132085112247, 127963107125,
    131066854214⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨64241305448, 65731797299,
    63675169270, 65228194829⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨193347599141, 197816909546, 191638276395,
    196295049043⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨63875380838, 65367156731,
    63315763823, 64870156318⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨257222979979, 263184066277, 254954040218,
    261165205361⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 2 (fun j ↦ term 1 (16 + j)) = some ⟨31762235573, 32508731767,
    31485537112, 32263381126⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨288985215552, 295692798044, 286439577330, 293428586487⟩ := appendBlock
    (f := term 1) (n := 16) (k := 2) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨103942862071, 106443202748, 103078691070,
    105684870937⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨103942862071, 106443202748, 103078691070,
    105684870937⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨103527331380, 106029247262,
    102672619455, 105280489691⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨207470193451, 212472450010, 205751310525,
    210965360628⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨102721172967, 105226177987,
    101885254491, 104496442326⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨310191366418, 317698627997, 307636565016,
    315461802954⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨101523985814, 104033473150,
    100715948598, 103331956775⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨411715352232, 421732101147, 408352513614,
    418793759729⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 2 (fun j ↦ term 2 (16 + j)) = some ⟨50190788288, 51447601294,
    49799968896, 51110201860⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨461906140520, 473179702441, 458152482510, 469903961589⟩ := appendBlock
    (f := term 2) (n := 16) (k := 2) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨137703899518, 141234896118, 136673346863,
    140355943635⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨137703899518, 141234896118, 136673346863,
    140355943635⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨136735331624, 140268980576,
    135728151559, 139413662224⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨274439231142, 281503876694, 272401498422,
    279769605859⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨134844426632, 138383110718,
    133883400404, 137574460112⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨409283657774, 419886987412, 406284898826,
    417344065971⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨132050503771, 135596081965,
    131157255552, 134855957556⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨541334161545, 555483069377, 537442154378,
    552200023527⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 2 (fun j ↦ term 3 (16 + j)) = some ⟨64702308744, 66478064718,
    64287414149, 66140078776⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨606036470289, 621961134095, 601729568527, 618340102303⟩ := appendBlock
    (f := term 3) (n := 16) (k := 2) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨164203635607, 168777540525, 163162250343,
    167936331703⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨164203635607, 168777540525, 163162250343,
    167936331703⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨162404148944, 166979477870,
    161405713732, 166181628398⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨326607784551, 335757018395, 324567964075,
    334117960101⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨158892922907, 163470400557,
    157978644982, 162757498997⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨485500707458, 499227418952, 482546609057,
    496875459098⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨153744110544, 158323129078,
    152951831226, 157733343516⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨639244818002, 657550548030, 635498440283,
    654608802614⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 2 (fun j ↦ term 4 (16 + j)) = some ⟨74457771009, 76747175177,
    74117936165, 76509087483⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨713702589011, 734297723207, 709616376448, 731117890097⟩ := appendBlock
    (f := term 4) (n := 16) (k := 2) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨182218448959, 187827372999, 181335092377,
    187195558594⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨182218448959, 187827372999, 181335092377,
    187195558594⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨179374043710, 184977355794,
    178555373254, 184410663148⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨361592492669, 372804728793, 359890465631,
    371606221742⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨173843343280, 179434238443,
    173150286781, 178993968988⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨535435835949, 552238967236, 533040752412,
    550600190730⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨165806022697, 171375482779,
    165292354787, 171115665844⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨701241858646, 723614450015, 698333107199,
    721715856574⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 2 (fun j ↦ term 5 (16 + j)) = some ⟨79174313549, 81947400649,
    78998911581, 81899358392⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨780416172195, 805561850664, 777332018780, 803615214966⟩ := appendBlock
    (f := term 5) (n := 16) (k := 2) part5_16 b5_16
private theorem b6_0 : sumRange 4 (term 6) = some ⟨191068524616, 197670621436, 190506481335,
    197413698488⟩ := by
  decide +kernel
private theorem part6_4 : sumRange 4 (term 6) = some ⟨191068524616, 197670621436, 190506481335,
    197413698488⟩ := b6_0
private theorem b6_4 : sumRange 4 (fun j ↦ term 6 (4 + j)) = some ⟨187097166410, 193676799699,
    186618255226, 193503165307⟩ := by
  decide +kernel
private theorem part6_8 : sumRange 8 (term 6) = some ⟨378165691026, 391347421135, 377124736561,
    390916863795⟩ := appendBlock (f := term 6) (n := 4) (k := 4) part6_4 b6_4
private theorem b6_8 : sumRange 4 (fun j ↦ term 6 (8 + j)) = some ⟨179414266891, 185947811223,
    179095271213, 185934300366⟩ := by
  decide +kernel
private theorem part6_12 : sumRange 12 (term 6) = some ⟨557579957917, 577295232358, 556220007774,
    576851164161⟩ := appendBlock (f := term 6) (n := 8) (k := 4) part6_8 b6_8
private theorem b6_12 : sumRange 4 (fun j ↦ term 6 (12 + j)) = some ⟨168358292441, 174820067075,
    168264081228, 175031404394⟩ := by
  decide +kernel
private theorem part6_16 : sumRange 16 (term 6) = some ⟨725938250358, 752115299433, 724484089002,
    751882568555⟩ := appendBlock (f := term 6) (n := 12) (k := 4) part6_12 b6_12
private theorem b6_16 : sumRange 2 (fun j ↦ term 6 (16 + j)) = some ⟨79105433816, 82300706297,
    79158580285, 82506535472⟩ := by
  decide +kernel
theorem row6 : row 6 = some ⟨805043684174, 834416005730, 803642669287, 834389104027⟩ := appendBlock
    (f := term 6) (n := 16) (k := 2) part6_16 b6_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B018
