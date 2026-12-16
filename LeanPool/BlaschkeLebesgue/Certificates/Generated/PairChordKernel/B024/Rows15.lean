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

/-! Checked quadrature rows 15 through 19 of parameter rectangle B024. -/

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

private theorem b15_0 : sumRange 4 (term 15) = some ⟨93347807917, 104082178173, 96454217931,
    107817036239⟩ := by
  decide +kernel
private theorem part15_4 : sumRange 4 (term 15) = some ⟨93347807917, 104082178173, 96454217931,
    107817036239⟩ := b15_0
private theorem b15_4 : sumRange 4 (fun j ↦ term 15 (4 + j)) = some ⟨91525623573, 102089395820,
    94595335281, 105781806575⟩ := by
  decide +kernel
private theorem part15_8 : sumRange 8 (term 15) = some ⟨184873431490, 206171573993, 191049553212,
    213598842814⟩ := appendBlock (f := term 15) (n := 4) (k := 4) part15_4 b15_4
private theorem b15_8 : sumRange 4 (fun j ↦ term 15 (8 + j)) = some ⟨87942580573, 98179726628,
    90944786118, 101793379812⟩ := by
  decide +kernel
private theorem part15_12 : sumRange 12 (term 15) = some ⟨272816012063, 304351300621, 281994339330,
    315392222626⟩ := appendBlock (f := term 15) (n := 8) (k := 4) part15_8 b15_8
private theorem b15_12 : sumRange 4 (fun j ↦ term 15 (12 + j)) = some ⟨82671714867, 92452160959,
    85585446521, 95961059621⟩ := by
  decide +kernel
private theorem part15_16 : sumRange 16 (term 15) = some ⟨355487726930, 396803461580, 367579785851,
    411353282247⟩ := appendBlock (f := term 15) (n := 12) (k := 4) part15_12 b15_12
private theorem b15_16 : sumRange 4 (fun j ↦ term 15 (16 + j)) = some ⟨75843865081, 85069687148,
    78658926355, 88459262159⟩ := by
  decide +kernel
private theorem part15_20 : sumRange 20 (term 15) = some ⟨431331592011, 481873148728, 446238712206,
    499812544406⟩ := appendBlock (f := term 15) (n := 16) (k := 4) part15_16 b15_16
private theorem b15_20 : sumRange 4 (fun j ↦ term 15 (20 + j)) = some ⟨67658517120, 76264691779,
    70373555446, 79529992152⟩ := by
  decide +kernel
theorem row15 : row 15 = some ⟨498990109131, 558137840507, 516612267652, 579342536558⟩ :=
    appendBlock (f := term 15) (n := 20) (k := 4) part15_20 b15_20
private theorem b16_0 : sumRange 4 (term 16) = some ⟨79854335592, 90591218312, 83205574884,
    94631172813⟩ := by
  decide +kernel
private theorem part16_4 : sumRange 4 (term 16) = some ⟨79854335592, 90591218312, 83205574884,
    94631172813⟩ := b16_0
private theorem b16_4 : sumRange 4 (fun j ↦ term 16 (4 + j)) = some ⟨78391927209, 88928616675,
    81684293471, 92900600864⟩ := by
  decide +kernel
private theorem part16_8 : sumRange 8 (term 16) = some ⟨158246262801, 179519834987, 164889868355,
    187531773677⟩ := appendBlock (f := term 16) (n := 4) (k := 4) part16_4 b16_4
private theorem b16_8 : sumRange 4 (fun j ↦ term 16 (8 + j)) = some ⟨75474997842, 85630681804,
    78659372978, 89477170343⟩ := by
  decide +kernel
private theorem part16_12 : sumRange 12 (term 16) = some ⟨233721260643, 265150516791, 243549241333,
    277008944020⟩ := appendBlock (f := term 16) (n := 8) (k := 4) part16_8 b16_8
private theorem b16_12 : sumRange 4 (fun j ↦ term 16 (12 + j)) = some ⟨71079105037, 80707162113,
    74122698831, 84388201928⟩ := by
  decide +kernel
private theorem part16_16 : sumRange 16 (term 16) = some ⟨304800365680, 345857678904, 317671940164,
    361397145948⟩ := appendBlock (f := term 16) (n := 12) (k := 4) part16_12 b16_12
private theorem b16_16 : sumRange 4 (fun j ↦ term 16 (16 + j)) = some ⟨65222278658, 74217732737,
    68110285324, 77712927412⟩ := by
  decide +kernel
private theorem part16_20 : sumRange 20 (term 16) = some ⟨370022644338, 420075411641, 385782225488,
    439110073360⟩ := appendBlock (f := term 16) (n := 16) (k := 4) part16_16 b16_16
private theorem b16_20 : sumRange 4 (fun j ↦ term 16 (20 + j)) = some ⟨57991029550, 66290469726,
    60723679893, 69596110554⟩ := by
  decide +kernel
theorem row16 : row 16 = some ⟨428013673888, 486365881367, 446505905381, 508706183914⟩ :=
    appendBlock (f := term 16) (n := 20) (k := 4) part16_20 b16_20
private theorem b17_0 : sumRange 4 (term 17) = some ⟨65449575920, 75958991326, 68952672624,
    80209455449⟩ := by
  decide +kernel
private theorem part17_4 : sumRange 4 (term 17) = some ⟨65449575920, 75958991326, 68952672624,
    80209455449⟩ := b17_0
private theorem b17_4 : sumRange 4 (fun j ↦ term 17 (4 + j)) = some ⟨64470546921, 74758575180,
    67893871758, 78915922640⟩ := by
  decide +kernel
private theorem part17_8 : sumRange 8 (term 17) = some ⟨129920122841, 150717566506, 136846544382,
    159125378089⟩ := appendBlock (f := term 17) (n := 4) (k := 4) part17_4 b17_4
private theorem b17_8 : sumRange 4 (fun j ↦ term 17 (8 + j)) = some ⟨62443348885, 72311783997,
    65720893703, 76298070626⟩ := by
  decide +kernel
private theorem part17_12 : sumRange 12 (term 17) = some ⟨192363471726, 223029350503, 202567438085,
    235423448715⟩ := appendBlock (f := term 17) (n := 8) (k := 4) part17_8 b17_8
private theorem b17_12 : sumRange 4 (fun j ↦ term 17 (12 + j)) = some ⟨59201309397, 68492634451,
    62290060580, 72255356465⟩ := by
  decide +kernel
private theorem part17_16 : sumRange 16 (term 17) = some ⟨251564781123, 291521984954, 264857498665,
    307678805180⟩ := appendBlock (f := term 17) (n := 12) (k := 4) part17_12 b17_12
private theorem b17_16 : sumRange 4 (fun j ↦ term 17 (16 + j)) = some ⟨54599089542, 63204883417,
    57481290974, 66719700771⟩ := by
  decide +kernel
private theorem part17_20 : sumRange 20 (term 17) = some ⟨306163870665, 354726868371, 322338789639,
    374398505951⟩ := appendBlock (f := term 17) (n := 16) (k := 4) part17_16 b17_16
private theorem b17_20 : sumRange 4 (fun j ↦ term 17 (20 + j)) = some ⟨48642643371, 56502743794,
    51321603332, 59769190163⟩ := by
  decide +kernel
theorem row17 : row 17 = some ⟨354806514036, 411229612165, 373660392971, 434167696114⟩ :=
    appendBlock (f := term 17) (n := 20) (k := 4) part17_20 b17_20
private theorem b18_0 : sumRange 4 (term 18) = some ⟨50630945849, 60657240572, 54172216397,
    65001549372⟩ := by
  decide +kernel
private theorem part18_4 : sumRange 4 (term 18) = some ⟨50630945849, 60657240572, 54172216397,
    65001549372⟩ := b18_0
private theorem b18_4 : sumRange 4 (fun j ↦ term 18 (4 + j)) = some ⟨50233296692, 60031292022,
    53678478069, 64260968973⟩ := by
  decide +kernel
private theorem part18_8 : sumRange 8 (term 18) = some ⟨100864242541, 120688532594, 107850694466,
    129262518345⟩ := appendBlock (f := term 18) (n := 4) (k := 4) part18_4 b18_4
private theorem b18_8 : sumRange 4 (fun j ↦ term 18 (8 + j)) = some ⟨49260197026, 58625830174,
    52530215723, 62645751197⟩ := by
  decide +kernel
private theorem part18_12 : sumRange 12 (term 18) = some ⟨150124439567, 179314362768, 160380910189,
    191908269542⟩ := appendBlock (f := term 18) (n := 8) (k := 4) part18_8 b18_8
private theorem b18_12 : sumRange 4 (fun j ↦ term 18 (12 + j)) = some ⟨47390111738, 56162116471,
    50434345496, 59909794702⟩ := by
  decide +kernel
private theorem part18_16 : sumRange 16 (term 18) = some ⟨197514551305, 235476479239, 210815255685,
    251818064244⟩ := appendBlock (f := term 18) (n := 12) (k := 4) part18_12 b18_12
private theorem b18_16 : sumRange 4 (fun j ↦ term 18 (16 + j)) = some ⟨44313094237, 52382213895,
    47112182365, 55831132247⟩ := by
  decide +kernel
private theorem part18_20 : sumRange 20 (term 18) = some ⟨241827645542, 287858693134, 257927438050,
    307649196491⟩ := appendBlock (f := term 18) (n := 16) (k := 4) part18_16 b18_16
private theorem b18_20 : sumRange 4 (fun j ↦ term 18 (20 + j)) = some ⟨30386504679, 35940528513,
    32328248350, 38332559703⟩ := by
  decide +kernel
theorem row18 : row 18 = some ⟨272214150221, 323799221647, 290255686400, 345981756194⟩ :=
    appendBlock (f := term 18) (n := 20) (k := 4) part18_20 b18_20
private theorem b19_0 : sumRange 4 (term 19) = some ⟨35862203057, 45126718086, 39308666090,
    49427468693⟩ := by
  decide +kernel
private theorem part19_4 : sumRange 4 (term 19) = some ⟨35862203057, 45126718086, 39308666090,
    49427468693⟩ := b19_0
private theorem b19_4 : sumRange 4 (fun j ↦ term 19 (4 + j)) = some ⟨36115147520, 45165578447,
    39457796653, 49337810692⟩ := by
  decide +kernel
private theorem part19_8 : sumRange 8 (term 19) = some ⟨71977350577, 90292296533, 78766462743,
    98765279385⟩ := appendBlock (f := term 19) (n := 4) (k := 4) part19_4 b19_4
private theorem b19_8 : sumRange 4 (fun j ↦ term 19 (8 + j)) = some ⟨36337973142, 44980337402,
    39491147621, 48917722833⟩ := by
  decide +kernel
private theorem part19_12 : sumRange 12 (term 19) = some ⟨108315323719, 135272633935, 118257610364,
    147683002218⟩ := appendBlock (f := term 19) (n := 8) (k := 4) part19_8 b19_8
private theorem b19_12 : sumRange 4 (fun j ↦ term 19 (12 + j)) = some ⟨36013149536, 44090432561,
    38921914292, 47723934463⟩ := by
  decide +kernel
private theorem part19_16 : sumRange 16 (term 19) = some ⟨144328473255, 179363066496, 157179524656,
    195406936681⟩ := appendBlock (f := term 19) (n := 12) (k := 4) part19_12 b19_12
private theorem b19_16 : sumRange 4 (fun j ↦ term 19 (16 + j)) = some ⟨34617459235, 42020046675,
    37261197736, 45321940735⟩ := by
  decide +kernel
private theorem part19_20 : sumRange 20 (term 19) = some ⟨178945932490, 221383113171, 194440722392,
    240728877416⟩ := appendBlock (f := term 19) (n := 16) (k := 4) part19_16 b19_16
private theorem b19_20 : sumRange 4 (fun j ↦ term 19 (20 + j)) = some ⟨8273367300, 10010510691,
    8893385581, 10784408613⟩ := by
  decide +kernel
theorem row19 : row 19 = some ⟨187219299790, 231393623862, 203334107973, 251513286029⟩ :=
    appendBlock (f := term 19) (n := 20) (k := 4) part19_20 b19_20

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B024
