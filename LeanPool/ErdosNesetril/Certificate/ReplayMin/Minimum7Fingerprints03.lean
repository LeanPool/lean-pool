/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayHeadExtension

/-! Check vertex fingerprints used in the seven-vertex minimum-mask search. -/

@[expose] public section

/- EN.Certificate.ReplayMin.Minimum7Fingerprints03 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 12. -/
def maskPiece12 : List (ActiveMask 5) := [2879, 2906, 2907, 2908, 2909, 2910, 2911, 2922, 2923,
    2924, 2925, 2926]
/-- The canonical mask fingerprints in chunk 12. -/
def fingerprintPiece12 : List Nat := [49315877689849808462, 61249787621198007757,
    57009313989394541671, 56788114070503243177, 53782303392522999401, 56328394881724064724,
    54130076117354032694, 61272645679112111595, 58205804158940823659, 49148761548184219675,
    50662534728471429103, 55106885569670689054]

theorem fpMatches12 : maskPiece12.map maskFingerprint = fingerprintPiece12 := by
  decide +kernel

/-- The active mask representatives in chunk 13. -/
def maskPiece13 : List (ActiveMask 5) := [2927, 2936, 2937, 2938, 2939, 2940, 2941, 2942, 2943,
    3038, 3039, 3054]
/-- The canonical mask fingerprints in chunk 13. -/
def fingerprintPiece13 : List Nat := [52103423408108814372, 52879814827327389081,
    51849796790382887444, 56591663725740110936, 50704261142068755554, 50903625505719358556,
    49625970549990579080, 52342440831104343462, 52803712488076842525, 58579411014106178299,
    61620612513357139807, 64327493467464497201]

theorem fpMatches13 : maskPiece13.map maskFingerprint = fingerprintPiece13 := by
  decide +kernel

/-- The active mask representatives in chunk 14. -/
def maskPiece14 : List (ActiveMask 5) := [3055, 3064, 3065, 3066, 3067, 3070, 3071, 3896, 3897,
    3898, 3899, 3902]
/-- The canonical mask fingerprints in chunk 14. -/
def fingerprintPiece14 : List Nat := [50132979387163444607, 52401945103861125983,
    54542481525600804231, 55642240722219085123, 50793589966168952090, 58145133646625679909,
    59032481256456105303, 45368753545072695821, 51361416790167693641, 50311874195476314482,
    51276109929399389774, 56565356521183350826]

theorem fpMatches14 : maskPiece14.map maskFingerprint = fingerprintPiece14 := by
  decide +kernel

/-- The active mask representatives in chunk 15. -/
def maskPiece15 : List (ActiveMask 5) := [3903, 3962, 3963, 3964, 3965, 3966, 3967, 4094, 4095,
    6543, 6549, 6551]
/-- The canonical mask fingerprints in chunk 15. -/
def fingerprintPiece15 : List Nat := [50539146831701560712, 52252465733756246785,
    60411401389381074479, 53552021979788680685, 55243993263939287233, 56387737057268838266,
    54989468061594341114, 58115192083844012487, 61160383106970153047, 52868885582382157449,
    61283342518115673049, 58608602252163942430]

theorem fpMatches15 : maskPiece15.map maskFingerprint = fingerprintPiece15 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Fingerprints04 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 16. -/
def maskPiece16 : List (ActiveMask 5) := [6559, 6576, 6577, 6579, 6581, 6583, 6591, 6607, 6612,
    6613, 6615, 6620]
/-- The canonical mask fingerprints in chunk 16. -/
def fingerprintPiece16 : List Nat := [48807574320991594054, 68672981808390371453,
    62244381235903367699, 53798205639474375367, 63301959653873915111, 48883037808819475860,
    55424213720622983069, 57406215209731059071, 56000277003129684333, 57907438846575629839,
    60832398304912898294, 58032772167726676117]

theorem fpMatches16 : maskPiece16.map maskFingerprint = fingerprintPiece16 := by
  decide +kernel

/-- The active mask representatives in chunk 17. -/
def maskPiece17 : List (ActiveMask 5) := [6621, 6623, 6640, 6641, 6643, 6644, 6645, 6647, 6652,
    6653, 6655, 6808]
/-- The canonical mask fingerprints in chunk 17. -/
def fingerprintPiece17 : List Nat := [58220702306914291239, 49897009681312548090,
    51592423826537046803, 46695224786511715066, 48999063527321865343, 48975517108566968393,
    54289528212177684653, 50309203241366883052, 49337002243521587621, 48359709360955818055,
    59726394749416083319, 73668892755845781633]

theorem fpMatches17 : maskPiece17.map maskFingerprint = fingerprintPiece17 := by
  decide +kernel

/-- The active mask representatives in chunk 18. -/
def maskPiece18 : List (ActiveMask 5) := [6809, 6811, 6812, 6813, 6815, 6820, 6821, 6823, 6824,
    6825, 6826, 6827]
/-- The canonical mask fingerprints in chunk 18. -/
def fingerprintPiece18 : List Nat := [57700777594398312785, 53177585390318942111,
    68186978397415848983, 58764140637950855573, 54991847159482962025, 57645003749811094223,
    55909776822637408797, 60132264229038768272, 66620772279580865359, 59161370245602790869,
    53792478351222458689, 53440854234334988323]

theorem fpMatches18 : maskPiece18.map maskFingerprint = fingerprintPiece18 := by
  decide +kernel

/-- The active mask representatives in chunk 19. -/
def maskPiece19 : List (ActiveMask 5) := [6828, 6829, 6830, 6831, 6840, 6841, 6843, 6844, 6845,
    6847, 6875, 6876]
/-- The canonical mask fingerprints in chunk 19. -/
def fingerprintPiece19 : List Nat := [61060275669396905413, 59235828987873314688,
    57933999691354459422, 52668397839741400691, 63368217255350087395, 57644143282889706724,
    49253955890539722301, 61230693199214975979, 54348687812496792764, 55287118247248912694,
    53316542568012399249, 58129159996254714079]

theorem fpMatches19 : maskPiece19.map maskFingerprint = fingerprintPiece19 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Fingerprints05 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 20. -/
def maskPiece20 : List (ActiveMask 5) := [6877, 6879, 6887, 6890, 6891, 6892, 6893, 6894, 6895,
    6904, 6905, 6907]
/-- The canonical mask fingerprints in chunk 20. -/
def fingerprintPiece20 : List Nat := [57228952160161876918, 53996443644748417335,
    63529692393419902286, 47039036786960640613, 51697577822921550955, 53092977048440128387,
    56712353070614744430, 57508246767069223252, 53470594854463921017, 43258550180323884825,
    47484423308654148802, 48595282448031630767]

theorem fpMatches20 : maskPiece20.map maskFingerprint = fingerprintPiece20 := by
  decide +kernel

/-- The active mask representatives in chunk 21. -/
def maskPiece21 : List (ActiveMask 5) := [6908, 6909, 6911, 7068, 7069, 7070, 7071, 7084, 7085,
    7086, 7087, 7088]
/-- The canonical mask fingerprints in chunk 21. -/
def fingerprintPiece21 : List Nat := [49928686855572384969, 52678070832093807495,
    57504460400986514218, 61416293846598821397, 57067404356601402141, 58839398248391552086,
    51348393831697651443, 62289184446476683727, 59113927068111442621, 60221058510842614226,
    51924910696956870931, 64236321217653131203]

theorem fpMatches21 : maskPiece21.map maskFingerprint = fingerprintPiece21 := by
  decide +kernel

/-- The active mask representatives in chunk 22. -/
def maskPiece22 : List (ActiveMask 5) := [7089, 7090, 7091, 7092, 7093, 7094, 7095, 7100, 7101,
    7102, 7103, 7134]
/-- The canonical mask fingerprints in chunk 22. -/
def fingerprintPiece22 : List Nat := [56661023607189683131, 50544847489891965113,
    49563436166642283032, 62993013269689275219, 61260344672632108064, 58327089339637271038,
    52248572057259465948, 57931816191348851513, 50761892430285791714, 54029396937401840175,
    56478045304978889164, 58341506491157356275]

theorem fpMatches22 : maskPiece22.map maskFingerprint = fingerprintPiece22 := by
  decide +kernel

/-- The active mask representatives in chunk 23. -/
def maskPiece23 : List (ActiveMask 5) := [7135, 7150, 7151, 7152, 7153, 7154, 7155, 7156, 7157,
    7158, 7159, 7164]
/-- The canonical mask fingerprints in chunk 23. -/
def fingerprintPiece23 : List Nat := [52850058803769040727, 65590392863476397181,
    42863229596536067531, 55359194310670827865, 46994849879226686466, 50359329863096761854,
    49058159765528983120, 54124734952230644071, 54312270635332643593, 59304672714565596138,
    49603206890440145571, 55837259512988127996]

theorem fpMatches23 : maskPiece23.map maskFingerprint = fingerprintPiece23 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end
