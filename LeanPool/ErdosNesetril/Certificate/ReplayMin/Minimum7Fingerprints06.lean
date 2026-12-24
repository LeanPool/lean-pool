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

/- EN.Certificate.ReplayMin.Minimum7Fingerprints06 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 24. -/
def maskPiece24 : List (ActiveMask 5) := [7165, 7166, 7167, 7740, 7741, 7743, 7804, 7805, 7807,
    7860, 7861, 7862]
/-- The canonical mask fingerprints in chunk 24. -/
def fingerprintPiece24 : List Nat := [47617359194976921737, 57342301846228509724,
    55096307932383293275, 66519780068992127829, 58701738587701731642, 44909946512866926797,
    49493598618545147755, 52457010084009916532, 48388401538184304649, 55782941652341485831,
    60478719635405105785, 54004284750251057558]

theorem fpMatches24 : maskPiece24.map maskFingerprint = fingerprintPiece24 := by
  decide +kernel

/-- The active mask representatives in chunk 25. -/
def maskPiece25 : List (ActiveMask 5) := [7863, 7864, 7865, 7866, 7867, 7868, 7869, 7870, 7871,
    7926, 7927, 7930]
/-- The canonical mask fingerprints in chunk 25. -/
def fingerprintPiece25 : List Nat := [53507343071211297123, 59501231874128911855,
    59211152058379818651, 48035155562252346027, 50440321776862283754, 60748686336082369065,
    59836166190695027592, 54860929534678440455, 54161781469487390154, 53634225873578857096,
    60620180579692326778, 48823342346881840239]

theorem fpMatches25 : maskPiece25.map maskFingerprint = fingerprintPiece25 := by
  decide +kernel

/-- The active mask representatives in chunk 26. -/
def maskPiece26 : List (ActiveMask 5) := [7931, 7932, 7933, 7934, 7935, 8124, 8125, 8126, 8127,
    8190, 8191, 15260]
/-- The canonical mask fingerprints in chunk 26. -/
def fingerprintPiece26 : List Nat := [52147573965571268755, 56056331663303710868,
    54868876711168087189, 57984437853206279116, 57132661452420099643, 53916231897609155807,
    59618541056644527837, 53155539013163452680, 55666082818456300841, 55246629087037772137,
    60557786249451906067, 53356839103394698875]

theorem fpMatches26 : maskPiece26.map maskFingerprint = fingerprintPiece26 := by
  decide +kernel

/-- The active mask representatives in chunk 27. -/
def maskPiece27 : List (ActiveMask 5) := [15261, 15263, 15276, 15277, 15279, 15292, 15293,
    15295, 15327, 15340, 15341, 15343]
/-- The canonical mask fingerprints in chunk 27. -/
def fingerprintPiece27 : List Nat := [56789537175626393873, 44766128065064885411,
    61329039091641368107, 61590165937963967597, 52304375785131754145, 53344168991095632111,
    50089476763775134344, 54730159923861410184, 49877388045074269425, 62230820399235407097,
    58437699943615845540, 48784845415133265681]

theorem fpMatches27 : maskPiece27.map maskFingerprint = fingerprintPiece27 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Fingerprints07 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 28. -/
def maskPiece28 : List (ActiveMask 5) := [15356, 15357, 15359, 15796, 15797, 15799, 15804,
    15805, 15807, 15863, 15868, 15869]
/-- The canonical mask fingerprints in chunk 28. -/
def fingerprintPiece28 : List Nat := [58985732845501874803, 44586770111483378577,
    50861869546064677638, 63443216550688203641, 59359140059469529473, 59108781958771105578,
    61766997990436348561, 58981917259942221511, 61026552542406444801, 51927528501348575948,
    62422704046029878095, 56381318501300163906]

theorem fpMatches28 : maskPiece28.map maskFingerprint = fingerprintPiece28 := by
  decide +kernel

/-- The active mask representatives in chunk 29. -/
def maskPiece29 : List (ActiveMask 5) := [15871, 16316, 16317, 16318, 16319, 16382, 16383,
    32700, 32701, 32703, 32767, 39375]
/-- The canonical mask fingerprints in chunk 29. -/
def fingerprintPiece29 : List Nat := [53496539077185671089, 52010870529757823013,
    57762055194049204853, 52318914623936217517, 55374835499598610381, 41754950771336276378,
    53505586963205741766, 34174834168652626997, 41372485935476848243, 37824214184297830105,
    51954672159408787979, 57668942651608554365]

theorem fpMatches29 : maskPiece29.map maskFingerprint = fingerprintPiece29 := by
  decide +kernel

/-- The active mask representatives in chunk 30. -/
def maskPiece30 : List (ActiveMask 5) := [39376, 39377, 39379, 39383, 39391, 39408, 39409,
    39411, 39415, 39423, 39441, 39443]
/-- The canonical mask fingerprints in chunk 30. -/
def fingerprintPiece30 : List Nat := [51908764652068337947, 54457348480180514773,
    60740485439021058923, 61781290718476468385, 46711842856162095798, 49725895279901319873,
    44507468828333039066, 51486047034466926489, 51122667152316446529, 59753973592737777241,
    76862930281835542413, 61241579306474545987]

theorem fpMatches30 : maskPiece30.map maskFingerprint = fingerprintPiece30 := by
  decide +kernel

/-- The active mask representatives in chunk 31. -/
def maskPiece31 : List (ActiveMask 5) := [39447, 39455, 39456, 39457, 39458, 39459, 39462,
    39463, 39470, 39471, 39473, 39475]
/-- The canonical mask fingerprints in chunk 31. -/
def fingerprintPiece31 : List Nat := [56233542231834442407, 54294223901957422509,
    58746796157017519153, 68217791042575745749, 53088468136969188291, 57587576123926253915,
    49542875240280165647, 53952763472887325972, 54890743200672255854, 48726484147671442626,
    66524587821672827059, 58614396764176332417]

theorem fpMatches31 : maskPiece31.map maskFingerprint = fingerprintPiece31 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Fingerprints08 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 32. -/
def maskPiece32 : List (ActiveMask 5) := [39479, 39487, 39509, 39511, 39516, 39517, 39518,
    39519, 39522, 39523, 39524, 39525]
/-- The canonical mask fingerprints in chunk 32. -/
def fingerprintPiece32 : List Nat := [52309912732055222597, 54589494989723373178,
    56600243399865415393, 57223117796104299473, 54171615580223329675, 57373474164379087416,
    58113991805340934791, 54725053808895629050, 52580994726345190089, 55107862535297858995,
    52472980290173483759, 59881159223109980725]

theorem fpMatches32 : maskPiece32.map maskFingerprint = fingerprintPiece32 := by
  decide +kernel

/-- The active mask representatives in chunk 33. -/
def maskPiece33 : List (ActiveMask 5) := [39526, 39527, 39532, 39533, 39534, 39535, 39536,
    39537, 39538, 39539, 39540, 39541]
/-- The canonical mask fingerprints in chunk 33. -/
def fingerprintPiece33 : List Nat := [52355395426428283445, 58412763662523130030,
    52083639509087562827, 59457066180435220876, 58001808375240910082, 53119562005650439158,
    61794423133673550441, 53016862817114893995, 57102726746639520286, 55426133264090689326,
    51457511013787034721, 54227624512458364843]

theorem fpMatches33 : maskPiece33.map maskFingerprint = fingerprintPiece33 := by
  decide +kernel

/-- The active mask representatives in chunk 34. -/
def maskPiece34 : List (ActiveMask 5) := [39542, 39543, 39548, 39549, 39550, 39551, 39639,
    39642, 39643, 39646, 39647, 39654]
/-- The canonical mask fingerprints in chunk 34. -/
def fingerprintPiece34 : List Nat := [54569730153658681390, 52242737693201888503,
    54369544923605886634, 53055296179064218504, 52641788376763680822, 59854705282176866771,
    58698867332610977893, 57954455257356570325, 58675933044605712837, 60954778442946554780,
    51845496115279225367, 57555886817431920107]

theorem fpMatches34 : maskPiece34.map maskFingerprint = fingerprintPiece34 := by
  decide +kernel

/-- The active mask representatives in chunk 35. -/
def maskPiece35 : List (ActiveMask 5) := [39655, 39658, 39659, 39662, 39663, 39664, 39665,
    39666, 39667, 39670, 39671, 39672]
/-- The canonical mask fingerprints in chunk 35. -/
def fingerprintPiece35 : List Nat := [60360981905073674009, 53636229826038356075,
    58877291471554951791, 61952030566350272556, 52037604841491100491, 53666576959277558635,
    47654254215979638157, 50645055752939522042, 54082794060629364716, 53024258221002388319,
    51595724786093818794, 43786797086033317889]

theorem fpMatches35 : maskPiece35.map maskFingerprint = fingerprintPiece35 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end
