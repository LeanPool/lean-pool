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

/- EN.Certificate.ReplayMin.Minimum7Fingerprints18 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 72. -/
def maskPiece72 : List (ActiveMask 5) := [114175, 114489, 114490, 114491, 114494, 114495,
    114554, 114555, 114556, 114557, 114558, 114559]
/-- The canonical mask fingerprints in chunk 72. -/
def fingerprintPiece72 : List Nat := [49790554990425534086, 52859667312458795061,
    59653769715368239377, 59361551909308512126, 59012150897115574714, 65599664818523608858,
    46402534181995092312, 53826071092289845098, 66159066458886880157, 65735142356903532335,
    49727791676691955408, 54510489409833240013]

theorem fpMatches72 : maskPiece72.map maskFingerprint = fingerprintPiece72 := by
  decide +kernel

/-- The active mask representatives in chunk 73. -/
def maskPiece73 : List (ActiveMask 5) := [114686, 114687, 120383, 120443, 120444, 120445,
    120447, 120568, 120569, 120570, 120571, 120574]
/-- The canonical mask fingerprints in chunk 73. -/
def fingerprintPiece73 : List Nat := [40350774086158335503, 53882611746982213427,
    52975244082150256981, 57489440162841746922, 48396798977576432620, 52876003385798893623,
    61869034856818790795, 64350908639028800063, 57712595451195517612, 63550727124882504384,
    54631030868385332944, 62967608900647335590]

theorem fpMatches73 : maskPiece73.map maskFingerprint = fingerprintPiece73 := by
  decide +kernel

/-- The active mask representatives in chunk 74. -/
def maskPiece74 : List (ActiveMask 5) := [120575, 120639, 120699, 120700, 120701, 120702,
    120703, 120830, 120831, 122616, 122617, 122619]
/-- The canonical mask fingerprints in chunk 74. -/
def fingerprintPiece74 : List Nat := [66571137895716819109, 57618740326579005581,
    55650448738252976339, 52642245896545601199, 49223978391312883263, 58972854620120979709,
    58896549496626503706, 61648466238491520429, 71491555679481641099, 70673490440411891957,
    68470153176430562070, 55719265455116003060]

theorem fpMatches74 : maskPiece74.map maskFingerprint = fingerprintPiece74 := by
  decide +kernel

/-- The active mask representatives in chunk 75. -/
def maskPiece75 : List (ActiveMask 5) := [122623, 122681, 122682, 122683, 122686, 122687,
    122746, 122747, 122748, 122749, 122750, 122751]
/-- The canonical mask fingerprints in chunk 75. -/
def fingerprintPiece75 : List Nat := [56316939451599985915, 57410306916924228707,
    64601601277471612761, 61004601145059086936, 62416899341605180736, 70768396429514316155,
    54380963426972761000, 55129091201454170234, 68266321459310934111, 61166988221514242737,
    57488269627469056191, 60664323717650897093]

theorem fpMatches75 : maskPiece75.map maskFingerprint = fingerprintPiece75 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Fingerprints19 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 76. -/
def maskPiece76 : List (ActiveMask 5) := [122878, 122879, 128831, 128891, 128892, 128893,
    128895, 128956, 128957, 128958, 128959, 129022]
/-- The canonical mask fingerprints in chunk 76. -/
def fingerprintPiece76 : List Nat := [43210378615533654261, 60204338126251988331,
    54715159928364374545, 59677330008090872388, 54660425748396064390, 51738504962969400039,
    61789936830860883249, 57305217273271045823, 60026180937225136147, 60106124291883840126,
    62181839881718352529, 55159621882030265354]

theorem fpMatches76 : maskPiece76.map maskFingerprint = fingerprintPiece76 := by
  decide +kernel

/-- The active mask representatives in chunk 77. -/
def maskPiece77 : List (ActiveMask 5) := [129023, 131004, 131005, 131007, 131071, 259903,
    259963, 259964, 259965, 259967, 260094, 260095]
/-- The canonical mask fingerprints in chunk 77. -/
def fingerprintPiece77 : List Nat := [67980068502581261336, 43502254760106624752,
    52372258772934216944, 50550763879234090547, 66462423323299460957, 44264502887506363873,
    63501335227271758190, 49683277512749194685, 47257703447128583919, 59461156028349055535,
    44464031865218125749, 60261835665329997043]

theorem fpMatches77 : maskPiece77.map maskFingerprint = fingerprintPiece77 := by
  decide +kernel

/-- The active mask representatives in chunk 78. -/
def maskPiece78 : List (ActiveMask 5) := [262143, 375775, 375776, 375777, 375779, 375783,
    375791, 375807, 375841, 375843, 375847, 375855]
/-- The canonical mask fingerprints in chunk 78. -/
def fingerprintPiece78 : List Nat := [75091195042742403793, 83748704934747468825,
    66690245093661332999, 55522714298038605911, 48929339258221435541, 55730575144031355397,
    50464171348689623385, 76082979401736921519, 64173904286917252133, 53272588728427242194,
    59116425086615024905, 65974387643971354771]

theorem fpMatches78 : maskPiece78.map maskFingerprint = fingerprintPiece78 := by
  decide +kernel

/-- The active mask representatives in chunk 79. -/
def maskPiece79 : List (ActiveMask 5) := [375871, 375907, 375909, 375911, 375917, 375919,
    375932, 375933, 375934, 375935, 376039, 376043]
/-- The canonical mask fingerprints in chunk 79. -/
def fingerprintPiece79 : List Nat := [65352315701641386635, 39883893015784876500,
    49513882681541168327, 48391941176099726517, 59070487494442346106, 50490820364531424340,
    72314349973491304769, 64872263998436734643, 48408373697724080149, 54073970431735311962,
    56216014572471451067, 57063635808913301522]

theorem fpMatches79 : maskPiece79.map maskFingerprint = fingerprintPiece79 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Fingerprints20 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 80. -/
def maskPiece80 : List (ActiveMask 5) := [376047, 376056, 376057, 376058, 376059, 376062,
    376063, 376303, 376310, 376311, 376318, 376319]
/-- The canonical mask fingerprints in chunk 80. -/
def fingerprintPiece80 : List Nat := [51528154991894634494, 64174421328818431939,
    65487125777417243301, 59027652755095701091, 57403805367312375120, 43819085742573778038,
    56733248791996911652, 53938286851486410446, 60298505430945683615, 46712001262063121065,
    51812843325361201846, 53589686059916985787]

theorem fpMatches80 : maskPiece80.map maskFingerprint = fingerprintPiece80 := by
  decide +kernel

/-- The active mask representatives in chunk 81. -/
def maskPiece81 : List (ActiveMask 5) := [376830, 376831, 377983, 378106, 378107, 378111,
    378358, 378359, 378366, 378367, 378878, 378879]
/-- The canonical mask fingerprints in chunk 81. -/
def fingerprintPiece81 : List Nat := [50381438411438024921, 71064146141990116245,
    38499731714707609177, 39467988056411756859, 42125597831933723880, 51327665670672461321,
    51318303201292823051, 46078441063359611133, 53472614997016947514, 57076143992086431033,
    56321917972477181157, 66165007413467301827]

theorem fpMatches81 : maskPiece81.map maskFingerprint = fingerprintPiece81 := by
  decide +kernel

/-- The active mask representatives in chunk 82. -/
def maskPiece82 : List (ActiveMask 5) := [380275, 380278, 380279, 380287, 380406, 380407,
    380410, 380411, 380415, 380731, 380735, 380795]
/-- The canonical mask fingerprints in chunk 82. -/
def fingerprintPiece82 : List Nat := [52897786146259030532, 54928417146678364783,
    54346414446961968965, 64319246099136038453, 59847843198226422469, 43418236882866676913,
    63638765761633150391, 56540548048355231993, 56037883544491886349, 58905439099621756204,
    68669234384076985423, 64741057649478073758]

theorem fpMatches82 : maskPiece82.map maskFingerprint = fingerprintPiece82 := by
  decide +kernel

/-- The active mask representatives in chunk 83. -/
def maskPiece83 : List (ActiveMask 5) := [380796, 380797, 380798, 380799, 380863, 380926,
    380927, 384501, 384503, 384511, 384697, 384699]
/-- The canonical mask fingerprints in chunk 83. -/
def fingerprintPiece83 : List Nat := [66167159413873603379, 55389107582031725459,
    62553465082118912015, 68309014790517383940, 51206608959604420293, 53928244078220150697,
    66748690698771146679, 58363258205574498951, 48656556797152194679, 55702133666458177225,
    70552492709443697695, 70409596128534125584]

theorem fpMatches83 : maskPiece83.map maskFingerprint = fingerprintPiece83 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end
