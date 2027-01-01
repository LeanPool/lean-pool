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

/- EN.Certificate.ReplayMin.Minimum7Fingerprints15 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 60. -/
def maskPiece60 : List (ActiveMask 5) := [48893, 48894, 48895, 49084, 49085, 49086, 49087,
    49150, 49151, 58931, 58935, 58943]
/-- The canonical mask fingerprints in chunk 60. -/
def fingerprintPiece60 : List Nat := [61889610147494585361, 53240812179892154502,
    55871489199704450701, 54710639780338774499, 65964252630932141879, 60760074200671659277,
    65969131314181813523, 48338870297245784634, 58893350778508787246, 42409562265120603339,
    39745942533133932087, 44758175129372581047]

theorem fpMatches60 : maskPiece60.map maskFingerprint = fingerprintPiece60 := by
  decide +kernel

/-- The active mask representatives in chunk 61. -/
def maskPiece61 : List (ActiveMask 5) := [58995, 58997, 58999, 59004, 59005, 59007, 59063,
    59065, 59066, 59067, 59069, 59070]
/-- The canonical mask fingerprints in chunk 61. -/
def fingerprintPiece61 : List Nat := [56687204772126671333, 52855423779425351094,
    49771629508321972163, 48835189945592680329, 55079239502533720589, 57192546508242687005,
    46724279356359371930, 57094001954244900263, 55489039853809655003, 50996043101962263810,
    52492807132682352309, 52925893055792478633]

theorem fpMatches61 : maskPiece61.map maskFingerprint = fingerprintPiece61 := by
  decide +kernel

/-- The active mask representatives in chunk 62. -/
def maskPiece62 : List (ActiveMask 5) := [59071, 59126, 59127, 59130, 59131, 59132, 59133,
    59134, 59135, 59324, 59325, 59326]
/-- The canonical mask fingerprints in chunk 62. -/
def fingerprintPiece62 : List Nat := [52608644387072517951, 58149425030100183735,
    49927321413761032809, 61598312427638846391, 46909244439825474319, 53067166247435009436,
    46344739168350021174, 58255029751014108367, 52663268183592843348, 57180456908581207709,
    55034375982291878175, 51568097048439442946]

theorem fpMatches62 : maskPiece62.map maskFingerprint = fingerprintPiece62 := by
  decide +kernel

/-- The active mask representatives in chunk 63. -/
def maskPiece63 : List (ActiveMask 5) := [59327, 59390, 59391, 61111, 61112, 61113, 61115,
    61116, 61117, 61119, 61175, 61176]
/-- The canonical mask fingerprints in chunk 63. -/
def fingerprintPiece63 : List Nat := [53018489805661165083, 53803487023484386983,
    64842732175080970429, 45887831835673506827, 58984276771686114683, 60089904028158012551,
    55045180296519347352, 50949105092876011449, 53076539048113569152, 53187342005401734046,
    54943845022545399015, 58589172817248775807]

theorem fpMatches63 : maskPiece63.map maskFingerprint = fingerprintPiece63 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Fingerprints16 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 64. -/
def maskPiece64 : List (ActiveMask 5) := [61177, 61179, 61180, 61181, 61183, 61244, 61245,
    61247, 61308, 61309, 61311, 61372]
/-- The canonical mask fingerprints in chunk 64. -/
def fingerprintPiece64 : List Nat := [55060682154499473729, 49069023429931403224,
    55227939202143129871, 49001858842864195194, 53537834266828889388, 61665252029938894951,
    57418993886481932174, 64790690793236895277, 64441752060881274615, 55520940279865330199,
    56544973656718182695, 54241432797706273336]

theorem fpMatches64 : maskPiece64.map maskFingerprint = fingerprintPiece64 := by
  decide +kernel

/-- The active mask representatives in chunk 65. -/
def maskPiece65 : List (ActiveMask 5) := [61373, 61374, 61375, 61438, 61439, 65468, 65469,
    65471, 65535, 111582, 111583, 111594]
/-- The canonical mask fingerprints in chunk 65. -/
def fingerprintPiece65 : List Nat := [58819636512486297164, 56393081805274630687,
    59995495275825341230, 49625100852201802873, 63641703183359261631, 44590346498354946333,
    57290426451481153119, 55895290938149896363, 68829593202654391461, 66310304160331502217,
    43069298998350057065, 57601112281528619975]

theorem fpMatches65 : maskPiece65.map maskFingerprint = fingerprintPiece65 := by
  decide +kernel

/-- The active mask representatives in chunk 66. -/
def maskPiece66 : List (ActiveMask 5) := [111595, 111598, 111599, 111614, 111615, 111979,
    111980, 111981, 111982, 111983, 111988, 111989]
/-- The canonical mask fingerprints in chunk 66. -/
def fingerprintPiece66 : List Nat := [54217369315019512001, 64260142564347894471,
    45650353008871477652, 63948541617752758833, 53362674180951742879, 66473247141284137359,
    51641928155646637225, 61758506632499310083, 56451196646112979567, 56139055295353333119,
    42120554797754437999, 56320418311055821673]

theorem fpMatches66 : maskPiece66.map maskFingerprint = fingerprintPiece66 := by
  decide +kernel

/-- The active mask representatives in chunk 67. -/
def maskPiece67 : List (ActiveMask 5) := [111990, 111991, 111998, 111999, 112110, 112111,
    112118, 112119, 112122, 112123, 112126, 112127]
/-- The canonical mask fingerprints in chunk 67. -/
def fingerprintPiece67 : List Nat := [51867079408911014478, 59442029775767433786,
    54496867547947783592, 61516879484747739220, 53713388493935942273, 56385476652634022787,
    54618275932570258061, 57875417563150883677, 62083751435526852105, 56159630196279064695,
    59099468386959944682, 60629806906424912382]

theorem fpMatches67 : maskPiece67.map maskFingerprint = fingerprintPiece67 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Fingerprints17 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 68. -/
def maskPiece68 : List (ActiveMask 5) := [112638, 112639, 113631, 113640, 113641, 113643,
    113647, 113656, 113657, 113659, 113663, 113961]
/-- The canonical mask fingerprints in chunk 68. -/
def fingerprintPiece68 : List Nat := [59373915180998746773, 65754882772094411297,
    48882099256488712601, 65352263805854614280, 52472052437532404100, 54180798897182810041,
    43516622018316836202, 66368351162514439015, 55891470245113315757, 42679453773161140765,
    50195924081284281855, 48870781797824886245]

theorem fpMatches68 : maskPiece68.map maskFingerprint = fingerprintPiece68 := by
  decide +kernel

/-- The active mask representatives in chunk 69. -/
def maskPiece69 : List (ActiveMask 5) := [113963, 113967, 113969, 113970, 113971, 113974,
    113975, 113977, 113978, 113979, 113982, 113983]
/-- The canonical mask fingerprints in chunk 69. -/
def fingerprintPiece69 : List Nat := [57069320451163429021, 57773249021291757303,
    40734981618843562509, 56296463297886994127, 52176141311436239205, 65352202259394319041,
    58690252162947310569, 47910957999210531479, 61105731788353336469, 55297752776147851318,
    59240927596573499078, 60765101871927616003]

theorem fpMatches69 : maskPiece69.map maskFingerprint = fingerprintPiece69 := by
  decide +kernel

/-- The active mask representatives in chunk 70. -/
def maskPiece70 : List (ActiveMask 5) := [114029, 114031, 114034, 114035, 114036, 114037,
    114038, 114039, 114040, 114041, 114042, 114043]
/-- The canonical mask fingerprints in chunk 70. -/
def fingerprintPiece70 : List Nat := [65431505577000696785, 51690438822411571189,
    48507222378417075892, 54524997556839916648, 52721050493152537799, 60477334474102635317,
    52139026218081369247, 55577501462755673073, 60897327472235351675, 59822265107262469323,
    51228416601527773920, 51242597977351547557]

theorem fpMatches70 : maskPiece70.map maskFingerprint = fingerprintPiece70 := by
  decide +kernel

/-- The active mask representatives in chunk 71. -/
def maskPiece71 : List (ActiveMask 5) := [114044, 114045, 114046, 114047, 114159, 114166,
    114167, 114168, 114169, 114170, 114171, 114174]
/-- The canonical mask fingerprints in chunk 71. -/
def fingerprintPiece71 : List Nat := [62937722519768375426, 65450350254167164937,
    48364803312918157157, 58331890806029701778, 45894984744432888573, 57974623192582914067,
    48069184756264324955, 65675152539727668683, 63096763483535177848, 59116085769458844035,
    49360773065393669055, 51266071469546067050]

theorem fpMatches71 : maskPiece71.map maskFingerprint = fingerprintPiece71 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end
