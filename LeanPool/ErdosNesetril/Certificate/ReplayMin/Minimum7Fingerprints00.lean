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

/- EN.Certificate.ReplayMin.Minimum7Fingerprints00 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 0. -/
def maskPiece0 : List (ActiveMask 5) := [0, 1, 3, 7, 15, 31, 63, 67, 68, 69, 71, 76]
/-- The canonical mask fingerprints in chunk 0. -/
def fingerprintPiece0 : List Nat := [87056518397736910785, 86722030358120442739,
    80124801316836365657, 76627783233818993891, 68587683935901449813, 46582115244429233970,
    52660167481288664809, 73748097611639244501, 80300993202617601541, 74700264320895310621,
    67634847283278993649, 72329468118083121775]

theorem fpMatches0 : maskPiece0.map maskFingerprint = fingerprintPiece0 := by
  decide +kernel

/-- The active mask representatives in chunk 1. -/
def maskPiece1 : List (ActiveMask 5) := [77, 79, 92, 93, 95, 124, 125, 127, 198, 199, 202, 203]
/-- The canonical mask fingerprints in chunk 1. -/
def fingerprintPiece1 : List Nat := [69393623029901672297, 61526662998994194905,
    64164473176878232267, 60474136149873157126, 49809093608607638934, 57951255760846084799,
    41285078744802845643, 49700424324294620971, 73802659303939654341, 61413937967192899007,
    70182294367535610623, 65185658317372835447]

theorem fpMatches1 : maskPiece1.map maskFingerprint = fingerprintPiece1 := by
  decide +kernel

/-- The active mask representatives in chunk 2. -/
def maskPiece2 : List (ActiveMask 5) := [206, 207, 216, 217, 218, 219, 222, 223, 248, 249, 250, 251]
/-- The canonical mask fingerprints in chunk 2. -/
def fingerprintPiece2 : List Nat := [67349513352803340507, 58370819004453455388,
    66182748973136860253, 69694826050443479435, 61653641168652396167, 60273337898243913733,
    60098969496505511659, 51139313971587312529, 56609389987997815911, 59400654804781233785,
    56515132074432222674, 46062168176368858361]

theorem fpMatches2 : maskPiece2.map maskFingerprint = fingerprintPiece2 := by
  decide +kernel

/-- The active mask representatives in chunk 3. -/
def maskPiece3 : List (ActiveMask 5) := [254, 255, 462, 463, 470, 471, 478, 479, 498, 499, 502, 503]
/-- The canonical mask fingerprints in chunk 3. -/
def fingerprintPiece3 : List Nat := [46219564630335779627, 51165291477967284110,
    55824126401429839619, 52076476766867671067, 56510103007177534505, 53936085484247544103,
    52540686871605673277, 48265024251030384351, 48720223583886055979, 50665789919223518781,
    49550906120581675909, 44470100102814544331]

theorem fpMatches3 : maskPiece3.map maskFingerprint = fingerprintPiece3 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Fingerprints01 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 4. -/
def maskPiece4 : List (ActiveMask 5) := [510, 511, 990, 991, 1006, 1007, 1022, 1023, 2046, 2047,
    2247, 2248]
/-- The canonical mask fingerprints in chunk 4. -/
def fingerprintPiece4 : List Nat := [43576845137790695904, 46804013831060204638,
    48913054697421948557, 59802646281997611629, 51275121173811479087, 44928997178835128057,
    48811001264636597817, 50758499922538149235, 52499299613518866417, 49816402647462557461,
    64239246065663741393, 69290721442271568403]

theorem fpMatches4 : maskPiece4.map maskFingerprint = fingerprintPiece4 := by
  decide +kernel

/-- The active mask representatives in chunk 5. -/
def maskPiece5 : List (ActiveMask 5) := [2249, 2251, 2255, 2264, 2265, 2267, 2271, 2296, 2297,
    2299, 2303, 2319]
/-- The canonical mask fingerprints in chunk 5. -/
def fingerprintPiece5 : List Nat := [63588117207774784815, 63291928911574424503,
    65394342732382262690, 68167910219752146053, 62113273270724957431, 62123802963443037235,
    56846967113471286183, 60445800004932309785, 57554175714793998527, 47912174162578157553,
    63328959722409685654, 57502545289527597733]

theorem fpMatches5 : maskPiece5.map maskFingerprint = fingerprintPiece5 := by
  decide +kernel

/-- The active mask representatives in chunk 6. -/
def maskPiece6 : List (ActiveMask 5) := [2320, 2321, 2323, 2326, 2327, 2335, 2352, 2353, 2355,
    2358, 2359, 2367]
/-- The canonical mask fingerprints in chunk 6. -/
def fingerprintPiece6 : List Nat := [67793406931228387191, 65530635078891664055,
    63066029868565705741, 58509494255723799809, 56600545341379014978, 56072975200226701634,
    58447585803443504741, 55556016929710507989, 53267155406426219477, 54228191853324397675,
    47699487237394363367, 49777584394741234869]

theorem fpMatches6 : maskPiece6.map maskFingerprint = fingerprintPiece6 := by
  decide +kernel

/-- The active mask representatives in chunk 7. -/
def maskPiece7 : List (ActiveMask 5) := [2380, 2381, 2383, 2387, 2388, 2389, 2390, 2391, 2396,
    2397, 2399, 2416]
/-- The canonical mask fingerprints in chunk 7. -/
def fingerprintPiece7 : List Nat := [71338148847190424215, 61844517079159373123,
    57773883481229777871, 66400530713920769895, 67489130353764128869, 66504211713202472135,
    57916916333979050481, 61444673813990857914, 62445837390628884811, 58601139683761137732,
    55028442805884048124, 61208721873533620777]

theorem fpMatches7 : maskPiece7.map maskFingerprint = fingerprintPiece7 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Fingerprints02 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 8. -/
def maskPiece8 : List (ActiveMask 5) := [2417, 2419, 2420, 2421, 2422, 2423, 2428, 2429, 2431,
    2510, 2511, 2518]
/-- The canonical mask fingerprints in chunk 8. -/
def fingerprintPiece8 : List Nat := [60145220981217936747, 62684074159947725211,
    57552113110946759579, 57878983491270912808, 56785573700658470445, 51719568449636215654,
    58382036618220685293, 49699622500786661811, 55189067102957009249, 56711662878749974573,
    59912200147285654913, 60783655461466457831]

theorem fpMatches8 : maskPiece8.map maskFingerprint = fingerprintPiece8 := by
  decide +kernel

/-- The active mask representatives in chunk 9. -/
def maskPiece9 : List (ActiveMask 5) := [2519, 2520, 2521, 2522, 2523, 2526, 2527, 2544, 2545,
    2546, 2547, 2550]
/-- The canonical mask fingerprints in chunk 9. -/
def fingerprintPiece9 : List Nat := [65157824841634316321, 60872043268952347857,
    54473173231185682039, 58058915995366954193, 57083344432021401032, 59510641257092249811,
    54784877045403534549, 55978318989270222625, 53751017038695457115, 52037308011046097365,
    55581320305967997408, 59906876483037040815]

theorem fpMatches9 : maskPiece9.map maskFingerprint = fingerprintPiece9 := by
  decide +kernel

/-- The active mask representatives in chunk 10. -/
def maskPiece10 : List (ActiveMask 5) := [2551, 2552, 2553, 2554, 2555, 2558, 2559, 2840, 2841,
    2842, 2843, 2846]
/-- The canonical mask fingerprints in chunk 10. -/
def fingerprintPiece10 : List Nat := [54375968874156482901, 49789874454505215743,
    50600698941896573833, 51679130647060310186, 47616899971598576950, 50214575588582124788,
    59779881727991782726, 67970987091321575559, 52332861154086157893, 65127589216887349917,
    52503552524780457051, 61098759709465753659]

theorem fpMatches10 : maskPiece10.map maskFingerprint = fingerprintPiece10 := by
  decide +kernel

/-- The active mask representatives in chunk 11. -/
def maskPiece11 : List (ActiveMask 5) := [2847, 2856, 2857, 2858, 2859, 2862, 2863, 2872, 2873,
    2874, 2875, 2878]
/-- The canonical mask fingerprints in chunk 11. -/
def fingerprintPiece11 : List Nat := [55476621704642285683, 59638369082281561373,
    51392328431630123865, 57150853946904647855, 52125208332739157674, 57665449188364919698,
    50550002810396286539, 56849864281997743983, 51116624073232110884, 56997657778478549976,
    48088558778316218552, 57507354144381681499]

theorem fpMatches11 : maskPiece11.map maskFingerprint = fingerprintPiece11 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end
