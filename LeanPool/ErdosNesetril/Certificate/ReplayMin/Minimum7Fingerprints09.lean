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

/- EN.Certificate.ReplayMin.Minimum7Fingerprints09 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 36. -/
def maskPiece36 : List (ActiveMask 5) := [39673, 39674, 39675, 39678, 39679, 39902, 39903,
    39918, 39919, 39920, 39921, 39922]
/-- The canonical mask fingerprints in chunk 36. -/
def fingerprintPiece36 : List Nat := [49364327506815849618, 52515856830582940036,
    53560124439089295253, 55347146511755294197, 60187893257032609302, 61309761825980153309,
    46601405850637985213, 68174240059251849851, 36230168504357667653, 55870558221452978603,
    41670900162963089570, 50549466362335963522]

theorem fpMatches36 : maskPiece36.map maskFingerprint = fingerprintPiece36 := by
  decide +kernel

/-- The active mask representatives in chunk 37. -/
def maskPiece37 : List (ActiveMask 5) := [39923, 39926, 39927, 39934, 39935, 40496, 40497,
    40498, 40499, 40502, 40503, 40510]
/-- The canonical mask fingerprints in chunk 37. -/
def fingerprintPiece37 : List Nat := [48408949514589123370, 57393971227194086752,
    47316830858356946989, 59512926560849758086, 52060400647724383975, 82391909792900606985,
    65675892322300130699, 66396595194079795427, 55095804175353069830, 60212130546742909593,
    47542422089756451770, 56076908740398961484]

theorem fpMatches37 : maskPiece37.map maskFingerprint = fingerprintPiece37 := by
  decide +kernel

/-- The active mask representatives in chunk 38. -/
def maskPiece38 : List (ActiveMask 5) := [40511, 40562, 40563, 40564, 40565, 40566, 40567,
    40572, 40573, 40574, 40575, 40694]
/-- The canonical mask fingerprints in chunk 38. -/
def fingerprintPiece38 : List Nat := [44221688727121670543, 52931852830292619711,
    56264901068217115395, 49827611380410188107, 51658325540009945033, 50444646016744943267,
    51375730784747564641, 46997642950812854863, 50105354317448248220, 49510952825164197304,
    52374883217762785541, 48834413585960993039]

theorem fpMatches38 : maskPiece38.map maskFingerprint = fingerprintPiece38 := by
  decide +kernel

/-- The active mask representatives in chunk 39. -/
def maskPiece39 : List (ActiveMask 5) := [40695, 40698, 40699, 40702, 40703, 40958, 40959,
    41950, 41951, 41952, 41953, 41954]
/-- The canonical mask fingerprints in chunk 39. -/
def fingerprintPiece39 : List Nat := [60039150931298350609, 52289016351661707245,
    54897544299053196891, 54299028246215207128, 58962708289355816671, 57004031320504816191,
    61119032772312487345, 63286068069696137185, 58478879483622397129, 53542031173243368287,
    57150798957426538827, 56009316956027077923]

theorem fpMatches39 : maskPiece39.map maskFingerprint = fingerprintPiece39 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Fingerprints10 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 40. -/
def maskPiece40 : List (ActiveMask 5) := [41955, 41958, 41959, 41964, 41965, 41966, 41967,
    41982, 41983, 42047, 42096, 42097]
/-- The canonical mask fingerprints in chunk 40. -/
def fingerprintPiece40 : List Nat := [54280829225099554286, 56737140538061880505,
    55811022232705262719, 55867864521747654061, 57558299352373905973, 62769737913040549395,
    50072697071665714798, 62519566767520491145, 62346763329279790515, 52891647692628506503,
    64132180591321942749, 51389144222802229325]

theorem fpMatches40 : maskPiece40.map maskFingerprint = fingerprintPiece40 := by
  decide +kernel

/-- The active mask representatives in chunk 41. -/
def maskPiece41 : List (ActiveMask 5) := [42099, 42100, 42101, 42103, 42108, 42109, 42111,
    42218, 42219, 42220, 42221, 42222]
/-- The canonical mask fingerprints in chunk 41. -/
def fingerprintPiece41 : List Nat := [50563964764456886093, 62048719194301112465,
    54558679143676357639, 51036538790555135737, 64405734753607766465, 59060838156268474137,
    51413079456275444055, 59774609784846185745, 56275975109624644435, 54405717890465853565,
    54974145813105789169, 57439072291666951825]

theorem fpMatches41 : maskPiece41.map maskFingerprint = fingerprintPiece41 := by
  decide +kernel

/-- The active mask representatives in chunk 42. -/
def maskPiece42 : List (ActiveMask 5) := [42223, 42232, 42233, 42234, 42235, 42238, 42239,
    42412, 42413, 42414, 42415, 42418]
/-- The canonical mask fingerprints in chunk 42. -/
def fingerprintPiece42 : List Nat := [53629013564200853339, 54450680533936767519,
    55532660559173723573, 55451269993251145361, 56250958893727622781, 57182312043720169326,
    54877686664395658718, 43006885421904168443, 55947735570097015155, 52212100808434141436,
    52726234951243790392, 57569384140592486067]

theorem fpMatches42 : maskPiece42.map maskFingerprint = fingerprintPiece42 := by
  decide +kernel

/-- The active mask representatives in chunk 43. -/
def maskPiece43 : List (ActiveMask 5) := [42419, 42422, 42423, 42430, 42431, 42478, 42479,
    42486, 42487, 42492, 42493, 42494]
/-- The canonical mask fingerprints in chunk 43. -/
def fingerprintPiece43 : List Nat := [57245466780037739445, 54440073565789397126,
    57599185329834473716, 56313036027405942882, 56624963784064301972, 57814270119649009933,
    58124815689949136063, 57001874686935732671, 53650697169811817635, 59714343328872861971,
    53557924527698766955, 59796994336426366516]

theorem fpMatches43 : maskPiece43.map maskFingerprint = fingerprintPiece43 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Fingerprints11 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 44. -/
def maskPiece44 : List (ActiveMask 5) := [42495, 43006, 43007, 43807, 43814, 43815, 43821,
    43823, 43839, 43868, 43869, 43871]
/-- The canonical mask fingerprints in chunk 44. -/
def fingerprintPiece44 : List Nat := [57338574292680743340, 58771385293074887701,
    67544664305383477777, 56032006305244251205, 55731238989420457877, 57255292706220282655,
    59255298037526926862, 52714955171532516867, 62783292495568629764, 62938922562008150631,
    64144317567802720085, 55619123400065391889]

theorem fpMatches44 : maskPiece44.map maskFingerprint = fingerprintPiece44 := by
  decide +kernel

/-- The active mask representatives in chunk 45. -/
def maskPiece45 : List (ActiveMask 5) := [43878, 43879, 43884, 43885, 43887, 43888, 43889,
    43891, 43892, 43893, 43894, 43895]
/-- The canonical mask fingerprints in chunk 45. -/
def fingerprintPiece45 : List Nat := [50853475258845934945, 55587380022059561287,
    50489152881308826763, 56820628851526497355, 52638802338580110707, 55816496549259151123,
    57489331959362552707, 62220933046857807502, 56992603788412556489, 58116795307050281023,
    60705222946928985836, 53592515913507753193]

theorem fpMatches45 : maskPiece45.map maskFingerprint = fingerprintPiece45 := by
  decide +kernel

/-- The active mask representatives in chunk 46. -/
def maskPiece46 : List (ActiveMask 5) := [43900, 43901, 43903, 43998, 43999, 44006, 44007,
    44008, 44009, 44010, 44011, 44012]
/-- The canonical mask fingerprints in chunk 46. -/
def fingerprintPiece46 : List Nat := [60820867329492263101, 58769388979364660013,
    65583155258861916662, 65268111433910503947, 51244014559882911343, 56383273718514040109,
    53838877502183993553, 56187502662843697441, 49673002757755130470, 58912689003504759845,
    52318833253613112498, 56502868559522358869]

theorem fpMatches46 : maskPiece46.map maskFingerprint = fingerprintPiece46 := by
  decide +kernel

/-- The active mask representatives in chunk 47. -/
def maskPiece47 : List (ActiveMask 5) := [44013, 44014, 44015, 44024, 44025, 44026, 44027,
    44030, 44031, 44280, 44281, 44283]
/-- The canonical mask fingerprints in chunk 47. -/
def fingerprintPiece47 : List Nat := [55656214491580930838, 63304491945199290609,
    45070376934434562986, 57372458491520774997, 55606993435985095793, 63904053546307994816,
    50831338160221471023, 63703979511533309235, 58324644074012450943, 40851827182388317031,
    48492748951657486895, 56415222743018124622]

theorem fpMatches47 : maskPiece47.map maskFingerprint = fingerprintPiece47 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end
