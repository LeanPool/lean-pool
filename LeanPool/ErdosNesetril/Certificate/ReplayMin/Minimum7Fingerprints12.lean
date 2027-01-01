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

/- EN.Certificate.ReplayMin.Minimum7Fingerprints12 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 48. -/
def maskPiece48 : List (ActiveMask 5) := [44287, 44336, 44337, 44339, 44340, 44341, 44342,
    44343, 44348, 44349, 44351, 44403]
/-- The canonical mask fingerprints in chunk 48. -/
def fingerprintPiece48 : List Nat := [56502695741393880130, 77824442604089357295,
    60413895398023981463, 52962025475467272897, 65868044852243006889, 57597876844677246452,
    59597882175983890659, 49958796730158397996, 61579203734260151519, 56102830105000172759,
    51440944919449360881, 57188773356377929865]

theorem fpMatches48 : maskPiece48.map maskFingerprint = fingerprintPiece48 := by
  decide +kernel

/-- The active mask representatives in chunk 49. -/
def maskPiece49 : List (ActiveMask 5) := [44404, 44405, 44406, 44407, 44412, 44413, 44415,
    44460, 44461, 44462, 44463, 44466]
/-- The canonical mask fingerprints in chunk 49. -/
def fingerprintPiece49 : List Nat := [57361863749004988569, 53885267922218414979,
    56473695562097119792, 52097470343713410650, 59420603250727742901, 57583152389543486064,
    55501920554322424107, 49496413939550412757, 60656461607166454661, 55599571955078421794,
    54068440524995233806, 44354961934797529117]

theorem fpMatches49 : maskPiece49.map maskFingerprint = fingerprintPiece49 := by
  decide +kernel

/-- The active mask representatives in chunk 50. -/
def maskPiece50 : List (ActiveMask 5) := [44467, 44470, 44471, 44472, 44473, 44474, 44475,
    44476, 44477, 44478, 44479, 44526]
/-- The canonical mask fingerprints in chunk 50. -/
def fingerprintPiece50 : List Nat := [51292935011170847643, 50179281022712230335,
    54481138006753586504, 53318492953579260701, 58473700893403763999, 50346604112834405666,
    56778809259694545395, 56506075820703623370, 58239200042836813866, 55173331945561085088,
    58839301792290242447, 56851198701748201005]

theorem fpMatches50 : maskPiece50.map maskFingerprint = fingerprintPiece50 := by
  decide +kernel

/-- The active mask representatives in chunk 51. -/
def maskPiece51 : List (ActiveMask 5) := [44527, 44534, 44535, 44536, 44537, 44538, 44539,
    44540, 44541, 44542, 44543, 44856]
/-- The canonical mask fingerprints in chunk 51. -/
def fingerprintPiece51 : List Nat := [55304504221222393631, 56473747526086192701,
    51265329958136344161, 51100549662269544529, 51552715138241803530, 53240393739351306493,
    53193375796079661783, 59695536065543402483, 53655266045332461270, 59918525887430903422,
    55933407962969082106, 60701052487660394743]

theorem fpMatches51 : maskPiece51.map maskFingerprint = fingerprintPiece51 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Fingerprints13 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 52. -/
def maskPiece52 : List (ActiveMask 5) := [44857, 44858, 44859, 44862, 44863, 44922, 44923,
    44924, 44925, 44926, 44927, 45054]
/-- The canonical mask fingerprints in chunk 52. -/
def fingerprintPiece52 : List Nat := [64099945208692636831, 58227525188467654105,
    55853827630117476905, 54681436239094142922, 59309349798193832434, 55362281808258562134,
    59891610017782576152, 62029357986820706701, 57962476798398852795, 59156601850074249335,
    62213638250255415175, 59542575555933501483]

theorem fpMatches52 : maskPiece52.map maskFingerprint = fingerprintPiece52 := by
  decide +kernel

/-- The active mask representatives in chunk 53. -/
def maskPiece53 : List (ActiveMask 5) := [45055, 48029, 48031, 48044, 48045, 48047, 48048,
    48049, 48051, 48052, 48053, 48055]
/-- The canonical mask fingerprints in chunk 53. -/
def fingerprintPiece53 : List Nat := [67119698857635628783, 66202587713865083879,
    52560900692330146647, 56487325604402651317, 62728804916732245815, 51824736852926603593,
    51123494154252247207, 50907812119327346528, 57096694986687359876, 55827023736149339029,
    61258557487218948348, 59095552225270895203]

theorem fpMatches53 : maskPiece53.map maskFingerprint = fingerprintPiece53 := by
  decide +kernel

/-- The active mask representatives in chunk 54. -/
def maskPiece54 : List (ActiveMask 5) := [48060, 48061, 48063, 48095, 48108, 48109, 48111,
    48112, 48113, 48115, 48116, 48117]
/-- The canonical mask fingerprints in chunk 54. -/
def fingerprintPiece54 : List Nat := [56218198582978283171, 58704896681812275678,
    65737678219598817634, 48455252384385678113, 63369459378003685315, 57958061011410694988,
    39088298194974262581, 62767459040413716053, 49960768849174159757, 56234259607476127994,
    63193074728295799969, 57071901741827398738]

theorem fpMatches54 : maskPiece54.map maskFingerprint = fingerprintPiece54 := by
  decide +kernel

/-- The active mask representatives in chunk 55. -/
def maskPiece55 : List (ActiveMask 5) := [48119, 48124, 48125, 48127, 48560, 48561, 48563,
    48564, 48565, 48567, 48572, 48573]
/-- The canonical mask fingerprints in chunk 55. -/
def fingerprintPiece55 : List Nat := [47043372668633129683, 67840114903391520871,
    51583912118547091141, 52652479553848232540, 55442301339231091369, 45539199894520053135,
    52886328423181761157, 54296457966580349920, 55382788380108685581, 62255215170294421993,
    56751024161895932197, 59707333757556295421]

theorem fpMatches55 : maskPiece55.map maskFingerprint = fingerprintPiece55 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Fingerprints14 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 56. -/
def maskPiece56 : List (ActiveMask 5) := [48575, 48624, 48625, 48627, 48628, 48629, 48631,
    48636, 48637, 48639, 48689, 48690]
/-- The canonical mask fingerprints in chunk 56. -/
def fingerprintPiece56 : List Nat := [64144067417720784827, 62100408426579847057,
    47494264518016564526, 48362169956546488109, 56676651159914097702, 54098240528366834133,
    46541312526232615307, 63387082683496456739, 55488457087940809046, 47397145664546158567,
    53492271577996244485, 62435606844692159455]

theorem fpMatches56 : maskPiece56.map maskFingerprint = fingerprintPiece56 := by
  decide +kernel

/-- The active mask representatives in chunk 57. -/
def maskPiece57 : List (ActiveMask 5) := [48691, 48692, 48693, 48694, 48695, 48700, 48701,
    48702, 48703, 48754, 48755, 48756]
/-- The canonical mask fingerprints in chunk 57. -/
def fingerprintPiece57 : List Nat := [57671540833660856033, 63325078613092202513,
    52033136183889149106, 63190855975619472599, 53239247209296546970, 60351333574119484773,
    49611909797019494527, 58988711837618716964, 55250899177968593430, 51354202519732451358,
    60912558302356864258, 56931358732943870437]

theorem fpMatches57 : maskPiece57.map maskFingerprint = fingerprintPiece57 := by
  decide +kernel

/-- The active mask representatives in chunk 58. -/
def maskPiece58 : List (ActiveMask 5) := [48757, 48758, 48759, 48764, 48765, 48766, 48767,
    48820, 48821, 48822, 48823, 48824]
/-- The canonical mask fingerprints in chunk 58. -/
def fingerprintPiece58 : List Nat := [59925173894267155722, 52930185306771322243,
    51721181309067923152, 57221953768506354170, 59294359859579546998, 48186108731046028927,
    57382432410722241501, 57585387037540155212, 57124438599995069932, 59170078992620605270,
    57445639445314865022, 59679892817255813837]

theorem fpMatches58 : maskPiece58.map maskFingerprint = fingerprintPiece58 := by
  decide +kernel

/-- The active mask representatives in chunk 59. -/
def maskPiece59 : List (ActiveMask 5) := [48825, 48826, 48827, 48828, 48829, 48830, 48831,
    48886, 48887, 48890, 48891, 48892]
/-- The canonical mask fingerprints in chunk 59. -/
def fingerprintPiece59 : List Nat := [57716610301385989799, 61041104081610736171,
    61493291132937767906, 58308899832356646862, 57367424015252482659, 58169463469383051781,
    63777177209636913609, 51586580903782487766, 52285833173007887190, 58837745242274633550,
    50940788113554165050, 64135012792697186225]

theorem fpMatches59 : maskPiece59.map maskFingerprint = fingerprintPiece59 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end
